"""Offline verification for the Peano project after Lake dependencies are installed."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERIFY = ROOT / "verification"
FORMAL = ROOT / "formal"
TEX = ROOT / "manuscript/peano-punctures.tex"
NOTES = ROOT / "notes/peano-notes.tex"
MANIFEST = ROOT / "SHA256SUMS"
ENV = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1797638400", FORCE_SOURCE_DATE="1")


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def run(cmd, cwd):
    proc = subprocess.run(cmd, cwd=cwd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{cmd} failed in {cwd}\n{proc.stdout.decode(errors='replace')}")
    return proc.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def files(folder):
    for p in sorted(folder.iterdir()):
        if p == FORMAL / ".lake" or p == MANIFEST or p.name == "__pycache__":
            continue
        if p.is_dir():
            yield from files(p)
        elif p.is_file():
            yield p


def manifest():
    return "".join(f"{digest(p)}  {p.relative_to(ROOT)}\n" for p in sorted(files(ROOT)))


def check_report(report):
    targets = re.findall(r"^#print axioms (\S+)$", (FORMAL / "Audit.lean").read_text(), re.M)
    lines = report.decode().splitlines()
    require(len(lines) == len(set(targets)) == len(targets) == 64, "Incomplete audit")
    for name, line in zip(targets, lines):
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match and match[1] == name, "Unexpected declaration in " + line)
        require(set(match[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                "Unexpected axiom in " + line)


def lean(work, replay):
    packages = FORMAL / ".lake/packages"
    for item in json.loads((FORMAL / "lake-manifest.json").read_text())["packages"]:
        repo = packages / item["name"]
        require((repo / ".git").exists(), "Initialize dependencies first, see formal/README.md")
        require(run(["git", "rev-parse", "HEAD"], repo).decode().strip() == item["rev"],
                "Wrong dependency revision in " + str(repo))
        require(not run(["git", "status", "--porcelain", "--untracked-files=no"], repo),
                "Tracked dependency edits in " + str(repo))
    project = work / "formal"
    shutil.copytree(FORMAL, project, ignore=shutil.ignore_patterns(".lake"))
    (project / ".lake").mkdir()
    (project / ".lake/packages").symlink_to(packages, target_is_directory=True)
    print("Building local Lean modules from source.", flush=True)
    run(["lake", "build"], project)
    report = run(["lake", "env", "lean", "Audit.lean"], project)
    check_report(report)
    require(report == (VERIFY / "axioms.txt").read_bytes(), "Changed axiom report")
    print("64 declarations matched the axiom report.", flush=True)
    if replay:
        modules = sorted((project / "PeanoPunctures").glob("*.lean"))
        require(len(modules) == 30, "Unexpected module inventory")

        def replay_one(module):
            name = "PeanoPunctures." + module.stem
            run(["lake", "env", "leanchecker", name], project)
            print("Kernel replay passed for " + name, flush=True)

        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay_one, modules))


def compile_pdf(tex, work):
    shutil.copyfile(tex, work / tex.name)
    for _ in range(3):
        run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
             "-jobname=" + tex.stem, r"\pdftrailerid{}\input{" + tex.name + "}"], work)
    log = (work / tex.with_suffix(".log").name).read_text()
    issues = re.findall(r".*(?:Warning:|Overfull|Missing character:).*", log)
    require(not issues, "\n".join(issues))
    return work / tex.with_suffix(".pdf").name


def rebuild(work):
    paper = compile_pdf(TEX, work)
    require(paper.read_bytes() == TEX.with_suffix(".pdf").read_bytes(), "PDF differs")
    notes = compile_pdf(NOTES, work)
    def extract(pdf):
        return run(["pdftotext", "-layout", str(pdf), "-"], work)
    require(extract(notes) == extract(NOTES.with_suffix(".pdf")), "Transcription text differs")
    print("Paper PDF bytes and historical transcription text match.")


def statements():
    return [(n, m[1]) for n, line in enumerate(TEX.read_text().splitlines(), 1)
            if (m := re.match(r"^\\begin\{(?:thm|prop|lem|cor)\}\\label\{([^}]+)\}", line))]


def references():
    for page in files(ROOT):
        if page.suffix != ".md":
            continue
        for link in re.findall(r"\]\(([^)]+)\)", page.read_text()):
            if link.startswith("https://"):
                continue
            path, _, anchor = link.partition("#")
            dest = (page.parent / path).resolve()
            require(dest.is_relative_to(ROOT) and dest.is_file(), f"Broken link in {page}: {link}")
            if anchor.startswith("L") and dest.suffix in {".lean", ".tex"}:
                require(1 <= int(anchor[1:]) <= len(dest.read_text().splitlines()), link)
    source = TEX.read_text()
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", source)
    require(len(labels) == len(set(labels)) and set(refs) <= set(labels), "Check TeX labels")
    keys = re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", source)
    cites = re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", source)
    require(len(keys) == len(set(keys)) and set(keys) == {k for c in cites for k in c.split(",")},
            "Check bibliography")


def proof_map(aux=None):
    guide = (VERIFY / "PROOF-MAP.md").read_text()
    require(digest(TEX) in guide, "Stale proof map")
    rows = [r for r in guide.splitlines() if re.match(r"^\| \d+ \|", r)]
    require(len(rows) == len(statements()) == 13, "Incomplete proof map")
    claims = (VERIFY / "CLAIMS.md").read_text()
    for i, ((line, label), row) in enumerate(zip(statements(), rows), 1):
        require(row.startswith(f"| {i} |") and f"{TEX.name}#L{line})" in row, row)
        require(f"**C{i:02d} " in claims, "Missing claim " + str(i))
        page = re.search(r"\.pdf#page=(\d+)\)", row)
        require(page, "Missing page reference")
        if aux:
            key = r"\newlabel{" + label + "}{{" + str(i) + "}{" + page[1] + "}"
            require(key in aux, "Wrong number or PDF page for " + label)
        for key, file, pos in re.findall(r"\[\x60([.\w]+)\x60\]\(([^)]+\.lean)#L(\d+)\)", row):
            decl = (VERIFY / file).read_text().splitlines()[int(pos)-1]
            require(re.search(r"\b" + re.escape(key) + r"\b", decl), "Stale Lean link for " + key)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--rebuild", action="store_true", help="typeset both sources in temporary files")
    cli.add_argument("--lean", action="store_true", help="fresh local Lake build and axiom audit")
    cli.add_argument("--replay", action="store_true", help="also run leanchecker (implies --lean)")
    args = cli.parse_args()
    require(MANIFEST.read_text() == manifest(), "Manifest mismatch")
    references()
    proof_map()
    check_report((VERIFY / "axioms.txt").read_bytes())
    print("Manifest, local links, TeX references, proof map and saved axiom report passed.", flush=True)
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        if args.rebuild:
            rebuild(work)
            proof_map((work / TEX.with_suffix(".aux").name).read_text())
        if args.lean or args.replay:
            lean(work, args.replay)
    print("Checks passed.")


if __name__ == "__main__":
    main()
