"""Verify the project archive, local references and finite outputs from a clean checkout."""
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
PROJECT = "hat-thresholds"


def require(test, why):
    if not test:
        raise SystemExit(why)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest():
    data = {}
    for p in ROOT.rglob("*"):
        require(not p.is_symlink(), f"Unexpected symbolic link {p}")
        if p.is_file() and "__pycache__" not in p.parts and p != ROOT / "SHA256SUMS":
            data[p.relative_to(ROOT).as_posix()] = p
    pending = set(data)
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        sha, sep, name = row.partition("  ")
        require(sep and name in pending, f"Invalid or repeated name {name}")
        require(digest(data[name]) == sha, f"Digest mismatch for {name}")
        pending.remove(name)
    require(not pending, f"Outside the manifest {pending}")
    return data


def origins(data):
    paths = {k for k in data if k.startswith(("research/work/", "research/outputs/"))}
    count = len(paths)
    with (ROOT / "research/ORIGINS.tsv").open(encoding="utf8", newline="") as f:
        rows = csv.reader(f, delimiter="\t")
        next(rows)
        for name, before, after, edit in rows:
            key = "research/" + name
            require(key in paths and after == digest(data[key]), f"Unbound note {name}")
            require(re.fullmatch("[a-f0-9]{64}", before), f"Bad digest for {name}")
            require((before == after) == (edit == "original"), f"Bad treatment for {name}")
            paths.remove(key)
    require(not paths, f"Missing provenance {paths}")
    return count


def links(data):
    count = 0
    for k, p in data.items():
        if p.suffix != ".md":
            continue
        s = p.read_text(encoding="utf-8-sig")
        for path in re.findall(r"\]\(([^\s()]+)\)", s):
            if re.match("https?://|mailto:", path):
                continue
            name, _, frag = unquote(path).partition("#")
            if not name and k.startswith("research/"):
                continue
            q = (p.parent / name).resolve() if name else p
            require(q.is_relative_to(ROOT), f"Outside the project {path} in {k}")
            rel = q.relative_to(ROOT).as_posix()
            require(rel in data or q.is_dir() or rel == "SHA256SUMS", f"Missing {path} in {k}")
            line = re.fullmatch(r"L(\d+)(?:-L?(\d+))?", frag)
            if line:
                last = int(line[2] or line[1])
                require(1 <= int(line[1]) <= last <= len(q.read_bytes().splitlines()),
                        f"Bad line in {path} from {k}")
            if q.name == "CLAIMS.md" and frag:
                claims = q.read_text(encoding="utf8").lower()
                require(("\n### " + frag.lower() + "\n") in claims, f"Bad claim in {path}")
            count += 1
    return count


def paper():
    path = ROOT / "manuscript" / (PROJECT + ".tex")
    s = path.read_text(encoding="utf8")
    keys = re.findall(r"\\label\{([^{}]+)\}", s)
    uses = re.findall(r"\\(?:eq|page|auto)?ref\{([^{}]+)\}", s)
    require(len(keys) == len(set(keys)), "Repeated manuscript label")
    require(not set(uses) - set(keys), f"Undefined {set(uses) - set(keys)}")
    pdf = path.with_suffix(".pdf").read_bytes()
    require(pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF"), "PDF signature")
    return len(keys)


def main():
    data = manifest()
    n = origins(data)
    m = links(data)
    k = paper()
    actual = subprocess.check_output([sys.executable, "-B", "-I", str(ROOT / "scripts/octets.py"), "--negative-test"], cwd=ROOT, text=True)
    require(actual == (ROOT / "verification/octets.txt").read_text(encoding="utf8"), "Output mismatch for octets")
    actual = subprocess.check_output([sys.executable, "-B", "-I", str(ROOT / "scripts/examples.py")], cwd=ROOT, text=True)
    require(actual == (ROOT / "verification/examples.txt").read_text(encoding="utf8"), "Output mismatch for examples")
    actual = subprocess.check_output([sys.executable, "-B", "-I", str(ROOT / "scripts/records.py")], cwd=ROOT, text=True)
    require(actual == (ROOT / "verification/records.txt").read_text(encoding="utf8"), "Output mismatch for records")
    print(f"Verified {len(data)} digests, {n} source records, {m} local links and {k} labels.")


if __name__ == "__main__":
    main()
