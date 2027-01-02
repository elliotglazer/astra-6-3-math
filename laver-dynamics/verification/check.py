"""Rebuild the collection and their finite checks without changing the checkout."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
checks = root / "verification"


def require(condition, description):
    if not condition:
        raise SystemExit(description)


def verify_files():
    recorded = {}
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name not in recorded, "duplicate entry " + name)
        recorded[name] = digest
    actual = {p.relative_to(root).as_posix(): sha256(p.read_bytes()).hexdigest()
              for p in root.rglob("*") if p.is_file() and p != root / "SHA256SUMS"}
    require(recorded == actual, "manifest mismatch " +
            str(sorted(set(recorded.items()) ^ set(actual.items()))))
    for doc in root.rglob("*.md"):
        for href in re.findall(r"\]\(([^)]+)\)", doc.read_text()):
            if "://" in href:
                continue
            dst = (doc.parent / href.split("#")[0]).resolve()
            require(dst.is_relative_to(root) and dst.exists(), f"{doc} broken link {href}")
    print("Manifest and local links OK", flush=True)


def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE).stdout


def calculations(tmp):
    binary = tmp / "rows"
    run("g++", "-std=c++17", "-O2", "-Wall", "-Wextra", "-pedantic",
        checks / "rows.cpp", "-o", binary)
    for name, cmd in [("rows", [binary]), ("finite", [sys.executable, checks / "finite.py"])]:
        output = run(*cmd)
        require(output == (checks / (name + ".txt")).read_bytes(), name + " output mismatch")
        print(output.decode(), end="", flush=True)


def document(tmp, name):
    paper = root / "manuscript" / name
    for _ in range(3):
        result = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                                 "-halt-on-error", "-output-directory", tmp, paper.with_suffix(".tex")],
                                stdout=subprocess.PIPE, cwd=tmp)
        require(result.returncode == 0, result.stdout[-1800:].decode(errors="replace"))
    log = (tmp / (name + ".log")).read_text(errors="replace")
    problems = [line for line in log.splitlines() if re.search(
        r"Warning:|Missing character|Overfull|Underfull|^!", line)]
    require(not problems, str(problems))
    pdf = (tmp / (name + ".pdf")).read_bytes()
    require(pdf == paper.with_suffix(".pdf").read_bytes(), name + " PDF mismatch")
    print(name, "PDF matches", flush=True)


if __name__ == "__main__":
    verify_files()
    print(run(sys.executable, "-B", checks / "transition_scan.py").decode(), end="", flush=True)
    print(run(sys.executable, checks / "extra.py").decode(), end="", flush=True)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        calculations(tmp)
        for name in ("laver-geometry", "braid-dynamics", "laver-twins", "laver-atoms", "laver-fifteen"):
            document(tmp, name)
