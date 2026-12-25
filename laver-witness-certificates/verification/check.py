"""Audit the fixed menu game and reproduce the PDF."""
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re
import subprocess
import tempfile

base = Path(__file__).resolve().parents[1]


def check(value, message):
    if not value:
        raise RuntimeError(message)


def check_files():
    actual = {str(f.relative_to(base)): sha256(f.read_bytes()).hexdigest()
              for f in base.rglob("*") if f.is_file() and f != base/"SHA256SUMS"}
    records = {}
    for line in (base/"SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        check(name not in records, "duplicate " + name)
        records[name] = digest
    check(actual == records, "manifest mismatch")
    for path in base.rglob("*.md"):
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if "://" not in link:
                target = (path.parent/link.split("#")[0]).resolve()
                check(target.is_relative_to(base) and target.is_file(), link)
    print("Manifest and local links OK")


def audit():
    # One answer has a cost and an inclusive test limit. A set of outcomes
    # is represented by a bit mask. Union over all questions, choose a
    # single response subtree independently for each question.
    intervals = [(i,j) for i in range(3) for j in range(i,3)]
    requests = [q for n in (1,2) for q in combinations(intervals,n)]
    count = 0
    for menu in combinations(requests, 3):
        common = sum(1 << i for i in range(3)
                     if all(any(a <= i <= b for a,b in q) for q in menu))

        @cache
        def outcomes(r, lo, hi):
            if lo > hi:
                return set()
            if r == 0:
                return {1 << lo}
            masks = {0}
            for q in menu:
                replies = set()
                for cost,cap in q:
                    replies.update(outcomes(r-1, max(lo,cost), min(hi,cap)))
                masks = {a | b for a,b in product(masks,replies)}
            return masks

        for r in range(4):
            for mask in outcomes(r,0,2):
                check(mask & common or mask.bit_count() >= 2**r, (menu, r, mask))
                count += 1
    print("Menus", len(list(combinations(requests,3))), "winning outcome sets", count)


def sharp():
    for n in range(9):
        size = 2**n
        states = {(0,size-1)}
        for _ in range(n):
            states = {(lo,min(hi,c-1)) if c-lo >= hi-c else (max(lo,c+1),hi)
                      for lo,hi in states for c in range(size)}
            check(all(lo <= hi for lo,hi in states), "empty interval")
        check({lo for lo,_ in states} == set(range(size)), "missing maximum")
    print("Sharp examples through eight rounds OK")


def pdf():
    path = base/"manuscript"/"witness-cutoffs.tex"
    with tempfile.TemporaryDirectory() as tmp:
        for _ in range(3):
            run = subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                                  "-interaction=nonstopmode",path], cwd=tmp, stdout=subprocess.PIPE)
            check(run.returncode == 0, run.stdout[-1000:])
        log = (Path(tmp)/path.with_suffix(".log").name).read_text()
        check(not re.search("Warning:|Overfull|Underfull|Missing character",log), "TeX log")
        check((Path(tmp)/path.with_suffix(".pdf").name).read_bytes() ==
              path.with_suffix(".pdf").read_bytes(), "PDF mismatch")
        print("PDF matches")


if __name__ == "__main__":
    check_files()
    audit()
    sharp()
    pdf()
