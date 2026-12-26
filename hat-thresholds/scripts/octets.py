"""Exhaustive integer check of the octet coloring printed in the paper.

Usage: python -I scripts/octets.py [--negative-test]
Read only the octet lemma in the released TeX file. Standard library only.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript" / "hat-thresholds.tex"
FLOORS = ((2, 2, 2, 2), (1, 2, 2, 2), (1, 2, 1, 1),
          (1, 1, 1, 1), (0, 1, 0, 0)) + ((0, 0, 0, 0),) * 4


def table(source):
    start = r"\label{lem:b1-octets}"
    if source.count(start) != 1:
        raise ValueError("Missing or duplicate octet lemma")
    proof = source.split(start)[1].split(r"\end{proof}")[0]
    groups = re.findall(
        r"\\begin\{verbatim\}\s*((?:[0123]{51}\s*){5})\\end\{verbatim\}",
        proof)
    if len(groups) != 1:
        raise ValueError("Expected one five-line octet table")
    values = [0] + [int(s) for s in "".join(groups[0].split())]
    if len(values) != 256 or any(a not in range(4) for a in values):
        raise ValueError("Bad octet value or table size")
    rows = re.findall(r"^\s*([0-4])&([0-9])&([0-9])&([0-9])&([0-9])", proof, re.M)
    if [tuple(map(int, x)) for x in rows] != [(r,) + FLOORS[r] for r in range(5)]:
        raise ValueError("Printed multiplicities differ from specification")
    return values


def verify(values):
    minima = [[9] * 4 for _ in range(9)]
    edges = 0
    for x in range(256):
        r = x.bit_count()
        counts = [0] * 4
        for i in range(8):
            bit = 1 << i
            if not (x & bit):
                counts[values[x + bit] ^ values[x]] += 1
                edges += 1
        for color, count in enumerate(counts):
            if count < FLOORS[r][color]:
                raise ValueError(f"mask {x}, target {color}, got {count}, "
                                 f"required {FLOORS[r][color]}")
            minima[r][color] = min(minima[r][color], count)
    if edges != 1024:
        raise ValueError("Incomplete enumeration of upward edges")
    gaps = []
    for r in range(1, 9):
        # 64 times (mean floor - (2 - r/2 + r/64)).
        gap = 16 * sum(FLOORS[r]) - 128 + 31 * r
        if gap < 8:
            raise ValueError(f"Insufficient average margin in layer {r}")
        gaps.append(gap)
    return minima, edges, gaps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-test", action="store_true")
    args = parser.parse_args()
    values = table(TEX.read_text(encoding="utf-8-sig"))
    minima, edges, gaps = verify(values)
    print(f"PASS {len(values)} subsets, {edges} upward edges, "
          f"{4*len(values)} lower bounds")
    print("Minima for layers 0 through 8")
    for rank, row in enumerate(minima):
        print(rank, *row)
    print("Mean margins in units of 1/64 for layers 1 through 8")
    print(*gaps)
    if args.negative_test:
        bad = values.copy()
        bad[1] ^= 1  # at the empty mask a color now has multiplicity one
        try:
            verify(bad)
        except ValueError as exc:
            if "mask 0," not in str(exc):
                raise
            print(f"PASS modified singleton rejected ({exc})")
        else:
            raise SystemExit("Negative test failed")


if __name__ == "__main__":
    main()
