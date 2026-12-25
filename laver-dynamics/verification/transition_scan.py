"""Filter the transition candidates in F13 using only the level-16 table."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "formal"))
from carry_cert import build, hits


def candidates():
    rows = build(65536)
    factors = {w: list(hits(rows[w])) for w in (1, 2, 3, 14, 15, 255)}
    # At cap 256 every lift of a nonzero residue below 65535 has rank
    # at most 16 by the square bound. Transport better bounds backwards.
    bounds = [16] * 65535
    for y in range(65534, 0, -1):
        h = list(hits(rows[y]))
        for w, action in factors.items():
            z = rows[y][(w - 1) % len(rows[y])]
            if not y < z <= 65534:
                continue
            for i, j in enumerate(action):
                if i >= len(h) or h[i] >= bounds[z]:
                    bounds[y] = min(bounds[y], j)
                    break
    # The endpoint 65534 has its own argument in F13.
    return [y for y in range(1, 65534) if bounds[y] == 16]


if __name__ == "__main__":
    result = candidates()
    expected = [14, 15, 240, 255, 3840, 8192, 12288, 16384,
                32768, 49152, 61440, 65280, 65520]
    if result != expected:
        raise ValueError(f"unexpected transition candidates: {result}")
    print("Level-16 filter leaves the 13 transition candidates of F13")
