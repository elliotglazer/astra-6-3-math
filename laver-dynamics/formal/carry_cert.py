"""Find candidate rank bounds for the four-bit carries. Lean checks every edge."""
from pathlib import Path
import sys

from bytes_cert import build, emit, needed, pack


def labels():
    for k in range(1, 15):
        word = int("".join(c * 4 for c in f"{k:04b}"), 2)
        unit = (word + 1) & -(word + 1)
        for i in range(1, 14 if k == 14 else 15):
            yield 15 * k + i, word + unit * i


def hits(row):
    # Valuations before the first zero, at columns 1, 2, 4, ...
    for i in range(len(row).bit_length() - 1):
        x = row[2**i - 1]
        yield (x & -x).bit_length() - 1


def search(rows):
    actions = [list(hits(row)) for row in rows]
    bounds, links = {}, {}
    for y in range(65534, 0, -1):
        h = actions[y]
        r = len(h)
        # Try one extra step after a hit at level 256.
        b = r & -r
        bounds[y] = min(17, r + b + 1) if h[r - b] else 17
        # A nonzero product z = y*w exceeds y, so its bound is available.
        for w in (1, 2, 3, 4, 8, 14, 15):
            if w >= len(rows[y]):
                break
            z = rows[y][w - 1]
            if z > 65534:
                break
            # The last value for 14 comes from square scaling.
            for i, j in enumerate(actions[w] + ([16] if w == 14 else [])):
                if j >= bounds[y]:
                    break
                if (h[i] if i < r else 16) >= bounds[z]:
                    bounds[y] = j
                    links[y] = w, i, z

    used = set()
    for _, y in labels():
        assert bounds[y] <= 4
        while y not in used:
            used.add(y)
            if y not in links:
                break
            y = links[y][2]
    index = {y: n for n, y in enumerate(sorted(used, reverse=True))}
    for y, n in index.items():
        if y in links:
            w, i, z = links[y]
            assert index[z] < n
            yield y, bounds[y], w, i, bounds[y], index[z]
        else:
            i = len(actions[y])
            w = 15 if i == 4 else 2**(i-1)
            yield y, bounds[y], w, i, bounds[y]-1, len(index)


def generate():
    rows = build(65536)
    nodes = list(search(rows))
    roots = [0] * 225
    index = {node[0]: n for n, node in enumerate(nodes)}
    for slot, y in labels():
        roots[slot] = index[y]
    tasks = []
    for y, _, w, i, _, _ in nodes:
        tasks.extend([(y, w), (y, 2**i), (w, 2**i)])
    data = emit(rows, needed(rows, tasks), "GuardRows", "aligned16 Small.data", "bound16")
    fields = ("label", "bound", "factor", "column", "hit", "child")
    arrays = "".join(f"def {name} := get {pack(values)}\n"
                     for name, values in zip(fields, zip(*nodes)))
    return f"""import ByteData
namespace Laver.Dynamics.Cert
{data}
namespace GuardRows
def size := {len(nodes)}
{arrays}def root := get {pack(roots)}
end GuardRows
end Laver.Dynamics.Cert
"""


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(generate())
