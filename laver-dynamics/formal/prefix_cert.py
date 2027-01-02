"""Untrusted level-20 prefixes for the last byte of the all-ones branch."""
from functools import cache
from pathlib import Path
import sys

N = 1 << 20
rows = {}


@cache
def stride(a):
    if a % 16 == 0:
        for block, guard in ((65536, 16), (256, 256), (16, 16)):
            if a % block == 0 and cell(a + block - 1, guard) == 0:
                return block
    return 1


def cell(a, j):
    if not a:
        return j % N
    b = stride(a)
    if b > 1:
        return (cell(a + b - 1, (j-1)//b + 1) - (-j % b)) % N
    r = rows.setdefault(a, [(a+1) % N])
    while len(r) < j and r[-1]:
        r.append(cell(r[-1], a+1))
    return r[(j-1) % len(r)]


def pack(values, start=0):
    if len(values) <= 2048:
        data = "".join(f"{v:05x}" for v in reversed(values))
        return f"at20 0x{data} (i-{start})"
    mid = len(values)//2
    l, r = pack(values[:mid], start), pack(values[mid:], start+mid)
    return f"(if i < {start+mid} then {l} else {r})"


def generate():
    for a in range(1, 256):
        cell(a, 4)
    keys = sorted(rows)
    # Hash the sparse low bytes by sliding each group to a free set of slots.
    groups = {}
    for i, a in enumerate(keys):
        groups.setdefault(a//256, {})[a%256] = i
    base = [0]*4096
    slots = {}
    for k in sorted(groups, key=lambda k: -len(groups[k])):
        while any(base[k]+x in slots for x in groups[k]):
            base[k] += 1
        for x, i in groups[k].items():
            slots[base[k]+x] = i
    lookup = [slots.get(i, len(keys)) for i in range(max(slots)+1)]
    offsets, lengths, cells = [], [], []
    for a in keys:
        offsets.append(len(cells))
        lengths.append(len(rows[a]))
        cells.extend(rows[a])
    out = """import Prefix
namespace Laver.Dynamics.Cert.Twenty

private def at20 (v i : Nat) : Nat := (v >>> (20*i)) % 1048576
"""
    for name in ('keys', 'base', 'lookup', 'lengths', 'offsets', 'cells'):
        out += f"private def {name} (i : Nat) : Nat := {pack(locals()[name])}\n"
    return out + f"""
def data : Prefix where
  size := {len(keys)}
  key := keys
  index a := lookup (base (a/256) + a%256)
  len := lengths
  cell i j := cells (offsets i + j)

end Laver.Dynamics.Cert.Twenty
"""


if __name__ == "__main__":
    sys.setrecursionlimit(20000)
    Path(sys.argv[1]).write_text(generate())
