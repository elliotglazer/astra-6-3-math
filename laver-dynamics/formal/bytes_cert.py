"""Generate untrusted candidates for the level 8 and level 16 Lean checks."""
from pathlib import Path
import sys


def build(size):
    rows = [list(range(1, size)) + [0]] + [None] * (size - 1)
    for a in range(size - 1, 0, -1):
        row = [(a + 1) % size]
        while row[-1]:
            prev = rows[row[-1]]
            row.append(prev[a % len(prev)])
        rows[a] = row
    return rows


def needed(rows, tasks):
    # Multiples of 256 have a separate formula. Other rows have period
    # dividing 256, or 16 if the first available nibble is mixed.
    length = {}
    tasks = list(tasks)
    while tasks:
        a, b = tasks.pop()
        if a % 256 == 0:
            continue
        bound = 16 if 0 < a % 16 < 15 or (a % 16 == 15 and 15 < a % 256 < 255) else 256
        end = max(1, min(b % bound, len(rows[a])))
        old = length.get(a, 0)
        if end > old:
            length[a] = end
            tasks.extend((x, a + 1) for x in rows[a][max(0, old-1):end-1])
    return length


def pack(values):
    return "0x" + "".join(f"{v:04x}" for v in reversed(values))


def array(values, start=0):
    # Shorter numerals keep parsing and kernel shifts inexpensive.
    if len(values) <= 2048:
        return f"get {pack(values)} (i-{start})"
    m = len(values)//2
    left, right = array(values[:m], start), array(values[m:], start+m)
    return f"(if i < {start+m} then {left} else {right})"


def emit(rows, length, label, aligned, bound):
    keys = sorted(length)
    offsets, lengths, cells, slots = [], [], [], [0] * 256
    # Offset the low bytes to get distinct slots for all supported rows.
    used = {}
    for i, a in enumerate(keys):
        hi, lo = divmod(a, 256)
        if i == 0 or a // 256 != keys[i-1] // 256:
            group = [k % 256 for k in keys if k // 256 == hi]
            while any(slots[hi] + x in used for x in group):
                slots[hi] += 1
        used[slots[hi] + lo] = i
        offsets.append(len(cells))
        lengths.append(length[a])
        cells.extend(rows[a][:length[a]])
    lookup = [used.get(i, len(keys)) for i in range(max(used)+1)]
    return f"""
namespace {label}
private def keys (i : Nat) := {array(keys)}
private def offsets (i : Nat) := {array(offsets)}
private def lengths (i : Nat) := {array(lengths)}
private def cells (i : Nat) := {array(cells)}
private def slots (i : Nat) := {array(slots)}
private def lookup (i : Nat) := {array(lookup)}

def index (a : Nat) := lookup (slots (a/256) + a%256)
def data : Data where
  size := {len(keys)}
  key := keys
  index := index
  len a := lengths (index a)
  cell a j := cells (offsets (index a) + (j-1))
  bound := {bound}
  aligned := {aligned}

end {label}
"""


def generate():
    small, wide = build(256), build(65536)
    tasks = [(a, b) for a in range(1, 256) for b in (len(small[a]), 4, 16)]
    return """import ByteRules
namespace Laver.Dynamics.Cert

def get (x i : Nat) : Nat := (x >>> (16*i)) % 65536
""" + emit(small, {a: len(small[a]) for a in range(1, 256)}, "Small",
           "fun _ b ↦ b % 256", "fun _ ↦ 256") + emit(wide, needed(wide, tasks), "Wide",
           "aligned16 Small.data", "bound16") + """
end Laver.Dynamics.Cert
"""


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(generate())
