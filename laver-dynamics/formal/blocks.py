"""Build only the dependency closure of the pinned backward compression proof."""
from pathlib import Path
import os
import re
import subprocess
import sys

pin = "d736642700645d84b608f9cf264a91f80889d543"
repo, out = map(Path, sys.argv[1:])
out = out.resolve()
source = out / "external"
source.mkdir(exist_ok=True)
roots = ["exact-values/j11-gamma3/lean", "laver_table_lower_bounds/lean/LaverLowerBounds"]
archive = subprocess.check_output(["git", "-C", repo, "archive", pin, *roots])
subprocess.run(["tar", "-x", "-C", source], input=archive, check=True)
paths = [source / roots[0], (source / roots[1]).parent]
# Select intact declarations by line number from the pinned source. Omit the
# unrelated huge numeral, low product computations, and later restoration corollaries.
def part(name, a, b):
    lines = (paths[0] / (name + ".lean")).read_text().splitlines()
    return "\n".join(lines[a-1:b]) + "\n"


def select(name, body):
    (paths[0] / (name + ".lean")).write_text(body)


select("EndpointArithmetic", part("EndpointArithmetic", 1, 95) + part("IndexRigidity", 12, 19) + "end Gamma11\n")
select("EndpointReduction", part("EndpointReduction", 1, 1) +
       part("EndpointReduction", 3, 26) + "end Gamma11\n")
select("TailRestore", "import CanonicalTables\nnamespace Gamma11\n" +
       part("BlockPrefix", 11, 11) + part("TailRestore", 20, 28) + "end Gamma11\n")
select("BackwardBlocks", part("BackwardBlocks", 1, 79) + "end Gamma11.Backward\n")
select("BackwardCompression", part("BackwardCompression", 1, 112) + "end Gamma11.Backward\n")
select("BackwardBoundary", part("BackwardBoundary", 1, 8) + part("MixedDigits", 41, 55) +
       part("BackwardBoundary", 9, None))
order = {}


def visit(module):
    if module in order or module.split(".")[0] in ("Std", "Init", "Lean"):
        return
    rel = Path(*module.split(".")).with_suffix(".lean")
    path = next((d for d in paths if (d / rel).is_file()), None)
    if path is None:
        raise ValueError("Missing source " + str(rel))
    for dep in re.findall(r"^import\s+([\w.]+)", (path / rel).read_text(), re.M):
        visit(dep)
    order[module] = path, rel


visit("BackwardCompression")
for index, (name, (root, rel)) in enumerate(order.items(), 1):
    target = (out / rel).with_suffix(".olean")
    target.parent.mkdir(exist_ok=True)
    print(index, "/", len(order), name, flush=True)
    result = subprocess.run(["lean", "+leanprover/lean4:v4.36.0", "-o", target, rel],
                            cwd=root, env=dict(os.environ, LEAN_PATH=str(out)),
                            stdout=subprocess.PIPE, text=True)
    if result.returncode:
        print(result.stdout)
        sys.exit(result.returncode)
