"""Build the pinned compression library and extract the finite square induction."""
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


# Fixed inclusive line ranges in the pinned archive.
def part(name, a, b):
    lines = (paths[0] / (name + ".lean")).read_text().splitlines()
    return "\n".join(lines[a-1:b]) + "\n"


# Compile the finite fragments needed for the square induction. Reuse the
# same archive and select before editing the backward compression modules.
def square_inputs():
    low = paths[1] / "LaverLowerBounds/LowConstants.lean"
    lift = "\n".join(low.read_text().splitlines()[8:22])
    return (
        "import BackwardCompression\nset_option autoImplicit false\n"
        "namespace LaverLowerBounds.FiniteTable\n" + lift +
        "\nend LaverLowerBounds.FiniteTable\nnamespace Gamma11\n"
        "open LaverLowerBounds LaverLowerBounds.FiniteTable\n"
        + part("BlockPrefix", 19, 24) + part("BlockPrefix", 47, 51)
        + part("TailRestore", 11, 19) + part("TailRestore", 30, 125)
        + "namespace Backward\n" + part("BackwardBlocks", 81, 135)
        + part("BackwardCompression", 113, 113) + "end Backward\n"
        + part("EndpointReduction", 27, 77) + part("EndpointGrowth", 8, 127)
        + part("IndexRigidity", 21, 159) + part("CriticalSixteen", 117, 132)
        + part("WideCrossing", 20, 28) + part("WideCrossing", 78, 86)
        + part("WideCrossing", 145, 146) + part("BinarySlices", 10, 78)
        + part("BinarySlices", 115, 123) + part("DiagonalHom", 70, 82)
        + part("DiagonalHom", 155, 167) + "end Gamma11\n"
    )


def finite_stretches():
    # The upstream only uses FirstRowUnbounded through shifted_action_bound.
    # Carry.lean supplies that estimate and the guarded multiplication directly.
    # Drop the two now redundant parameters and their arguments throughout.
    body = (part("ShiftedCrossing", 9, 247) + part("ShiftedPeriods", 11, 89)
            + part("NativeStretch", 10, 131) + part("DoubleWidths", 10, 81))
    for text, expected in [
        (" (H : TableElement.FirstRowUnbounded) (law : FiniteBlockLaw)", 2),
        (" (H : FirstRowUnbounded) (law : FiniteBlockLaw)", 6),
        (" H law", 13),
    ]:
        if body.count(text) != expected:
            raise ValueError(f"Unexpected number of occurrences of {text!r}")
        body = body.replace(text, "")
    return ("import Carry\nset_option autoImplicit false\nnamespace Gamma11\n"
            "open LaverLowerBounds LaverLowerBounds.FiniteTable Backward\n"
            + body + "end Gamma11\n")


(out / "SquareInputs.lean").write_text(square_inputs())
(out / "FiniteStretches.lean").write_text(finite_stretches())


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
