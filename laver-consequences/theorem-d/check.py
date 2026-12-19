"""Build the Theorem D supplement against two pinned repositories."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
Q5 = "4997b0cf25f2ae8cf2633c07cab80b379aacd09c"
LAVER = "d736642700645d84b608f9cf264a91f80889d543"
INTERFACE = (
    "Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive",
    "Q5Bounds.Q5.Lower.LeastWitness",
    "Q5Bounds.Q5.Lower.UniformBound",
    "Q5Bounds.Q5.Lower.AtlasEntrance",
    "Q5Bounds.Q5.Lower.Lift",
    "Q5Bounds.Q5.Lower.Epsilon",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def output(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def pin(repo, revision):
    if output(repo, "git", "rev-parse", "HEAD") != revision:
        raise SystemExit(f"Expected {repo} at {revision}")
    if output(repo, "git", "status", "--porcelain"):
        raise SystemExit(f"Expected a clean checkout at {repo}")


def check(args, build):
    pin(args.q5, Q5)
    pin(args.laver, LAVER)
    if (args.q5 / "lean-toolchain").read_bytes() != (ROOT / "lean-toolchain").read_bytes():
        raise SystemExit("Toolchain mismatch")
    targets = INTERFACE if args.interface else ("Q5Bounds",)
    subprocess.run(["lake", "build", *targets], cwd=args.q5, check=True)
    search = output(args.q5, "lake", "env", "printenv", "LEAN_PATH")
    paths = [str(build), *(str(args.q5 / p) for p in search.split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    seen = {"Std"}

    def compile_module(name):
        if name in seen or name.startswith("Q5Bounds."):
            return
        if name.startswith("LaverLowerBounds."):
            root = args.laver / "laver_table_lower_bounds/lean"
        elif name.startswith("ProofLength."):
            root = args.laver / "finite-order/lean"
        else:
            root = ROOT
        path = name.replace(".", "/")
        source = root / (path + ".lean")
        dest = build / (path + ".olean")
        contents = source.read_text()
        for dep in re.findall(r"^import ([\w.]+)$", contents, re.MULTILINE):
            compile_module(dep)
        dest.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-R", root, "-o", dest]
        if root == ROOT:
            cmd.extend(["-s", "16384", "-DautoImplicit=false",
                        "-DmaxHeartbeats=1600000", "-DmaxRecDepth=8000"])
        print(name, flush=True)
        result = subprocess.run([*cmd, source], cwd=ROOT, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if name in ("TheoremD.Audit", "Audit"):
            expected = re.findall(r"^#print axioms (\S+)$", contents, re.MULTILINE)
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
            if (not expected or [n for n, _ in reports] != expected or
                    any(not set(a.split(", ")).issubset(AXIOMS) for _, a in reports)):
                raise SystemExit(f"Unexpected axiom report in {name}")
        seen.add(name)

    compile_module("TheoremD.Audit")
    if not args.interface:
        compile_module("Audit")
    print("Passed", "interface check" if args.interface else "full check")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q5", type=Path, help="clean checkout of apgoucher/q5_bounds")
    parser.add_argument("laver", type=Path, help="clean checkout of hzyhhzy/laver-table-results")
    parser.add_argument("--interface", action="store_true",
                        help="stop with the source deduction as an explicit parameter")
    with tempfile.TemporaryDirectory(prefix="theorem-d-") as directory:
        check(parser.parse_args(), Path(directory))
