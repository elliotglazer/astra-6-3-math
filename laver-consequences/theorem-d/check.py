"""Build the Theorems B, D and E supplement against two pinned repositories."""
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
RECORDS = {
    "AuditB": "theorem-b-axioms.txt",
    "AuditE": "theorem-e-axioms.txt",
    "AuditPeriod": "period32-axioms.txt",
}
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
    if not (args.replay_e or args.replay_b or args.replay_period):
        pin(args.laver, LAVER)
    if (args.q5 / "lean-toolchain").read_bytes() != (ROOT / "lean-toolchain").read_bytes():
        raise SystemExit("Toolchain mismatch")
    targets = INTERFACE if args.interface else ("Q5Bounds",)
    if not (args.interface or args.replay_e or args.replay_b):
        targets += ("Mathlib.Data.Fintype.Pigeonhole",)
    subprocess.run(["lake", "build", *targets], cwd=args.q5, check=True)
    search = output(args.q5, "lake", "env", "printenv", "LEAN_PATH")
    paths = [str(build), *(str(args.q5 / p) for p in search.split(os.pathsep) if p)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    seen = {"Std"}

    def compile_module(name):
        if name in seen or name.startswith(("Q5Bounds.", "Mathlib.")):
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
        if name in ("TheoremD.Audit", "Audit") or name in RECORDS:
            expected = re.findall(r"^#print axioms (\S+)$", contents, re.MULTILINE)
            reports = re.findall(
                r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                result.stdout, re.MULTILINE)
            if (not expected or [n for n, _ in reports] != expected or
                    any(a and not set(a.split(", ")).issubset(AXIOMS) for _, a in reports)):
                raise SystemExit(f"Unexpected axiom report in {name}")
            if name in RECORDS:
                record = ROOT.parent / "verification" / RECORDS[name]
                if result.stdout != record.read_text():
                    raise SystemExit(f"{name} axiom report differs from the recorded run")
        seen.add(name)

    replay = ("TheoremE" if args.replay_e else "TheoremB" if args.replay_b else
              "Period32" if args.replay_period else None)
    if not args.interface:
        for module, audit in (("TheoremE", "AuditE"), ("TheoremB", "AuditB"),
                              ("Period32", "AuditPeriod")):
            if replay is None or module == replay:
                compile_module(audit)
    if replay:
        module = replay
        result = subprocess.run(["leanchecker", "-v", module], cwd=ROOT, check=True,
                                env=dict(env, LEAN_NUM_THREADS="2"), text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="")
        expected = {n for n in seen if n == module or n.startswith(module + ".")}
        actual = set(re.findall(r"^replaying (\S+)$", result.stdout, re.MULTILINE))
        if expected != actual:
            raise SystemExit(f"{module} replay did not cover exactly the compiled modules")
        print(f"Passed {module} check and kernel replay")
        return
    compile_module("TheoremD.Audit")
    if not args.interface:
        compile_module("Audit")
    print("Passed", "interface check" if args.interface else "full check")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q5", type=Path, help="clean checkout of apgoucher/q5_bounds")
    parser.add_argument("laver", type=Path, nargs="?",
                        help="clean checkout of hzyhhzy/laver-table-results")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay-e", action="store_true",
                      help="check E with the basic D proof, then replay E with leanchecker")
    mode.add_argument("--replay-b", action="store_true",
                      help="check B and replay its modules with leanchecker")
    mode.add_argument("--replay-period", action="store_true",
                      help="check and replay the finite equation application of D")
    mode.add_argument("--interface", action="store_true",
                      help="check D with reflection as a parameter and skip B and E")
    args = parser.parse_args()
    if not (args.replay_e or args.replay_b or args.replay_period) and args.laver is None:
        parser.error("the full and interface builds require a laver-table-results checkout")
    with tempfile.TemporaryDirectory(prefix="theorem-d-") as directory:
        check(args, Path(directory))
