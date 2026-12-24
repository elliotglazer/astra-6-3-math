"""Check the optional bridge against an unmodified, pinned upstream checkout."""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

PIN = "d736642700645d84b608f9cf264a91f80889d543"
HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


DEFAULT = ("Concrete", "Wrapper", "PureGame", "Compact", "ColorPath", "PathBar", "InfiniteColor")


def check(upstream, output, *, project=LEAN, targets=DEFAULT):
    def git(*args):
        return subprocess.check_output(["git", "-C", upstream, *args], text=True).strip()

    if git("rev-parse", "HEAD") != PIN or git("status", "--porcelain"):
        sys.exit(f"Expected a clean checkout at {PIN}")

    local = {
        "Tables", "Concrete", "TraceFormula", "Digits", "ColorArithmetic", "ColorFormula",
        "TreeRecords", "TreeCoding", "TreeMaps", "TreeLevel", "TreeFormula",
        "Transfer", "Wrapper", "Crossing", "History", "RecordTerm", "PureGame",
        "Bar", "Compact", "ColorBar", "ColorCompact", "ColorPath",
        "Route", "SelectPath", "IteratePath", "PathBar", "PathModel", "InfiniteColor",
    }
    roots = {
        "Consequences": LEAN,
        **{name: HERE for name in local},
        "LaverLowerBounds": upstream / "laver_table_lower_bounds/lean",
    }
    built = {"Std"}
    env = dict(os.environ, LEAN_PATH=str(output))

    def build(name):
        if name in built:
            return
        src = roots.get(name.split(".")[0], upstream / "finite-order/lean")
        rel = Path(*name.split(".")).with_suffix(".lean")
        text = (src / rel).read_text(encoding="utf-8")
        for dep in re.findall(r"^import ([\w.]+)$", text, re.M):
            build(dep)
        obj = output / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(name, flush=True)
        result = subprocess.run(
            ["lean", "-R", src, "-o", obj, src / rel],
            env=env, cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode or name in local:
            print(result.stdout)
        result.check_returncode()
        if name in local:
            reports = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
            empty = result.stdout.count("does not depend on any axioms")
            if len(reports) + empty != text.count("#print axioms") or any(
                set(report.split(", ")) - AXIOMS for report in reports
            ):
                sys.exit("Unexpected axiom report")
        built.add(name)

    for target in targets:
        build(target)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 build.py PATH_TO_LAVER_TABLE_RESULTS")
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
