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


def check(upstream, output):
    def git(*args):
        return subprocess.check_output(["git", "-C", upstream, *args], text=True).strip()

    if git("rev-parse", "HEAD") != PIN or git("status", "--porcelain"):
        sys.exit(f"Expected a clean checkout at {PIN}")

    roots = {
        "Consequences": LEAN,
        "Tables": HERE,
        "Concrete": HERE,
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
            env=env, cwd=LEAN, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode or name in {"Tables", "Concrete"}:
            print(result.stdout)
        result.check_returncode()
        if name in {"Tables", "Concrete"}:
            reports = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
            if len(reports) != text.count("#print axioms") or any(
                set(report.split(", ")) - AXIOMS for report in reports
            ):
                sys.exit("Unexpected axiom report")
        built.add(name)

    build("Concrete")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 build.py PATH_TO_LAVER_TABLE_RESULTS")
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
