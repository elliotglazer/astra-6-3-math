"""Rebuild the Laver sources under the toolchain of a pinned Hindman proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))
from bridge import build

PIN = "09b8fde6e5cd5c7217c93f212b5162092aaa848b"
PATCHED = {
    "StrongPNT": "bfb16ded6c8c83aae0191075cd4cfce5dff680e561cece16b7874f2def07f195",
    "PrimeNumberTheoremAnd": "b39f76058f9d1f64106f014ab1269f500d8dd337fe7a44ad88e9b695cacc162c",
}


def pin(path, commit, patch=None):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=path)

    if git("rev-parse", "HEAD").decode().strip() != commit:
        sys.exit(f"Expected {path} at {commit}")
    status = git("status", "--porcelain")
    if patch is None:
        if status:
            sys.exit(f"Expected a clean checkout at {path}")
        return
    # The upstream patches also create files absent from git diff HEAD.
    files = git("ls-files", "-z", "--cached", "--others", "--exclude-standard")
    digest = hashlib.sha256()
    for rel in sorted(files.split(b"\0")[:-1]):
        digest.update(rel + b"\0")
        digest.update(hashlib.sha256((path / os.fsdecode(rel)).read_bytes()).digest())
    if digest.hexdigest() != patch:
        sys.exit(f"Check the Lean 4.34.1 compatibility patch for {path}")


def prepare(hsp, laver, out):
    pin(hsp, PIN)
    packages = hsp / ".lake/packages"
    deps = json.loads((hsp / "lake-manifest.json").read_text())["packages"]
    pins = {p["name"]: p["rev"] for p in deps}
    for name in ("OAI", "mathlib", *PATCHED):
        pin(packages / name, pins[name], PATCHED.get(name))

    build.check(laver, out, project=hsp,
                targets=("Concrete", "InfiniteColor", "Consequences.ColorRounds"))


def finish(hsp, objects, out):
    packages = hsp / ".lake/packages"
    # A standard upstream Lake build or a separate build of just Main's imports.
    project = hsp if objects is None else packages / "mathlib"
    search = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip()
    paths = [project / p for p in search.split(os.pathsep) if p]
    if objects is not None:
        paths.insert(0, objects)
    for module in ("HindmanSumsProducts/Main", "OAI/Combinatorics/SumProduct/Alignment/RawMenu"):
        if not any((p / (module + ".olean")).is_file() for p in paths):
            sys.exit(f"Missing compiled module {module}")

    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *paths])))
    result = subprocess.run(
        ["lean", "--trust=0", "-R", HERE, "-o", out / "FromHindman.olean",
         HERE / "FromHindman.lean"], cwd=hsp, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    print(result.stdout.decode(), end="")
    result.check_returncode()
    audit = HERE.parent / "verification/hindman-axioms.txt"
    if result.stdout != audit.read_bytes():
        sys.exit("Hindman axiom audit differs")
    lines = result.stdout.decode().splitlines()
    if len(lines) != (HERE / "FromHindman.lean").read_text().count("#print axioms"):
        sys.exit("Missing axiom report")
    for line in lines:
        _, sep, axioms = line.partition(" depends on axioms: [")
        if not sep or not axioms.endswith("]") or set(axioms[:-1].split(", ")) - build.AXIOMS:
            sys.exit(f"Unexpected axiom report {line}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hindman", type=Path)
    parser.add_argument("laver", type=Path)
    parser.add_argument("--objects", type=Path, help="separate build of Main's import closure")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        prepare(args.hindman.resolve(), args.laver.resolve(), Path(tmp))
        finish(args.hindman.resolve(), args.objects.resolve() if args.objects else None, Path(tmp))
