"""Verify the release manifest, origin table, review bindings and local links."""
import csv
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SHA = re.compile("[0-9a-f]{64}")
LINK = re.compile(r"\[[^\]\n]*\]\(([^()\s]+)\)")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_files():
    files = {}
    for path in ROOT.rglob("*"):
        require(not path.is_symlink(), f"Unexpected symbolic link {path}")
        if "__pycache__" in path.parts or not path.is_file():
            continue
        name = path.relative_to(ROOT).as_posix()
        if name != "SHA256SUMS":
            files[name] = path
    pending = files.copy()
    digests = {}
    for row in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, sep, name = row.partition("  ")
        require(sep and SHA.fullmatch(expected) and name in pending,
                f"Unknown, repeated or invalid entry {row}")
        path = pending.pop(name)
        require(path.stat().st_size, f"Empty file {name}")
        require(digest(path) == expected, f"SHA-256 mismatch for {name}")
        digests[name] = expected
    require(not pending, f"Unlisted files {sorted(pending)}")
    return files, digests


def check_origins(files, digests):
    paths = {s for s in files if s.startswith(("research/history/", "research/working/"))}
    ids = {}
    with files["research/ORIGINS.tsv"].open(encoding="utf-8", newline="") as fp:
        rows = csv.reader(fp, delimiter="\t")
        require(next(rows) == ["id", "path", "status", "source_sha256", "stored_sha256",
                               "description"], "Unexpected origins header")
        for key, path, status, source, stored, description in rows:
            require(key not in ids and path in paths and description, f"Bad row {key}")
            paths.remove(path)
            require(SHA.fullmatch(source) and stored == digests[path], f"Bad digest {key}")
            if key == "AH0":
                require(status == "layout-text-extract" and source != stored
                        and source == "5ed77b525f9f972d8e4f1a0128a11b94852f1fb1577730f544d4769e534db8f0",
                        "Missing source distinction for earlier PDF")
            else:
                require(status == "original" and source == stored, f"Bad original {key}")
            ids[key] = path
    require(not paths and set(ids) == {
        "AH0", "W1", "W2", "W3", "W4", "D0", "D1", "D2",
        "J0", "V1", "V2", "V3", "V4"
    }, f"Archive coverage mismatch {paths}")
    ids["J1"] = "manuscript/amorphous-atoms.tex"
    bindings = [("D1", "V1"), ("D1", "V2"), ("D2", "V2"),
                ("V1", "V2"), ("J0", "V3"), ("W2", "V3"),
                ("J0", "V4"), ("J1", "V4"), ("V3", "V4")]
    for obj, review in bindings:
        body = files[ids[review]].read_text(encoding="utf-8")
        require(digests[ids[obj]] in body, f"Wrong review object {review} -> {obj}")
    for name in ["verification/FINDINGS.md", "verification/RELEASE.md"]:
        body = files[name].read_text(encoding="utf-8")
        for version in ["D0", "D1", "D2", "J0", "J1"]:
            require(digests[ids[version]] in body, f"{name} lacks {version} digest")
    require(digests["manuscript/amorphous-atoms.pdf"] in
            files["verification/RELEASE.md"].read_text(encoding="utf-8"),
            "Wrong release PDF digest")
    return len(ids) - 1, len(bindings)


def check_links(files):
    targets = {path.resolve() for path in files.values()} | {ROOT / "SHA256SUMS"}
    count = 0
    for path in files.values():
        if path.suffix != ".md":
            continue
        for link in LINK.findall(path.read_text(encoding="utf-8")):
            if link.startswith("https://"):
                continue
            dest, _, frag = link.partition("#")
            target = (path.parent / dest).resolve() if dest else path
            require(target in targets, f"Missing local target {link} from {path.name}")
            if frag:
                require(frag.startswith("L") and target.suffix == ".tex",
                        f"Unsupported reference {link}")
                lines = target.read_text(encoding="utf-8").splitlines()
                require(frag[1:].isdigit() and 1 <= int(frag[1:]) <= len(lines),
                        f"Bad source line {link}")
            count += 1
    return count


def main():
    files, digests = check_files()
    origins, bindings = check_origins(files, digests)
    links = check_links(files)
    print(f"Verified {len(files)} SHA-256 entries, {origins} historical files, "
          f"{bindings} review bindings and {links} local Markdown links.")
    print("This checks the release files, not the mathematical arguments.")


if __name__ == "__main__":
    main()
