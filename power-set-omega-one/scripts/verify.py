"""Verify the release manifest, origin table, review bindings and local links."""
import csv
import hashlib
import json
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
            kind = "reverse-edits" if key == "E1" else (
                "release-note" if key.startswith("H") else "original")
            require(status == kind and source == stored, f"Bad source or kind {key}")
            ids[key] = path
    require(not paths and ids == {
        "N0": "research/history/linear-orbits.md",
        "W2": "research/history/main.tex",
        "W1": "research/history/omega-one.tex",
        "H1": "research/working/heights.md",
        "H2": "research/working/orbits.md",
        "H3": "research/working/quotients.md",
        "H4": "research/working/definitions.md",
        "E1": "research/working/revisions.json",
    }, f"Archive coverage mismatch {paths}")
    source = "manuscript/power-set-omega-one.tex"
    pdf = "manuscript/power-set-omega-one.pdf"
    versions = json.loads(files[ids["E1"]].read_text(encoding="utf-8"))
    pins = versions["sha256"]
    require(set(pins) == {"D1", "D2", "R1"} and pins["R1"] == digests[source],
            "Wrong release source for edit sequence")
    replay(files[source].read_bytes(), versions)
    for name in ["verification/FINDINGS.md", "verification/RELEASE.md"]:
        body = files[name].read_text(encoding="utf-8")
        for key in ["N0", "W1", "W2"]:
            require(digests[ids[key]] in body, f"{name} lacks {key} digest")
        for key, pin in pins.items():
            require(pin in body, f"{name} lacks {key} digest")
    require(digests[pdf] in files["verification/RELEASE.md"].read_text(encoding="utf-8"),
            "Wrong release PDF digest")
    return len(ids)


def replay(data, versions):
    pins = versions["sha256"]
    require(hashlib.sha256(data).hexdigest() == pins["R1"], "Wrong replay input")
    lines = data.decode("utf-8").split("\n")
    for start, end in [("R1", "D2"), ("D2", "D1")]:
        limit = len(lines)
        for edit in versions[f"{start}_to_{end}"]:
            pos, length = edit["line"] - 1, edit["remove"]
            require(0 <= pos <= pos + length <= limit and pos < limit,
                    "Out-of-order or invalid edit")
            lines[pos:pos+length] = edit["insert"]
            limit = pos
        raw = "\n".join(lines).encode("utf-8")
        require(hashlib.sha256(raw).hexdigest() == pins[end], f"Wrong replay result {end}")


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
    origins = check_origins(files, digests)
    links = check_links(files)
    print(f"Verified {len(files)} SHA-256 entries, {origins} research records, "
          f"two TeX predecessors and {links} local Markdown links.")
    print("These checks cover file integrity only.")


if __name__ == "__main__":
    main()
