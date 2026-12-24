"""Negative controls for verify.py using only in-memory changes."""
from unittest.mock import patch

import json
import verify


def expect_rejection(check, reason):
    try:
        check()
    except SystemExit as exc:
        if not str(exc).startswith(reason):
            raise RuntimeError(f"Unexpected reason for failure: {exc}") from exc
        print(f"Rejected: {exc}")
    else:
        raise RuntimeError(f"Accepted a negative control: {reason}")


def main():
    files, digests = verify.check_files()
    source = "manuscript/power-set-omega-one.tex"
    real_hash = verify.digest

    def changed_hash(path):
        return "f" * 64 if path == files[source] else real_hash(path)

    with patch.object(verify, "digest", changed_hash):
        expect_rejection(verify.check_files, f"SHA-256 mismatch for {source}")
    altered = digests.copy()
    altered[source] = "0" * 64
    expect_rejection(lambda: verify.check_origins(files, altered),
                     "Wrong release source for edit sequence")
    versions = json.loads(files["research/working/revisions.json"].read_text(encoding="utf-8"))
    versions["R1_to_D2"][0]["insert"].append("% altered line")
    expect_rejection(lambda: verify.replay(files[source].read_bytes(), versions),
                     "Wrong replay result D2")
    # Keep the first test link independent of the checkout's directory order.
    missing = {"README.md": files["README.md"], **files}
    missing.pop("manuscript/power-set-omega-one.pdf")
    expect_rejection(lambda: verify.check_links(missing),
                     "Missing local target manuscript/power-set-omega-one.pdf")
    print("All four controls passed using only in-memory changes.")


if __name__ == "__main__":
    main()
