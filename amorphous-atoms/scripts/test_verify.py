"""Negative controls for verify.py using only in-memory changes."""
from unittest.mock import patch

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
    source = "manuscript/amorphous-atoms.tex"
    real_hash = verify.digest

    def changed_hash(path):
        return "f" * 64 if path == files[source] else real_hash(path)

    with patch.object(verify, "digest", changed_hash):
        expect_rejection(verify.check_files, f"SHA-256 mismatch for {source}")
    altered = digests.copy()
    altered[source] = "0" * 64
    expect_rejection(lambda: verify.check_origins(files, altered),
                     "Wrong review object V4 -> J1")
    # Keep the first test link independent of the checkout's directory order.
    missing = {"README.md": files["README.md"], **files}
    missing.pop("manuscript/amorphous-atoms.pdf")
    expect_rejection(lambda: verify.check_links(missing),
                     "Missing local target manuscript/amorphous-atoms.pdf")
    print("All three controls passed using only in-memory changes.")


if __name__ == "__main__":
    main()
