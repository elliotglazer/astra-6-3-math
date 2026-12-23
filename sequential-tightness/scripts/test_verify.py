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
    source = "manuscript/sequential-tightness.tex"
    real_hash = verify.digest

    def changed_hash(path):
        return "f" * 64 if path == files[source] else real_hash(path)

    with patch.object(verify, "digest", changed_hash):
        expect_rejection(verify.check_files, f"SHA-256 mismatch for {source}")
    altered = digests.copy()
    altered[source] = "0" * 64
    expect_rejection(lambda: verify.check_origins(files, altered),
                     "Wrong review object V02 -> D2")
    missing = files.copy()
    missing.pop("manuscript/sequential-tightness.pdf")
    expect_rejection(lambda: verify.check_links(missing),
                     "Missing local target manuscript/sequential-tightness.pdf")
    print("All three controls passed using only in-memory changes.")


if __name__ == "__main__":
    main()
