"""Compile the release source in a fresh temporary directory and inspect its log."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript" / "power-set-omega-one.tex"
PDF = TEX.with_suffix(".pdf")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(folder):
    env = os.environ.copy()
    env.update(SOURCE_DATE_EPOCH="1798070400", TMP=str(folder),
               TEMP=str(folder), TMPDIR=str(folder))
    version = subprocess.check_output(["pdflatex", "--version"], env=env,
                                      text=True, errors="replace")
    print(version.splitlines()[0])
    no_shell = "--disable-write18" if "MiKTeX" in version else "-no-shell-escape"
    # Keep the reviewed TeX bytes intact. Only the driver's metadata settings
    # vary from a direct call to pdfLaTeX. Use the same job name on all runs.
    driver = folder / TEX.name
    driver.write_text(
        "\\ifdefined\\pdftrailerid\\pdftrailerid{}\\fi\n"
        "\\ifdefined\\pdfinfoomitdate\\pdfinfoomitdate=1\\fi\n"
        "\\ifdefined\\pdfsuppressptexinfo\\pdfsuppressptexinfo=15\\fi\n"
        "\\input{manuscript/power-set-omega-one.tex}\n", encoding="ascii")
    cmd = ["pdflatex", no_shell, "-halt-on-error", "-file-line-error",
           "-interaction=nonstopmode", f"-output-directory={folder}", str(driver)]
    for run in range(1, 4):
        proc = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, errors="replace")
        if proc.returncode != 0:
            raise SystemExit(proc.stdout[-4000:])
        print(f"Pass {run} complete")
    log = (folder / (TEX.stem + ".log")).read_text(encoding="utf-8", errors="replace")
    warnings = [line for line in log.splitlines()
                if re.search(r"(?:Warning:|Overfull |Underfull |Missing character:|^! )", line)
                and "epstopdf Warning: Shell escape feature is not enabled" not in line]
    if warnings:
        raise SystemExit("Review the final log\n" + "\n".join(warnings))
    result = folder / PDF.name
    data = result.read_bytes()
    if not data.startswith(b"%PDF-") or not data.rstrip().endswith(b"%%EOF"):
        raise SystemExit("No complete PDF produced")
    print(f"TeX SHA-256  {digest(TEX)}")
    print(f"PDF SHA-256  {digest(result)}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-pdf", action="store_true",
                        help="require byte identity with the bundled PDF")
    parser.add_argument("--output", type=Path,
                        help="save a copy at a new path outside this project")
    args = parser.parse_args()
    if args.output:
        target = args.output.resolve()
        if target == ROOT or ROOT in target.parents or target.exists():
            raise SystemExit("Choose an unused file path outside the release directory")
    with tempfile.TemporaryDirectory(prefix="power-set-omega-one-") as tmp:
        result = build(Path(tmp))
        if args.check_pdf:
            if digest(PDF) != digest(result):
                raise SystemExit("Different PDF bytes. Compare engine, fonts and package versions.")
            print("Fresh build agrees byte for byte with the bundled PDF.")
        if args.output:
            with result.open("rb") as src, target.open("xb") as dst:
                shutil.copyfileobj(src, dst)
            print(f"Saved {target}")


if __name__ == "__main__":
    main()
