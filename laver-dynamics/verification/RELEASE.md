# Reproducing research draft 0.1.0

19 December 2026 · [Scope](../PROJECT.md) · [Handoff](../RESEARCH.md) · [Findings](FINDINGS.md)

Run from the repository root on a clean checkout with Python 3.12.3, g++ 13.3.0, pdfTeX 1.40.25 (TeX Live 2023/Debian), Latin Modern, AMS classes, booktabs, microtype, geometry and hyperref.

```sh
python3 laver-dynamics/verification/check.py
```

The [checker](check.py) checks every file in [the manifest](../SHA256SUMS), rejects missing and extra files, checks local Markdown link targets, and runs the three checks below in a temporary directory. For a standalone integrity check run `sha256sum -c SHA256SUMS` inside the project directory. The manifest excludes itself. No network requests or additional data files are needed.

## K1 · Table counts

[rows.cpp](rows.cpp) · [expected output](rows.txt). The generator stores one period of each of the 1,048,576 rows at level 20. The verifier separately checks the identity row, divisibility of lengths, strict order before the final zero, the first column and every cyclic successor equation. These imply the table by descending row induction, including the wrap from the final zero back to the first entry. In a negative test the final singleton row is corrupted, rejected and restored before verification and counting.

The reversed row index is obtained by subtracting the compressed word and one from the table size. All words fit in 20 bits and all shifts use unsigned 32-bit integers with shift counts at most 20. The program counts the byte and 16-bit cases of G9 and the four-bit patterns in G14 and G16. The earlier level-16 count is retained as a cross-check. A level-20 enumeration is needed here only for the improved numerical interval. This check trusts the compiler, standard library and execution environment.

## K2 · Bounds and examples

[finite.py](finite.py) · [expected output](finite.txt). Python integer and rational arithmetic checks the starting inequalities, induction estimates at 256, ratio for the second induction term, the exceptional probability at 256, and the two final mass bounds. The exponent of the first induction term is a decreasing quadratic on the range in question. The truncation used in the final comparison rounds the remaining error upwards.

A second generator uses full residue tables at levels 1 through 6. It checks all distributivity equations, strict image drops, stabilization and threshold comparisons there. It enumerates every coloring for widths 2 through 4 with level times width at most 12, computes the longest zero-free paths by recursion, and checks the twist count and predicted retraction for every input. These examples provide the table in B §1. They do not test arbitrary levels or settle the Fibonacci-term question.

## K3 · Documents

The script runs pdfLaTeX three times per paper with shell escape disabled, checks the final logs, then requires byte equality with both committed PDFs. The TeX suppresses volatile metadata. Font or distribution changes may affect the bytes. These tests cover integrity and reproducibility. The mathematical claims remain subject to review.

## Separate Lean checks

The [Lean build instructions](../formal/README.md) give the two pinned Git inputs. After cloning, run `bash laver-dynamics/formal/check.sh "$deps/hu" "$deps/blocks"` from the repository root. It checks the 28 shelf and braid declarations first and then the 18 probability declarations. The Python checker covers integrity of these files and runs K1–K3. Run the Lean command separately to check proofs.
