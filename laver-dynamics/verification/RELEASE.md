# Reproducing research draft 0.10.0

22 December 2026 · [Scope](../PROJECT.md) · [Handoff](../RESEARCH.md) · [Findings](FINDINGS.md)

Run from the repository root on a clean checkout with Python 3.12.3, g++ 13.3.0, pdfTeX 1.40.25 (TeX Live 2023/Debian), Latin Modern, AMS classes, booktabs, microtype, geometry and hyperref.

```sh
python3 laver-dynamics/verification/check.py
```

The [checker](check.py) checks every file in [the manifest](../SHA256SUMS), rejects missing and extra files, checks local Markdown link targets, and runs the checks below in a temporary directory. For a standalone integrity check run `sha256sum -c SHA256SUMS` inside the project directory. The manifest excludes itself. No network requests or additional data files are needed.

## K1 · Table counts

[rows.cpp](rows.cpp) · [expected output](rows.txt). The generator stores one period of each of the 1,048,576 rows at level 20. The verifier separately checks the identity row, divisibility of lengths, strict order before the final zero, the first column and every cyclic successor equation. These imply the table by descending row induction, including the wrap from the final zero back to the first entry. In a negative test the final singleton row is corrupted, rejected and restored before verification and counting.

The reversed row index is obtained by subtracting the compressed word and one from the table size. All words fit in 20 bits and all shifts use unsigned 32-bit integers with shift counts at most 20. The program counts the byte and 16-bit cases of G9 and the four-bit patterns in G14 and G16. The earlier level-16 count is retained as a cross-check. The separate Lean proof uses sparse prefixes for the new exceptional-byte counts and a symbolic upper bound at level 32. This check trusts the compiler, standard library and execution environment.

## K2 · Bounds and examples

[finite.py](finite.py) · [expected output](finite.txt). Python integer and rational arithmetic checks the starting inequalities, induction estimates at 256, ratio for the second induction term, the exceptional probability at 256, and the two final mass bounds. The exponent of the first induction term is a decreasing quadratic on the range in question. The first line gives the new five-step lower estimate before the tail deduction and the two-block upper estimate. The earlier interval calculation remains as a regression test.

A second generator uses full residue tables at levels 1 through 6. It checks all distributivity equations, strict image drops, stabilization and threshold comparisons there. It enumerates every coloring for widths 2 through 4 with level times width at most 12, computes the longest zero-free paths by recursion, and checks the twist count and predicted retraction for every input. These examples provide the table in B §1. They do not test arbitrary levels or settle the Fibonacci-term question.

## K3 · Documents

The script runs pdfLaTeX three times per paper with shell escape disabled, checks the final logs, then requires byte equality with all five committed PDFs. The TeX suppresses volatile metadata. Font or distribution changes may affect the bytes. These tests cover integrity and reproducibility. The mathematical claims remain subject to review.

## K4 · Atoms, twins and the diagonal

The default command runs the [level-16 filter](transition_scan.py) for the thirteen candidates in F13. See [the derivation](DIAGONAL.md#a-smaller-test-for-the-transition-candidates) for the bound and the remaining product checks. It also runs [extra.py](extra.py) on small tables, including the translation bound and every column of the insertion formula of T §2 through level 10, and checks the union count from the three digit formulas. For the longer certificate replay, run `python3 laver-dynamics/verification/extra.py --long`. This runs the alternative product comparison, the separate twin and atom checks and the combined script with assertions enabled. It compares the final transcript byte for byte with the supplied [record](../research/fifteen/verification.txt). The scripts use the standard library and can take several minutes each. See the [audit](DIAGONAL.md) for what the computations assume.

## Separate Lean checks

The [Lean build instructions](../formal/README.md) give the three pinned Git inputs. After preparing the mathlib cache, run `bash laver-dynamics/formal/check.sh "$deps/hu" "$deps/blocks" "$deps/mathlib"` from the repository root. It audits 35 declarations for shelves, atoms, the conditional fourth drop and braids, 245 for insertion, finite counts, cubic repetition, the F16–19 inductions and G23, and 54 for the limiting law, support, moments, geometry and endomorphisms. Omitting mathlib skips the last group. The Python checker covers integrity of these files and runs K1–K4 (short checks). Run the Lean command separately to check proofs.

The level-20 Lean check regenerates its candidate data from [prefix_cert.py](../formal/prefix_cert.py) in the temporary build directory. The logical input consists of the rows checked by [TwentyCheck](../formal/TwentyCheck.lean). [Prefix](../formal/Prefix.lean) proves correctness for any candidate passing those checks. [LastByte](../formal/LastByte.lean) checks availability separately. The Python generator and the independent C++ checker carry no logical assumptions into the resulting theorem.

The level-257 proof regenerates its candidate with `python3 -B carry_cert.py` inside the build. [CarryRows](../formal/CarryRows.lean) verifies the sparse prefixes at level 16. [CarryCheck](../formal/CarryCheck.lean) checks the dependencies and coverage by kernel reduction. The build needs neither a stored table at level 257 nor the output of K4.
