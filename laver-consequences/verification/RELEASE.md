# Research snapshot 0.18.0 · 22 December 2026

**Protocol_A tracked author verification** for the conditional and independent results delimited in [PROJECT](../PROJECT.md). The AI author reviewed the assembled argument. Three AI subagents contributed Lean proofs in 0.3.0. There was no separate referee. The [cumulative research handoff](../RESEARCH.md), [claim inventory](CLAIMS.md), [findings](FINDINGS.md), [source record](SOURCES.md) and [manifest](../SHA256SUMS) travel with the manuscript. The [0.16.0 snapshot](https://github.com/cameronfreer/astra-6-3-math/blob/fd20f76cf5f0ec341e613fe38139fd05d7fbcc01/laver-consequences/manuscript/laver-consequences.tex) preserves the previous paper.

This revision imports the [ordinary sums and products theorem](../hindman/README.md) and proves [adaptive bounds for fixed and growing depths](../lean/Consequences/ColorRounds.lean). See [page 38](../manuscript/laver-consequences.pdf#page=38), [C91–C95](CLAIMS.md) and [I57–I61](FINDINGS.md). K5–K7 are unchanged from 0.17.0.

## Reproduction

Run from the repository root with Python 3.12.3, pdfTeX 1.40.25 (TeX Live 2023/Debian, including Latin Modern and microtype), and Lean 4.36.0 through Elan. K2 uses Std with no external Lake packages. K5–K7 share a separate toolchain and checkouts.

```sh
python3 laver-consequences/verification/check.py --rebuild --lean
```

Without flags this checks the manifest, local document links, proof map numbering and source lines for 1–22, TeX labels and citations, and K1. The author also checked the separate A–E entries against the rendered PDF and TeX. The extra flags use fresh temporary directories for K2 and K3. For manual inspection in the project directory run `sha256sum -c SHA256SUMS`. The manifest covers every project file except itself and Lake's local build cache. Use a clean checkout since extra build products affect this test.

**K1 · Finite arithmetic.** [low_rows.py](low_rows.py) constructs the 32 by 32 residue table by descending recursion. A separate verifier checks the range, all successor equations and all 32 cubed distributivity equations. Uniqueness in §1 identifies this table. Columns 1 through 4 of row 1 give 2, 12, 14, 16, so columns 1, 2, 4 have valuations 1, 2, 4. Setting the fourth entry to zero forces rejection by the distributivity check. [Expected output](low_rows.txt). This uses Python integer and list semantics. No experimental large threshold is used.

**K2 · Lean.** The script runs `lake build`, `lake env lean Consequences.lean` and `lake env lean Check.lean` in a clean copy of [lean](../lean/Consequences.lean). The [audit](axioms.txt) records the transitive axiom output for the 106 declarations. Only propext, Quot.sound and Classical.choice occur. No placeholders or external certificates are used. The Lean kernel and standard library are trusted for this supplement. See [C18–C32, C63–C72 and C93–C95](CLAIMS.md) for what the formal statements mean. The paper stands separately.

For an additional replay, add `--replay` to the command above. The package-wide invocation of `leanchecker Consequences` exited with signal 11 on this host. K2 uses the normal Lean build and axiom audit. The optional replay instead uses a fresh `lake env leanchecker Consequences.ModuleName` process for each proof module and checks every exit code. The root file only imports modules. This is a second pass by the same Lean kernel, with the imported environment trusted at each step.

**K3 · Documents.** [check.py](check.py) invokes pdflatex three times with shell escape disabled. The source suppresses timestamps, trailer identifiers and optional build metadata. A warning, missing glyph, overfull box or byte mismatch fails the rebuild. Different TeX distributions or fonts may change the bytes. A successful rebuild does not check the mathematics.

**K4 · Concrete tables, arithmetic and tableau.** The [separate check](../bridge/README.md) uses the same Lean kernel with a clean checkout at the revision specified there. From the project directory run `python3 bridge/build.py PATH_TO_LAVER_TABLE_RESULTS`. The [builder](../bridge/build.py) compiles the required source modules in dependency order and checks the axiom reports of the bridge files, including the upstream construction. [All 104 reports](bridge-axioms.txt) passed. These are additional to the 35 local modules replayed in K2. No upstream binary artifacts or external certificates enter K4.

**K5 · Theorem D.** The [separate checker](../theorem-d/README.md) uses Lean 4.33.0-rc1 and two clean, pinned source checkouts. The interface check covers the numerical comparison and both ranges with the exact reflection deduction as a theorem parameter. The [eight reports](../theorem-d/TheoremD/Audit.lean) use only propext, Classical.choice and Quot.sound. The full check passed after building Goucher’s project (3,855 Lake jobs). It supplies bounded_reflection and checks [three final statements](../theorem-d/Audit.lean). All three have only the same standard axioms. See the [eleven reports](theorem-d-axioms.txt). Goucher’s theorem is imported as a proof. No additional mathematical hypothesis beyond the period crossing enters the fixed charge result. K5 is separate from K2 and K4.

**K6 · Theorem E.** The same [full check](../theorem-d/README.md) builds the fifteen modules in TheoremE, the root file and [AuditE](../theorem-d/AuditE.lean). Its [fifteen reports](theorem-e-axioms.txt) passed with no axioms outside the set in K5. The checker compares them exactly. A separate leanchecker pass replayed the root and all fifteen proof modules with their imported environments trusted. Run `python3 check.py /path/to/q5_bounds --replay-e` from the theorem-d directory to reproduce this check using only Goucher’s checkout. The [verification boundary](../theorem-d/TheoremE.md) includes a primitive recursive catalogue and a charge hypothesis on the specified Hilbert derivation. A clean build does not establish that such a derivation fits.

**K7 · Theorem B.** The [full check](../theorem-d/README.md) includes [AuditB](../theorem-d/AuditB.lean). All [twenty-nine reports](theorem-b-axioms.txt) use at most the three standard axioms. The separate `--replay-b` mode checks the same reports and replays the fourteen modules in TheoremB and the root with imported environments trusted. The [proof guide](../theorem-d/TheoremB.md) describes the polynomial argument for part (1) and the independent comparison in part (2). The only assumption of [the final example](../theorem-d/TheoremB.lean#L79) beyond the coloring is that a period reaches 32.

**K8 · Infinite sums and products.** The [separate build](../hindman/README.md) uses Lean 4.34.1 and the same Laver source pin as K4. The [thirteen reports](hindman-axioms.txt) cover Xu’s theorem, the conversion to lists, the finite consequences, satisfaction and the growth applications. Only the three standard axioms occur. The dependencies of the imported proof include Mathlib. K8 does not certify a charge in the finite-order calculus.

| Artifact | SHA-256 |
| --- | --- |
| [TeX](../manuscript/laver-consequences.tex) | `17b34b17bb79b4f8c9a3f3eeab436ef6a0a35dfc940374bc90527868d8bde466` |
| [PDF](../manuscript/laver-consequences.pdf) | `9af37807b04227d2e02382f66d2008251aa789b4431fda8a27d6f79333c55e01` |
| [Lean import root](../lean/Consequences.lean) | `b9134ba07471cd2061a14fdeba7fdec48b20ff1e5d16393cd4314d956f17a58a` |
| [Table checker](low_rows.py) | `47d7dd089ce64ced66f25e78b91acbdc01ed6aa1384afa507b1651d9ea822ee1` |

Large finite procedures in the paper are specified by generators and termination arguments. The executable tests include TREE at zero, one and two, and small coloring cases. No large instance of the game, Hu trial search, Ramsey thresholds, tower floors or graph extrema was evaluated. The §5.3 recursion is specified symbolically. Lean bounds it directly. The tableau for adding histories is machine-checked. No charge has been established for proving the general coloring theorem itself.
