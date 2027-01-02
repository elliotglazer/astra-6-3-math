# Research handoff · Peano punctures 0.1.0

This first snapshot covers the available December 2026 mathematical notes, the revision focused on planar punctures and the accompanying Lean proofs. The guiding question is whether one curve can have connected finite complements and thinly ℵ₁ different complement types at **every** positive finite size. “Thin” excludes a nonempty perfect antichain even when ℵ₁ equals the continuum.

Start with [Figure 1](manuscript/peano-punctures.pdf#page=4) for the geometry, then [Theorem 13](manuscript/peano-punctures.pdf#page=13) to see what the geometry and order action must provide. The [proof map](verification/PROOF-MAP.md) tracks the two routes separately. The manuscript and revision work are AI-generated. No independent referee has supplied a report.

## Available development record

| Item | Provenance | What changed |
| --- | --- | --- |
| D0 | [Reconstructed note, TeX](notes/peano-notes.tex) and [PDF](notes/peano-notes.pdf), retained from `43527609e4e98d7199fb000596700f6c024ac721` | The supplied 17-page PDF, *Punctures of Peano continua*, motivated the project. Its Theorem 2.4 is the starting point. The transcription reflows to 16 pages and retains the other questions for context. |
| D1 | [First focused draft](research/order-hypothesis.tex), exact TeX at `49bd63fdeb7d53f2a630ad809203cd3acac53a47` | States the geometric claim under an order hypothesis and separates the two endpoint relations. |
| D2 | [Simultaneous branch draft](research/simultaneous.tex), exact TeX at `1d97f6f42ea57fa6b9f233cf4a36ddb53d5c720b` | Adds the proposed derivation of the order lemma from the infinitary input and a figure. |
| D3 | [Before the separate transfer theorem](research/before-transfer.tex), exact TeX at `3e6cf97e24f3297f5649c4cebda204977bd09fab` | Incorporates the common terminal cut, empty tails, and the first Lean proof of the one-request extension under explicit inputs. The [earlier ledger](verification/HISTORY.md) traces the checks across drafts. |
| D4 | [Current paper](manuscript/peano-punctures.tex), `a1bde593f0e6e2da151b1f86ba799c66688ddc2d` | Separates the conditional transfer from the proposed realization, gives the category argument and expands the local chart proof. See [findings](verification/FINDINGS.md) F01–F03. |

The original PDF had SHA-256 `5830df271726eef1fd853c269df1c5f3e9db57a55c5afe1b15f316fec8cc2f68`. Its original TeX and the companion archive were unavailable. The original PDF is not redistributed here. D0 is a transcription from that PDF, with no claim to reproduce its exact typography or to recover the absent companion proof. D1–D3 are historical documents, including obsolete scope and verification statements. Their original path was `peano-punctures/manuscript/peano-punctures.tex`. The [manifest](SHA256SUMS) binds the included files. The earlier dates and names in the [history](verification/HISTORY.md) identify when the underlying checks were made.

## What the proof needs

**Punctures.** Compactifying a multiply punctured space by one point loses the individual punctures. Good neighborhoods let the cluster filter pick out each missing point. Only the chosen representatives need that property. Holding k−1 of them fixed avoids any assumption about an ordering of the deletion. This explains why apexes do not need to be good.

**Geometry.** A pair of gaps carries a binary color. A single family of identical decorations would not distinguish which two sides are horizontal. The codes include the direction and the comparison of the two indices. Equality then ties the two induced interval maps together. Long rectangles obstruct a naive null-family pasting argument. D1 and later drafts partition the long direction using crosscuts before matching the disks. [C04–C09](verification/CLAIMS.md) and [S2–S3](verification/SOURCES.md) record what still needs verification.

**Simultaneous branches.** A single-branch count does not bound the number of diagonal orbits of pairs. Matching the tails separately leaves a compatibility problem above the last split. At a sufficiently late common level, prescribe every terminal map first. Closure requires forward images only. One finite extension must now meet all demands on a shared ancestor, and the disjoint tails can be reattached. The [Lean theorem](formal/PeanoPunctures/Stabilized.lean#L155) proves this step from the specified data. Tracks that lose their forward images share a single dead class.

**Records.** Merely counting classes gives no thinness argument under CH. The category proof first restricts to Cantor parameters, then finds a perfect subfamily on which a coarse record has one class. Countability of the remaining fine classes suffices. Choices of representatives for the cardinal bound have no role in the Borel assertion. In the proposed application the two coordinates of every grid entry must be compared by one common order automorphism.

## Resume here

1. For the branch proof, use [S4–S5](verification/SOURCES.md) to instantiate finite closure, ranks, finite extension and ideal lifts. Construct the initial and inverse matches, then pass to the automorphism. Check the stopped-cut comparisons before the conversion to pair colors.
2. For the planar proof, check C05–C09 and C14 for one space. The most sensitive applications are the long-rectangle extension, the homeomorphism after protecting finite data and the recovery of both directions from the decorated space.
3. For a formal result beyond tuple codes, formalize the disjoint Vietoris charts of Proposition 3. The paper already supplies the compact Cantor subfamily argument.

Use the [reproduction instructions](verification/RELEASE.md) to recover the checked version. The [scope agreement](PROJECT.md) separates this work from the CAT(0) and obstruction arguments in D0.
