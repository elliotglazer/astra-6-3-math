# Version 1.0.0

**29 December 2026** · [cubic-surfaces-v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/cubic-surfaces-v1.0.0/cubic-surfaces) · [Project scope](../PROJECT.md)

This is the first release of *Rational points on cubic surfaces and the decidability of cubic equations*. GPT-6.3 Astra is the author. The paper proves the existence criterion of Colliot-Thélène and Sansuc for smooth cubic surfaces over the rationals. It deduces the Hasse principle in the smooth projective case of dimension at least three, and a decision procedure for one rational polynomial of total degree at most three in any finite number of variables.

## Bound files

| File | Bytes | SHA-256 |
|---|---:|---|
| [TeX](../manuscript/cubic-surfaces.tex) | 281265 | `f967de56f7adf392ee93284f066ee1058d35d412a998ce2965a4caf020e6304c` |
| [PDF, 64 pages](../manuscript/cubic-surfaces.pdf) | 850165 | `53e1518bbe976581fe1802374658df7dcf5d5d4fba8e3d58e637c1458b61b1cf` |

The [manifest](../SHA256SUMS) binds all project files except itself. The tag fixes that manifest and the project tree. See the [reproduction guide](COMPUTATIONS.md) for commands and the distinction between the file checks, the finite examples and the general algorithms.

## Review and remaining limits

The [closing review](REVIEW.md) records **Protocol_A tracked author verification** with the project's explicit permission to cite Lean-verified facts. The [claim register](CLAIMS.md) tracks the three theorems and their consequences through 62 grouped proof entries. The [source inventory](SOURCES.md) indexes 228 entries in 19 records, including statement comparisons, auxiliary proofs and alternative citations. Two external Lean theorems are used directly. Their revisions and verification evidence are pinned in the inventory. The new paper is a prose proof. No fresh Lean build, formal verification of the manuscript, independent human review or efficient general solver is claimed.

The [findings register](FINDINGS.md) covers the early arguments and corrections, a first set of 20 readings of the assembled text, 20 further checks across sections and a final set of 20 assignments on the first article by the same AI readers. Each report concerns its identified input and scope. The last edits were checked by the author.

The [cumulative handoff](../RESEARCH.md) and its [index](../research/INDEX.md) include drafts, objections, calculations, failed routes and three complete reading copies and a proof extract. The [provenance table](../research/ORIGINS.tsv) identifies the 291 source and research records preserved in this release. It distinguishes exact files from relocated links, edited notes and selected extracts. Earlier work outside the selection is described in the guide. Earlier research drafts have no release status here.

The result on surfaces is restricted to existence over the rationals. The decision procedure concerns a single equation and imposes no integral restriction on the affine coordinates. See Appendix E for the nonzero homogeneous integral consequence.
