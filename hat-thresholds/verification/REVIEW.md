# Assembled proof and review scope

[Release](RELEASE.md) · [Findings](FINDINGS.md) · [Inventory](CLAIMS.md) · [Historical files](../research/CATALOGUE.md)

## Version history

The files called v0, v1 and v2 are prepublication states of the first edition. Several carry the same title date and planned version. Use the source digests and the original reviews to identify the arguments reviewed.

| Source | SHA-256 |
|---|---|
| [K08](../research/work/run_coding_K2.tex) | `644e6132c030aabc6a2b209ced9b10cf7d7b3cc888328106aa0c29a9f05ab609` |
| [K09](../research/outputs/Consecutive-two-guess-thresholds.tex) | `066f9276231410be380d9791723feed403c424a4d931dc048df589647a10dc25` |
| [v0](../research/work/paper26/v0/hat-thresholds.tex) | `f7701e9c76ae8d0bd2698001069d71cd95239d5bc8940a6ddbaa9b61bd220022` |
| [v1](../research/work/paper26/v1/hat-thresholds.tex) | `1351183b06baab75aca757c73ddeafd886d6623898b02d1904a3b272b54b0ad5` |
| [v2](../research/work/paper26/v2/hat-thresholds.tex) | `e693992d416a433160a022fba1e0b8c4ee96bdca2895742f7785408965367f6b` |

The [review files](../research/CATALOGUE.md) themselves are bound by the [origins table](../research/ORIGINS.tsv) and the [release manifest](../SHA256SUMS).

* F01 reviewed the earlier [lifting component](../research/work/K2-lifting.tex). F02–F07 cover the K08 construction in parts. Some reports identify the source by line ranges or size alone. In particular the zero-private report describes 8,154 lines and K08 has 8,152. The cited boundary passage is identifiable. There is no separate authenticated 8,154-line copy. Preserve the report as evidence of the objection. Its verdict cannot be attributed to the later revisions.
* K09 changed the endpoint, erasure, information and diagram arguments. The assembled v0 included the independent arguments for the first theorem and the internal bound. The eight P06–P13 reviews refer to v0. Their scope is recorded below. The reference in the spectrum review to an Appendix D refers to the forcing background, which is Appendix C in the released version.
* Revisions through v1 and v2 addressed the [findings](FINDINGS.md). The full text at v2 was then checked in the 154 application records. The only subsequent manuscript change was explicit credit to E. Glazer at the start of §2. That paragraph, its context, the cross-references, the regenerated inventory and the PDF were checked again.

| v0 reading | Scope |
|---|---|
| [P06](../research/work/paper26/round2-bounded.md) | §3, including activation, payments and the uniform error bound |
| [P07](../research/work/paper26/round2-endpoint.md) | §33 and the visibility, quota and flag interfaces in §§5, 11–15, 21–22, 27 |
| [P08](../research/work/paper26/round2-foundations.md) | Boolean forcing foundations, ccc, names and restrictions |
| [P09](../research/work/paper26/round2-information.md) | §§16–22 and application to the ideal score |
| [P10](../research/work/paper26/round2-inputs.md) | Appendices A–B, limits and use in §§23–25 and 29 |
| [P11](../research/work/paper26/round2-lift.md) | §§23–27, 31–32, signed copies, masks and lifting |
| [P12](../research/work/paper26/round2-matching.md) | §§6–15 on selections, grants and changes of rule |
| [P13](../research/work/paper26/round2-spectrum.md) | §§1–2, consistency quantifiers and the indexing of the run |

These are targeted mathematical reviews by other instances of the same model family. Each review took some inputs as given and several reported gaps. Their line numbers refer to their own sources. The final assembled argument and its later corollaries received author review. No independent human review or formalization is claimed.

## Author checks of the assembled argument

**Theorem 1.1.** The fair bounds use whole-stack involutions and disjoint parity teams, including $h=1$. Section 2 gives the sharper obstruction with two guesses, which survives truncation from any $h\ge2$. The CH construction works with repeated stacks. For the upper endpoint in the spectrum a finite assignment of fresh bits defeats the proposed smaller strategy. At successive Cohen sizes reflecting a strategy and discarding the greatest player give the two inequalities in the right directions. The projection is to the subextension's own stacks. Appendix C gives the relative consistency argument. See [I01–I10](CLAIMS.md#i01).

**Theorem 1.2.** The two endpoints must hold in the same extension. The finite construction separates pointwise scores from tests by the smaller team. [F01–F52](CLAIMS.md#f01) check the actual views after removing a player, packet and selector counts, simultaneous roundings, transitions and constants. [W01–W24](CLAIMS.md#w01) check product laws, projection estimates and the treatment of heavy resources. [M01–M25](CLAIMS.md#m01) check the signed couplings, common masks, exceptional coordinates and implementation of the candidate rules. The finite proof permits arbitrary finite tests of the specified form. Its error bounds are independent of the eventual number of queried positions.

[G01–G13](CLAIMS.md#g01) check that the legal records yield the upper strategy on all tuples, and that one smaller strategy can be tested on a finite configuration using consistent readings. In particular the centers are completed before returning to the diagram, trial decisions remain on extensions, and the required old marginals survive matching. A strict expectation bound contradicts a guarantee of the next integer. The weaker endpoint through §32 already proves the theorem.

**Theorem 1.3.** Theorem 3.1 uses one finite improvement at any guess length. The pair construction and the integer allocation give deterministic guarantees for every fixed target length with a constant depending on the witness and that length. Padding by unused seats handles incomplete groups, and increasing the constant takes care of the finite initial range. The excess of the least team size over twice the target is bounded in this alternative. The other alternative has no unit steps. The bound is internal, and the consistency statement for all standard numerals follows from finite proofs. See [I11–I17](CLAIMS.md#i11), [G13](CLAIMS.md#g13).

**Sharper conclusions in §33.** Three witnesses leave the required reduced dimensions. With the modified quotas, an ideal error at most $1/8$ and transfer error strictly less than $1/8$ keep the smaller expected score below $q+1$. On the larger team the target uses the additional stage-selection player. At most one increment can be flat. Counting from $4q+3$ and appending four-player teams rule out earlier savings. Taking $m=2$ fixes the first score with a saving, and $m=2R+1$ locates the two possible strings. For the common continuum the regular bound is fixed before the construction. A sufficiently long initial block supplies the finite homogeneity and the whole iteration supplies the fresh reals. See [G14–G23](CLAIMS.md#g14). The title, abstract and all the announced results have the indicated proofs.

[Appendices A–C](CLAIMS.md#a01) supply the preparatory arguments. The [only essential finite enumeration](COMPUTATIONS.md) was reproduced from the printed data and challenged with a wrong digit. No unresolved premise of the current theorems is known to the author. The checks are fallible, particularly the finite visibility and diagram arguments, whose assumptions and passages of use are identified in the inventory.
