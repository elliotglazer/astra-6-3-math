# Research handoff through compact-hats-v1.1.0

This guide covers the [first release](https://github.com/elliotglazer/astra-6-3-math/blob/compact-hats-v1.0.0/compact-hats/RESEARCH.md) and version 1.1.0 of [Hat guessing, strong compactness and the axiom of choice](manuscript/compact-hats.pdf). It preserves the mathematical development from the four-player problem through the simultaneous model, including intermediate attempts, alternatives and corrections. Use [the statement of scope](PROJECT.md) and [the tagged TeX](manuscript/compact-hats.tex) to determine what is claimed. Every earlier argument below is working material, even if it is typeset as a theorem or bears a favorable preliminary verdict.

## How to read the archive

These are mathematical files produced in the research and drafting sessions by the author and contributing instances of the model. The [provenance table](research/ORIGINS.tsv) has 103 rows. Each path names both the original relative location and its copy relative to `research/`. The two digests identify the original and included bytes in that order. In 21 edited copies private source links were removed or related references redirected to the files available here. The mathematical text has been retained. Use the original digest when identifying which version an earlier review addresses. The [project manifest](SHA256SUMS) binds the included copies. Every file in the table is linked below.

Glazer supplied the underlying problem and the original two-maxima and local averaging ideas. His unpublished input is excluded. The mathematical arguments used from that starting point are presented in the paper and in the developed drafts. There are no conversation transcripts, external source PDFs, or claims that all transient stages of discovery were saved. Where an older rendering had a private source link, the TeX is the durable record. Research fragments can require the macros of the corresponding larger draft.

## 1. The game and its first obstructions

[direct.md](research/work/direct.md) · [filters.md](research/work/filters.md) · [obstruction.md](research/work/obstruction.md) · [pcf.md](research/work/pcf.md) · [odd-upper.md](research/work/odd-upper.md) · [fair-law.md](research/work/fair-law.md) · [Fair-hat-scores.tex](research/outputs/Fair-hat-scores.tex) (edited)

A point requires every prediction at a seat to be right. A finite fair average controls all finite boards, while an arbitrary strategy on infinite stacks need not be measurable. This is why the negative work tests finite lists of requests simultaneously. The first game-specific obstructions did not give the desired all-cardinal upper bound. See [P01](verification/CLAIMS.md#p01), [Z01](verification/CLAIMS.md#z01) and [T01](verification/CLAIMS.md#t01).

## 2. The positive direction

[Compact-hats.tex](research/outputs/Compact-hats.tex) (edited) · [strong_cover.md](research/work/strong_cover.md) · [strong_dichotomy.md](research/work/strong_dichotomy.md) · [strong_filter.md](research/work/strong_filter.md) · [strong_prikry.md](research/work/strong_prikry.md) · [strong_sch.md](research/work/strong_sch.md) · [strong_weak.md](research/work/strong_weak.md) · [weak_hats.md](research/work/portfolio/weak_hats.md)

The first approaches tried to find a suitable subcube from covers, scales or a favorable arithmetic interval. A small cover need not be an internal enumeration of the needed length. Bare weak compactness is a separate problem. The historical notes in this paragraph include proposed variants beyond this release.

[strong_pcf.tex](research/work/strong_pcf.tex) (edited) · [strong_almost.tex](research/work/strong_almost.tex) · [Strong-compactness-and-hats.tex](research/outputs/Strong-compactness-and-hats.tex) (edited) · [compact-review.md](research/work/compact26/compact-review.md) · [pcf-alternative.md](research/work/compact26/pcf-alternative.md) · [pcf-review.md](research/work/compact26/pcf-review.md) · [integrated-positive.md](research/work/compact26/integrated-positive.md)

The useful move was to work at a singular strong limit above the compact cardinal. First rule out an excessively large internal power using a family of small sets with local transversals. Then build individual rows outside the target and bring them inside by closure. Reflection gives the smaller boards, and ignoring positions gives the original board. The reference problem at the inclusive endpoint prompted the elementary product and thinning proofs. See [C01–C02](verification/FINDINGS.md), the [source register](verification/SOURCES.md) and [P04–P12](verification/CLAIMS.md#p04).

## 3. The maximal score and choice

[rigidity.md](research/work/rigidity.md) · [cardinal-descent.md](research/work/cardinal-descent.md) · [rank-proof.md](research/work/rank-proof.md) · [short-proof.md](research/work/short-proof.md) · [descent-body.tex](research/work/descent-body.tex) · [descent-end.tex](research/work/descent-end.tex) · [descent-front.tex](research/work/descent-front.tex) (edited) · [descent-regular.tex](research/work/descent-regular.tex) · [rigidity-test.tex](research/work/rigidity-test.tex) (edited) · [Hat-bound.tex](research/outputs/Hat-bound.tex) (edited) · [Hat-bound-all-cardinals.tex](research/work/Hat-bound-all-cardinals.tex) (edited) · [Hat-games-on-arbitrary-stacks.tex](research/outputs/Hat-games-on-arbitrary-stacks.tex) (edited)

Complementing each stack bounds the expectation. Odd teams require equality for two families of centered functions on binary cubes. A finite-pattern argument descends through cardinalities. The singular step requires common bounds for the simultaneous substitutions. Broadening the range or the support hypotheses further is a different question. For the argument used here start at [Z02](verification/CLAIMS.md#z02).

[Hat-games-ZF.tex](research/outputs/Hat-games-ZF.tex) (edited) · [Unordered-hats-ZF.tex](research/outputs/Unordered-hats-ZF.tex) · [zf_hats_socks.tex](research/work/zf_hats_socks.tex) · [zf_hats_cohen_check.tex](research/work/zf_hats_cohen_check.tex) · [zf_hats_cohen.tex](research/work/zf_hats_cohen.tex) · [zf-order.md](research/work/compact26/zf-order.md) · [zf-rigidity.md](research/work/compact26/zf-rigidity.md) · [integrated-rigidity.md](research/work/compact26/integrated-rigidity.md) · [integrated-unordered.md](research/work/compact26/integrated-unordered.md)

Order matters in the reduction to a choice model because one needs each output position individually. A block can be chosen as a set even when none of its members can be distinguished. The final block example uses row permutations in a single countable forcing, allowing independent finite probability calculations without a measurability premise. The last review explains why boards missing intermediate block sizes can give different answers. See [C03–C06](verification/FINDINGS.md) and [Z09–Z14](verification/CLAIMS.md#z09).

## 4. The earlier simultaneous strategy obstruction

[singular.md](research/work/singular.md) · [singular-core.md](research/work/singular-core.md) · [limit.md](research/work/limit.md) (edited) · [direct-limit.md](research/work/direct-limit.md) · [global-transfer.md](research/work/global-transfer.md) · [ms.md](research/work/ms.md) · [successor.md](research/work/successor.md) · [countable-guides.md](research/work/countable-guides.md) · [countable.md](research/work/countable.md) · [passage.md](research/work/passage.md)

The singular step began as a first-limit argument. Simple composition of injections would require simultaneous choices on too many arguments. Packing the outputs of finite plans allows different plans to separate different pairs. Short ladders and a common tail cutoff permit changing the label at one node without losing previously frozen decisions. A later revision needs only the direct successor maps. See [T03–T09](verification/CLAIMS.md#t03).

[direct-ground.md](research/work/direct-ground.md) · [forcing.md](research/work/forcing.md) · [ground-check.tex](research/work/ground-check.tex) (edited) · [quotient-test.tex](research/work/quotient-test.tex) (edited) · [quotient.md](research/work/quotient.md) · [scale.md](research/work/scale.md) · [squish-audit.md](research/work/squish-audit.md) · [test-fair.tex](research/work/test-fair.tex) (edited) · [Finite-hat-games.tex](research/outputs/Finite-hat-games.tex) (edited)

The earlier interleaved forcing and its checks explain the role of the address functions, permanent guides and projected quotients. The previous combined paper appears above. The following are its working sections, including alternative approaches to its upper bound. They preserve the context of earlier line references. They are superseded as a proof route in this release.

[00-introduction.tex](research/work/manuscript/00-introduction.tex) (edited) · [01-masks.tex](research/work/manuscript/01-masks.tex) · [02-limit.tex](research/work/manuscript/02-limit.tex) · [03-ground.tex](research/work/manuscript/03-ground.tex) · [04a-forcing.tex](research/work/manuscript/04a-forcing.tex) · [04b-order.tex](research/work/manuscript/04b-order.tex) · [05-prikry.tex](research/work/manuscript/05-prikry.tex) · [06-quotient.tex](research/work/manuscript/06-quotient.tex) · [07-scales.tex](research/work/manuscript/07-scales.tex)

[08-finish.tex](research/work/manuscript/08-finish.tex) · [09-appendix.tex](research/work/manuscript/09-appendix.tex) · [10-rigidity.tex](research/work/manuscript/10-rigidity.tex) · [10-three.tex](research/work/manuscript/10-three.tex) · [10-upper.tex](research/work/manuscript/10-upper.tex) · [11-fair.tex](research/work/manuscript/11-fair.tex) · [12-arithmetic.tex](research/work/manuscript/12-arithmetic.tex) · [99-end.tex](research/work/manuscript/99-end.tex) (edited)

## 5. Reducing the large cardinal input

[fair_models.md](research/work/fair_models.md) · [fair_models_successor.md](research/work/fair_models_successor.md) · [Fairness-across-cardinals.tex](research/outputs/Fairness-across-cardinals.tex) (edited) · [fair_improve.md](research/work/portfolio/fair_improve.md) (edited) · [fair_improve.tex](research/work/portfolio/fair_improve.tex) (edited) · [fair_review.md](research/work/portfolio/fair_review.md) (edited)

Changing the last fair team size suggested more economical hypotheses. The preliminary Radin manuscript supplies the route developed here, with one partially strong cardinal under GCH. Its later alternative reductions are research proposals. The current paper does not adopt them. The earlier positive results in the working notes can concern a different number of correct guesses or a different class of extensions.

[radin-game.md](research/work/compact26/radin-game.md) · [radin-system.md](research/work/compact26/radin-system.md) · [radin-order.md](research/work/compact26/radin-order.md) · [radin-prikry.md](research/work/compact26/radin-prikry.md) · [radin-scales.md](research/work/compact26/radin-scales.md) · [radin-top.md](research/work/compact26/radin-top.md)

Read the six component checks in the order shown. The first isolates the game transfer. The others test the supply of measures, exact restrictions, finite trees, decisions, scale calculation and final cut. See [C07–C17](verification/FINDINGS.md) for how the manuscript addresses them and [R01–R25](verification/CLAIMS.md#r01) for the release applications.

## 6. Assembly and next questions

[compactness.tex](research/work/compact26/v0/compactness.tex) · [integrated-transfer.md](research/work/compact26/integrated-transfer.md) · [integrated-system.md](research/work/compact26/integrated-system.md) · [integrated-trees.md](research/work/compact26/integrated-trees.md) · [integrated-scales.md](research/work/compact26/integrated-scales.md) · [integrated-top.md](research/work/compact26/integrated-top.md)

The first file is the combined draft read by the eight additional checks. The other three checks are linked in §§2–3 of this guide. The [findings](verification/FINDINGS.md) preserve which version each reading addresses. The [first published proof](research/work/compact26/v1/compactness.tex) adds two-stage projection for table lookups, clarifies the meaning of a legal history, explicitly identifies the ground indices in the seed calculation, expands the quotient proof and gives the mixed-palette list calculation, among other changes.

A further reduction in strength needs a replacement for the rank codes or a new way to obtain the maps and scales of Theorem 12.3. For weak compactness, the fine measure proof uses internal covering and an enumeration that a one-cardinal tree property does not directly provide. For the unordered game a further direction is to classify the scores for restricted collections of allowed block sizes. For rigidity one should test the infinite range case separately from variable widths. The [release record](verification/RELEASE.md) gives the reproduction instructions and the scope of verification.


## 7. Removing the arithmetic from the upper bound

The [first release](research/work/compact26/v1/compactness.tex) included the generalized continuum hypothesis in its sufficient premise. The issue is whether the degree of strength in its theorem suffices by itself. For this purpose it is essential to keep the ordinal parameter $\kappa+\omega+3$ fixed. In version 1.1.0 Theorem 1.2 assumes consistency of this partial strength alone.

One approach changed the spacing of the scales to successors of beth numbers. The [six working sections](research/work/compact26/direct-beth.tex) preserve this unassembled revision. The proposed coding set admits large ordinals as labels and bounds the nonordinal nodes separately. The [earlier proposals](research/work/portfolio/fair_improve.tex) explain the motivation for that coding. This direction would change the chain conditions in the later tables and require a fresh check of every seed comparison. The released proof instead keeps the original scales.

An [alternative preparation](research/work/compact26/force-strength.md) considers forcing the entire generalized continuum hypothesis, including a class tail. The paper needs only the intervals at the inaccessible ceilings. The [first draft of the local preparation](research/work/compact26/v1/prep.tex) uses a product at these ceilings. At their countable limits, count subsets by sequences of bounded pieces before computing the new successor. Separating the intervals makes the image tail start above the set of all parameters. This permits a simultaneous intersection inside the target for each ground function. The [reading of this draft](research/work/compact26/prep-check.md) checks both embeddings. Appendix B makes the decoding and supports explicit. The copy of the draft was restored from the final text by reversing the last wording edits and verified byte for byte against the SHA-256 recorded for that version.

A [separate core model argument](research/work/compact26/core-strength.md) addresses the same premise with an alternative transfer of partial strength. Both the core model argument and the global preparation are working notes. The verified theorem uses only the local forcing in [Lemma B.1](manuscript/compact-hats.tex#L4585). See [C18–C20](verification/FINDINGS.md), [B06–B09](verification/CLAIMS.md#b06) and the [revised verification](verification/REVIEW.md). Lowering the ordinal parameter remains a separate question.
