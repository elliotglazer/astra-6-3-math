# External sources and applications

Checked 24 December 2026. Entries S01–S04 identify the published mathematical inputs for the main text. S07–S10 cover the appendices. Page numbers refer to the printed works. The proof labels locate applications in the TeX manuscript. The lettered inventories give the individual hypotheses and subsequent dependencies.

## S01 · Forcing, intermediates and symmetry

Serge Grigorieff, [Intermediate submodels and generic extensions in set theory](https://doi.org/10.2307/1970935), *Annals of Mathematics* (2) **101** (1975), no. 3, 447–490. Checked the [journal scan](https://people.math.wisc.edu/~awmille1/old/m873-03/grigor.pdf), SHA-256 0ad98b0e500efe612e36ced89217f4e0f4aeddef09e7171ae32c79bbfd4bfcc9.

* **A:forcing and A:generated** use the class, generator and individual-parameter conventions of §§1.1–1.2, 1.6–1.10 and the forcing conventions of §§2.1–2.11, pp. 449–456. The manuscript gives the forcing, composition and bounded presentation arguments.
* **A:intermediate** uses Theorem B, p. 447, for set generation of a ZF intermediate exactly when the enclosing extension is generic over it. Theorem C(ii), p. 448, restated as §8.1 Theorem 3, p. 478, identifies symmetry in a fixed Boolean extension via hereditary definitions with individual parameters from a generated model. Substituting individual definitions gives the hypothesis of Theorem C(i) for set generation. Sections 2.6, 3.1, 7.2 and 8.1, pp. 455, 458, 474 and 478, support the conversion from forced equality to literal stabilizers by taking translates of positive pairs. A further common extension for a symmetric presentation is constructed in the manuscript. Uses include B:localize, C:enlarge, C:core, C:prep, E:ideal, E:recover, E:internal, F:forward, F:hod, F:base and F:inner.
* **Choice intermediates** use §2.14 Corollary 4, p. 458, for a complete subalgebra and §2.13 Theorem 1(ii)–(iv), p. 457, for the upper quotient. The lower and intermediate models both satisfy ZFC in E:recognize, E:install, E:recover, F:common, F:inner and J:recognize.

## S02 · Symmetric grounds

Toshimichi Usuba, [Geology of symmetric grounds](https://doi.org/10.1142/9789819815944_0005), in *Mathematical Logic, Computability, Complexity, and Randomness*, World Scientific, pp. 81–99. Checked the [paginated text of the published volume](https://www.scribd.com/document/963194250/9819815932), copyright 2026, institutional ISBN 978-981-98-1594-4. The [author's publication record](https://w-rdb.waseda.jp/html/100001396_en.html) dates the chapter November 2025. The references end on p. 99. The range through p. 100 in review reports RE and RF includes a blank page.

* **A:ground** uses the fixed-set surjections of Definition 3.5, p. 89, and the common-extension criterion for nested ZF models in Proposition and Definition 4.1, p. 91. The lower model is a class of the upper. Proposition 5.1, p. 94, gives a choice symmetric ground with a set generator from SVC, used in C:enlarge and E:external.
* **Corollary 5.2**, pp. 95–96, requires Choice in the upper universe. It makes a symmetric ground an ordinary ground containing a choice ground of that universe. This supplies the lower ground in F:forward and identifies the two intersections of grounds preceding E:secure.

## S03 · Definability and recovery of choice grounds

Gunter Fuchs, Joel David Hamkins and Jonas Reitz, [Set-theoretic geology](https://doi.org/10.1016/j.apal.2014.11.004), *Annals of Pure and Applied Logic* **166** (2015), no. 4, 464–501. Checked the indexed final journal text on [pp. 466–467](https://www.sciencedirect.com/science/article/pii/S0168007214001225/pdf#page=3) and [pp. 468–469](https://www.sciencedirect.com/science/article/pii/S0168007214001225/pdf#page=5).

* **G-ground** uses Theorem 5, p. 466, for a defining parameter from each ground, sufficient in C:enlarge, F:realize and F:parameter. Theorem 12(1)–(4), p. 468, supplies a total enumeration, uniform membership and the generic-extension test. Quantifying over those parameters gives the intersection used for E:secure and E:recognize, as in Corollary 13.
* **Theorem 6, Definition 7 and Lemma 8**, pp. 466–467, supply the parameter of short binary strings $({}^{<\Delta}2)^W$ in a ZFC ground $W$, using $\Delta$-approximation, $\Delta$-cover and agreement on $\Delta^+$. With a nontrivial atomless first forcing of infinite size $m$ in $W$, put $\Delta=(m^+)^W$. The tail in F:exact is closed through $\Delta$, hence strategically closed through $m$. The tail in J:recognize is trivial. The first forcing has the $\Delta$-chain condition and both factors preserve $\Delta$ and its successor. G-small also uses this bounded parameter. G-agree proves the comparison between the two grounds needed for descent directly. Lemma 9, p. 467, underlies the published proof of Theorem 6.

## S04 · Countable iteration trees

Donald A. Martin and John R. Steel, [Iteration trees](https://doi.org/10.1090/S0894-0347-1994-1224594-7), *Journal of the American Mathematical Society* **7** (1994), no. 1, 1–73. Checked the [paginated transcription of the published journal article](https://www.academia.edu/88536074/Iteration_trees). It contains OCR errors in symbols. The statement and the corresponding applications use the following conventions.

* **HMS** uses finite seeds, projection, normality, simultaneous countable assignment and strength on pp. 6–8, Definitions 1.1–1.4, 1.6 and 1.8 on pp. 8–10, branches on p. 11 and realizations commuting with the root map in Definitions 4.1–4.2 on p. 26.
* **Theorem 4.3(a)–(b)**, p. 27, applies to a countable plus-two tree on a countable premouse with an elementary root map into an actual rank with distinguished ordinal and no realizable maximal noncofinal branch. The limit clause supplies a realized cofinal branch. For an extender at $i$ applied to an earlier node $j<i$, the strict test is $\operatorname{crit}(E)+1<\rho^T(j,i)$, the minimum strength on $[j,i)$. Hstep and Hhistory verify this and the bound on the supremum of crossing critical points plus two. A competing maximal noncofinal realized branch would give a different response at its earlier supremum, using restriction to the carried ground for the copy in $K[g]$. Current-node steps use a direct assignment. The first uncountable stage is proved separately in Hlast.

## S05 · Problem statement and check scope

[Under large cardinals, $\mathrm{HOD}_{\mathrm{Ord}^\omega}$ is locally arbitrary](https://hexagonmath.org/pdf/2609.00114v6), Hexagon 2609.00114v6, 4 December 2026, supplies the questions and comparison statements referenced in the introduction. No theorem is imported from it. The module inventories record the elementary background and the arguments supplied in the manuscript, including the conditional class hypotheses where used.

Searches by publication title, author, theorem and correction terms identified no published correction affecting S01–S04. The access descriptions above distinguish a scanned issue, paginated reproductions and indexed journal pages. The theorem locators and application checks use those final texts.

## S06 · Background on the Chang model

William J. Mitchell, [The sharp for the Chang model is small](https://doi.org/10.1007/s00153-017-0547-6), *Archive for Mathematical Logic* **56** (2017), 935–982. I checked the [publisher metadata](https://link.springer.com/article/10.1007/s00153-017-0547-6). For the method I read the [author’s preprint, version 1](https://arxiv.org/pdf/1705.00208v1), SHA-256 6be3caa75a6add27922dd023e603939887a129ef9abb55ab169b9b824f81da2d, especially §1 on suitable sequences, §3 on terms and §4 on the forcing and comparison. I did not have the journal text for a theorem check.

The acknowledgement in §26 concerns the method. No theorem of this source is used as a premise. The hypotheses, extent of indiscernibility and tests consumed here are specified in ChStart:J, ChA:local and L:input. The iteration, forcing, term, comparison and extraction arguments are given in §§25–35. In particular no identification with a particular mouse or iteration strategy is required. See [ChS01–ChS09](../research/ChS-ledger.md) and AV32–AV44.

## S07 · Dodd–Jensen covering and the measure core

Thomas Jech, [Set Theory](https://doi.org/10.1007/3-540-44761-X), Third Millennium Edition, revised and expanded, Springer, 2003, corrected fourth printing 2006. Checked the indexed [printed Chapter 35, p. 663](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/35_inner_models_for_large_cardinals.pdf#page=5), Definitions 35.11–12 including the stated equivalence with the mouse presentation, and Theorem 35.14. ApT02–03 apply covering **in a choice extension** to an uncountable set after excluding a measurable inner model there. Pairing a cover with a large ordinal forces a high presentation. Agreement of the two club predicates on old subsets is proved in K.1. No correctness of the core's second uncountable cardinal is assumed.

For [pp. 664–665](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/35_inner_models_for_large_cardinals.pdf#page=6), Theorem 35.17(i),(v), see the [detailed application](../research/ApG-notes.md). In each choice model in H.1 the excluded order already entails a pair. The cardinal is singular strong limit there. Correctness concerns its successor there. Appendix L uses the measure core under the stronger absence of even a measurable limit, with the specific covering assertions isolated as LC.

## S08 · A countable set of indiscernibles

William J. Mitchell, [Definable singularity](https://doi.org/10.1090/S0002-9947-1991-1036006-0), Transactions of the AMS **327** (1991), 407–426. The [paginated journal transcription](https://www.academia.edu/95823091/Definable_Singularity) has imperfect optical recognition. The [application checks](../research/ApG-notes.md) identify the interval directions, assumptions on pp. 408–410 and 418, Definition 2.1, Lemma 2.5(1),(2),(4) and the proof passages on pp. 413–415. A countable set containing a true sequence meets all required clubs. There is only one possible assigned label, by coherence and $A_2$. The tail test identifies the actual trace, so equality of pure cores is enough. See [ApG01–07](../research/ApG-ledger.md). This does not establish CA.

## S09 · Conditional covering input for length ω₁

William J. Mitchell, [On the singular cardinal hypothesis](https://doi.org/10.1090/S0002-9947-1992-1073778-4), Transactions of the AMS **329** (1992), 507–530. Read the [author's text, v1](https://arxiv.org/pdf/math/9204202v1), pp. 2–10, especially Definitions 2.1 and 2.5 and Lemmas 2.2 and 2.6. Compared the author's [The covering lemma](https://people.clas.ufl.edu/wjm/files/covering.pdf), Handbook of Set Theory (Springer, 2010), §§4.1–4.2, Definition 4.15, Theorem 4.19 and Remark 4.21. The latter two give context for the hull closure. I could not compare the final 1992 printing. The author's text and the chapter are not a completed source check for the joint input. The three requirements of §L.4 constitute an explicit assumption. They concern weak supports with earlier address computations, the shape and hull membership of the rows, and both directions of the intrinsic test on the specified lists. L.1 is conditional on this input. The subsequent finite agreement, rank and decoding arguments are given in full.

## S10 · Provenance and terminology

* *Coding a rank into the Chang model*, 14 December 2026, 45 pages, SHA-256 f83ecb092178a013f7ef2814d00e072db879f81fe175cbc50fc8a49bf66472d5. Theorems A and B, §§2–9 and Corollary 8.5 motivate Appendices A–J. The arguments and precise hypotheses used here are in the released text. The two meanings of a sharp are specified separately. See [the terminology and source comparisons](../research/ApH-notes.md) for Friedman, Gitman and Müller, JSL **88** (2023), p. 892, and Väänänen and Welch, MLQ **69** (2023), p. 463. These references explain terminology only.
* *Countable ordinal codes and dependent choice of length ω₁*, research note of 17 December 2026, §§1–5. The column witness and countable coding calculation are included in Appendix L. The [development notes](../research/ApN-notes.md) give the additional finite-rank argument. The two unpublished sources are credited for the constructions. Neither is used as a theorem. Their original files are not distributed.
* Appendix K takes the structural question from Appendix D of S05. The witness and proof here only need S07 in addition to the forcing framework already recorded. The proof arithmetic is given in Appendix J.

A correction search for the cited Jech material and Mitchell papers on 24 December 2026 did not identify a published change affecting the cited applications. This does not close either CA or LC.
