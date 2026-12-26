# Sources and proof inputs

[Scope](../PROJECT.md) · [Applications](CLAIMS.md) · [Paper](../manuscript/hat-thresholds.pdf)

The bibliography documents the problem and two related games. None supplies a theorem used without proof. In particular the Cohen interpolation and the forcing for long runs have different proofs within this release. The preparatory results used by each are in Appendices A–C.

## S01 · Four through eight

Elliot Glazer's [comment on r/math](https://www.reddit.com/r/math/comments/1kf2r29/comment/mqns31o/), May 2025, item 3, gives the countable-stack problem with three predictions and one required success. It announces the possible least team sizes as four through eight. Section 1 credits that announcement. The specialization $h=3,w=1$ of Theorem 1.1 is proved in [I01–I10](CLAIMS.md#i01).

Glazer's unpublished notes supplied the original averaging argument for four players and the CH construction with two successive maxima. Section 2 gives complete proofs in the form needed, including the rigidity at equality, ties and the inclusion of the greatest stack itself among the candidates. See [I02–I05](CLAIMS.md#i02). The source notes are confidential. The [opening extract](../research/work/manuscript/00-introduction.tex) and [development of the obstruction](../research/work/rigidity.md) record the mathematical work used.

## S02 · Visibility

J. Buhler and coauthors, [*On Levine's notorious hat puzzle*](https://math.colgate.edu/~integers/graham8/graham8.pdf), *Integers* 21A (2021), A8, publisher's PDF, p. 1 abstract and p. 2 §1. Players see the other stacks and seek a black hat. Joint success for random stacks is the objective there. The comparison in §1 concerns the information available at a move. No probability estimate from this game is transferred.

## S03 · Free sets

A. Lietz and J. Winkel, [*Infinite hat problems and large cardinals*](https://arxiv.org/pdf/2411.06002v1), preprint v1 of 8 November 2024, abstract and §1. The comparison concerns alternative guesses for a single hat and the role of free sets. Our success test is a conjunction on distinct bits. This citation concerns the preprint as read. It does not qualify any result as a published input. The free labels needed for the countable-stack arguments are obtained directly in [I06–I07](CLAIMS.md#i06) and [A08–A09](CLAIMS.md#a08).

## S04 · Conventions and repeated elementary inputs

The premises are ZFC and ordinary first-order inference. Relative consistency has the syntactic meaning in §1 and Appendix C. Each finite derivation of a contradiction would use only finitely many premises. The arguments need neither a correctness hypothesis on a countable transitive model nor a consistency assumption stronger than the one in the theorem.

* For set recursion, two partial solutions agree by taking a least disagreement. Replacement and union on predecessor closures give each next value. In particular this applies to names, closure functions and ranked rules. Cardinal arithmetic and the elementary hulls in the selection argument are treated in [A08–A09](CLAIMS.md#a08). A successor cardinal is regular here since a cofinal union of at most the predecessor many sets of size at most that predecessor still has at most that size.
* Appendix C gives the Boolean interpretation, preservation, factoring, names, the ccc iteration and the preparation of CH. See [A10–A13](CLAIMS.md#a10), [I06–I10](CLAIMS.md#i06) and [G01 onward](CLAIMS.md#g01). The cardinality bound on the continuum in [G22](CLAIMS.md#g22) uses countable antichains and a fresh bit at each stage. This needs no general continuum function theorem.
* In §2, finite-coordinate means use nothing beyond weighted sums and elementary compactness of the binary tree as proved there. For convergent series of uniformly bounded functions with summable weights the uniform error is at most the common bound times the tail weight. The continuity and clopen gap arguments are in [I02–I04](CLAIMS.md#i02). No Fubini statement for arbitrary strategy functions is invoked.
* In §3 and Parts I–IV, condition on positive atoms and sum finite weights. In a product, functions of disjoint coordinates are independent by factoring the sum on rectangles. A finite union costs at most the sum of its probabilities. A variable of mean at most $b$ on a finite space has a realization of value at most $b$. These facts also apply to finite histories whose labels are drawn by a rule depending on earlier outcomes. Independence after restricting the history is checked where used. In particular, conditioning on a successful trial need not preserve the law of a prescribed slot.
* For the remaining estimates, [A01–A07](CLAIMS.md#a01) give the proofs and consumer links. They include concentration, the local lemma, the matching deficiency, finite convex separation, entropy, Walsh expansion and limits of finite histories. Elementary real arithmetic, completeness and single-variable calculus have their usual meanings. For instance a continuous function on a closed bounded box attains its extreme values by successive bisection, and adjoining closed linear constraints retains compactness. Asymptotic estimates use fixed positive powers dominating powers of logarithms, by the exponential series after taking logarithms. All ultimate choices are for the previously fixed finite parameters.

The [research archive](../RESEARCH.md) retains references and conjectures on other routes. No reliance on their publication status, source links or computations is needed for the assembled proof.
