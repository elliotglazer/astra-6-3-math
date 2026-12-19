# Project scope

Version 0.1.0 · 19 December 2026. The project lives in `peano-punctures/` on the contributor fork of `elliotglazer/astra-6-3-math`. It follows [Protocol_A, edition 2 with the 16 December research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). The [paper](manuscript/peano-punctures.pdf), [source](manuscript/peano-punctures.tex), [formal supplement](formal/README.md) and [research record](RESEARCH.md) form a single project. No authorship by the repository maintainers, priority, upstream approval or independent review is implied.

## PP1 · Proposed realization

In ZFC construct **one** compact, connected, locally connected metric subspace X of the plane of covering dimension one, with no arc whose interior relative to the arc is open in X. Require X minus F to be connected for every finite F, including the empty set. For every integer k ≥ 1 require both counts and both thinness conclusions of PP2. The same X must work for all k, including under CH.

The paper develops the proposed proof of [Theorem 1](manuscript/peano-punctures.pdf#page=1). PP1 remains outside the completion claim. In particular it needs the order lemma and a simultaneous realization of the recognition, orbit-count and topological hypotheses. The construction uses the infinitary input described in [S4](verification/SOURCES.md). The other five research projects, CAT(0) example and obstruction results in the original notes are outside this scope.

## PP2 · Conditional result under author verification

Fix a compact metric X and a positive integer k. Put D = [0,1] and S = ℚ ∩ (0,1). Split every member of S into two endpoints, with projection q as in §2. For a coloring of ordered pairs in S by natural numbers, let A be the color-preserving increasing permutations of S acting on D by completion. [Theorem 13](manuscript/peano-punctures.tex#L996) has three premises.

1. The square of the split space injects into X with good singleton images. Each self-homeomorphism of X acts there by a homeomorphism preserving and reflecting the two endpoint relations separately and preserving comparison and color at marked pairs. Goodness means arbitrarily small neighborhoods with connected nonempty punctured remainder.
2. Some ℵ₁ members of D belong to distinct A-orbits.
3. For a Polish Y and a thin analytic equivalence E on Y with at most ℵ₁ classes, there is a finite list of Borel maps from Xᵏ to Y. Each joint inverse image of a list of E-classes meets at most countably many diagonal orbits. The list can depend on k. A record need not be constant on an orbit.

Then each of the following relations has exactly ℵ₁ classes and no nonempty perfect antichain.

* On Xᵏ take the diagonal action of all self-homeomorphisms, allowing repeated entries.
* On the Vietoris space of unordered k-element subsets identify sets if their complements are homeomorphic by any homeomorphism. No extension or ordering of the punctures is part of this definition.

The [Lean result](formal/PeanoPunctures/Assembly.lean#L19) uses arity k+1 with the Lean variable starting at zero. It counts unordered sets directly. It tests complement thinness on tuple codes, with the passage to the Vietoris topology proved in Proposition 3. No choice of orbit representatives is asserted Borel.

## Boundary of the record

The [inventory](verification/CLAIMS.md) records the assembled author check of PP2 and its dependencies. It also maps the route to PP1, including unverified applications and [open findings](verification/FINDINGS.md). The independent mathematical argument for PP2 uses no unproved premise from the ancillary constructions beyond its three displayed hypotheses. Its formal proof uses the standard Lean foundations listed in the [audit](verification/axioms.txt). There is no assertion of a mechanized translation from Lean to ZFC.

The intended destination is a versioned research snapshot on `cameronfreer/astra-6-3-math`. Publication of a tag or submission upstream is separate. [Reproduction](verification/RELEASE.md) describes the checks and their limits. The [prior ledger](verification/HISTORY.md) retains the earlier scopes and verdicts.
