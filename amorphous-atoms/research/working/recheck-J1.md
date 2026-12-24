# Mathematical recheck of J1

**Manuscript.** *Amorphous atoms, HOD and weak Löwenheim–Skolem cardinals*.

| Checked object | SHA-256 |
| --- | --- |
| J0 | 8b2b6f4686c08043e2d52ddba4c701674bb420a3b71ff8d22c05973dab59d8f4 |
| J1 | db2a502d06d574d30192b50aa3974b81bce9d5307d9ddddcad011256e628c6c2 |
| J0 mathematical audit | 23f65894dbba96b733ddeb90b44bf8866226949d8759b6bfc36ffd3a002cb3ae |

**Scope.** I compared the full TeX source diff and checked the changed arguments and their dependencies. I contributed to the original construction and the strict-amorphousness arguments and wrote the J0 audit. This is a contributor recheck, relying on that audit for the unchanged proofs. Line numbers refer to J1.

**Disposition.** J0-1 through J0-4 are resolved. I found no remaining mathematical issue in the reviewed statements or arguments.

## Corrections

* **J0-1.** Appendix B now reflects the existence of a function value as well as its defining relation, with subformulas. Every argument of the domain is in the reflecting level by transitivity. Existence gives a value there, and agreement and uniqueness identify it with the actual value. The exact image is definable over that level.
* **J0-2.** The fixed tags in §3 make the hypothetical and actual labels agree without \(C\). In §8 the first affected height determines which generators survive truncation. A child swap at a parent on the boundary is dropped, and a root swap survives even at height zero. The truncated action agrees on the lower names and fixes the original higher supported labels by preserving the tails over their fixed prefixes. Thus both the representative recurrence and its comparison to the pure upper bound still hold.
* **J0-3 and J0-4.** The introductory statement now places the finite exceptions after the choice of map. The source reference includes the finite-support argument in §2 of the predecessor.

## Additional arguments

**Cohen labels, lines 856–875.** A finite list of atoms in the extension is already a ground tuple. Projection on that list with one extra distinct atom gives a finite product of Cohen forcings over the kernel. Below a condition on the earlier coordinates forcing a binary real, deciding an unused bit there and setting the opposite bit on the extra coordinate gives dense disagreement. The extra real is therefore outside the shorter extension. An injection of \(\omega\) into the atoms would give a pure sequence of distinct row reals coded by one subset of \(\omega\). The finite-coordinate result would put every term in one shorter extension, which is impossible. Both values of the first bit occur arbitrarily many times by density. The two infinite pieces transfer to the pure set of labeling reals, and a countably infinite sequence there would pull back in the atomic extension. This establishes both conclusions for both sets.

**Bounded satisfaction, lines 1354–1366 and 1391–1398.** Replacement bounds the least expression ranks needed to represent all objects of the specified level. Increasing the bound to include its canonical pure expressions covers the parameters and the candidate object. A leaf first occurs at level zero. A constructor first occurs one level after the supremum of the first levels of its constituent values, including the empty case. Each realization of a child instruction can be matched in either alphabet by extending a finite matching. Induction therefore gives the same first level on both sides. Restricting to the bounded expression values lying in the formal level preserves both directions of witness matching. The satisfaction induction is on two set structures, uniformly in the formula code. It requires neither a proper-class truth predicate nor a claim that every object of the full formal hierarchy has an expression. In the pure-label case the full tagged hierarchy is isomorphic via any labeling, and its corresponding set level gives the required satisfaction comparison.

**Remaining dependencies.** The weak homogeneity argument in §9 uses the pure reduct only, so it does not require invariance of the generic predicate. The SVC version in Theorem C follows from the covering and hull lemmas, which do not use countability. The mixed covering set can remain outside the kernel because the elementary submodel, its collapse and the ordinal bounds are pure. The explicit set-only subset convention agrees with the uses of Power Set throughout.
