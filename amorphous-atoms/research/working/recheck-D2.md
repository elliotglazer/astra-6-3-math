# Mathematical recheck of D2

**Manuscript.** *Amorphous atoms and the failure of weak Löwenheim–Skolem cardinals*.

**Objects checked.** I computed the SHA-256 digests of both TeX sources and of the prior audit before comparing the revisions.

| Object | SHA-256 |
| --- | --- |
| D1 | 2c8cfb5272e0e24827651f21203f6f56798a4494c567c91c0cb4b822a1343247 |
| D2 | 36874cd3dc426774d9c72b96f42dda3ba4d8a66162cd3b2e88b708cdda4ab445 |
| D1 audit | 14db51d9957f9b2c2e6be90ce5384938f8fe940ba9137f9a6c12418d7e83e24e |

**Scope and independence.** I am the contributor who prepared the D1 mathematical audit and assisted with the original proof. I compared the full source diff, rechecked F1, both uses of the boundedness lemma, their downstream consequences, and the other changed passages in context. For unchanged arguments this report relies on the D1 audit. It is a contributor recheck and makes no claim of independent replication, formal verification, PDF inspection or release certification. Line references below are to D2.

**Disposition.** F1 is resolved. I found no remaining mathematical defect in the reviewed proof or any new issue in the changes. The correction places no extra assumption on the ground model or the conclusions of the theorem.

## F1. Boundedness for classes closed under strengthening

Lines 289–319 now impose closure under strengthening and prove the required density assertion for every compatible bound. Write \(D_\eta=D\cap\mathbb P_{\le\eta}\). A condition \(p\) compatible with \(d\in D\) has a common strengthening \(r\) with \(d\). The new hypothesis gives \(r\in D\), hence a compatible \(e\in D_\eta\). A common strengthening of \(r,e\) extends \(p\) and extends a member of \(D_\eta\). Consequently
\[
\{s:\exists e\in D_\eta\ (s\le e)\}
\ \cup\
\{s:\forall d\in D\ (s\perp d)\}
\]
is definable and dense. A generic meeting \(D\) must meet the first part, and upward closure puts the corresponding \(e\) in the generic. This is exactly the step missing in D1. The two-condition example in F1 is excluded because its class was not closed under strengthening.

Existence of the bound still follows from the ordinal recursion in \(M\). Failure of boundedness supplies the next ordinal without choosing a condition. Only after Replacement bounds the recursion through \(\omega_1^M\) does one select conditions from a set-indexed family inside \(M\). The resulting antichain contradicts the finite \(\Delta\)-system lemma. The least compatible bound is definable for each class under consideration without reference to the external generic.

## The two applications and their consequences

**Separation, lines 321–336.** Each \(D_\sigma\) is closed under strengthening since it is defined by forcing the conjunction of membership and the predicate. The immediate subnames form a set. Replacement supplies the least bounds, and Separation within each bounded forcing gives the selected pairs. A true instance yields some condition of \(J\cap D_\sigma\) by the truth lemma. The repaired lemma yields a bounded condition in the same intersection. This condition need not extend the original occurrence of the subname, since it itself forces membership. Closing the positive pairs under the joint stabilizer retains their conditions and preserves their validity.

**Collection, lines 338–354.** A fixed hereditarily symmetric witness at \(p\) remains a witness below \(p\). Thus the second class is also closed under strengthening. Every realized instance is covered by a bounded condition of \(J\) forcing an instance with some witness. Minimizing first the rank and then the coordinate bound of witness names for each selected pair leaves a nonempty set of names. Taking them all, then closing under the stabilizer, supplies a collecting name. The witness for the bounded condition may differ from the initial witness. Collection only requires a witness for the same argument.

**Downstream.** These are the only two applications of the boundedness lemma. In particular the localization argument at lines 362–453 uses its own compatibility test by tree moves and flips. Its final filtering of the invariant family of subset names now has the required Separation theorem. The interpreted universe has Collection for the later translated constructions. No later argument applies the repaired lemma to a class lacking the new hypothesis.

## Other changes checked

* The general statement at lines 65–81 distinguishes the no-weak-LS conclusion for arbitrary set forcing that labels the atoms from the conclusions specific to the displayed forcing. The clarification of external genericity agrees with the countability assumptions. The pointer to [Yao, Definition 21](https://arxiv.org/pdf/2212.13627#page=12) suffices for the name convention.
* At lines 260–287 a refinement of a projected condition lifts while retaining the omitted coordinates. This preserves the atomic density and common-extension tests for names on the smaller factor. Monotonicity holds by induction, and a generic through any common extension rules out opposite forced decisions.
* At lines 408–453 one takes least ordinal bounds on supports, avoiding a choice of supports. The induction for the pure kernel uses the name-rank bound to ensure that the ordinal indexing the ground rank segment belongs to \(M\). At lines 471–489 the sequence constructor respects the action since the ordinal indices are check names. Infinitely many live columns ensure arbitrarily many disagreements for distinct rows.
* At lines 689–746 all finite-union arguments using amorphousness take place in \(N\). For the negative starting decision, if \(q\le p^c\) forces membership, then \(q^c\le p\) forces nonmembership. Thus \(q\) is a positive witness for a sensitive coordinate, as required. For the positive starting decision the witness is \(q^c\). Restricting to the resulting finite set of atoms preserves decisions. Lifting dense requirements while leaving the other coordinates intact proves genericity of the projection, including the empty projection.
* At lines 748–759 the first deciding condition is assigned separately for each argument. Different possible values at that argument must have different deciding conditions. The ground range bound therefore applies to every ordinal map in its particular finite Cohen extension. No common extension containing all such maps is needed.
* At lines 782–836 the appendix restates density closure and makes the domain membership requirement explicit in Collection. For a true instance, a single condition in the generic forcing both conjuncts exists by the truth lemma. Ground Collection over the indicated set of pairs suffices, without the maximum principle.

The remaining edits are expository or typographical. The D1 audit has been retained unchanged.
