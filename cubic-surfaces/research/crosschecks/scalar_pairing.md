> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 20946–21111*

## 282. Independent arithmetic checks on the fixed-curves argument

This checks [family_geometric §§53–55 and 63](../antecedents/family_geometric.md)
**conditional on** the stated geometric objects, local solubility,
full image (144), parity (143), and finiteness on the relevant twists.
The arithmetic uses the first twist only to set up the local list.
It does not need any of the H3 comparison hypotheses above.

### Descent and pairings

Use additive notation for $3$-division and for roots of unity
after a choice of generator over $k$. Write $\chi$ for the sign
of $k/k^+$. On $J=J(Y)$ the dual of the deck rotation is its
inverse and $1+\rho+\rho^2=\pi^*\pi_*$. Thus the induced
$\lambda_B=\varphi\psi$ and $\lambda_A=\psi\varphi$ have square
$-3$. In the identifications $B^\vee=A,\ A^\vee=B$, one has
$\psi^\vee=\psi,\ \varphi^\vee=-\varphi$ by restricting or
passing through the quotient of the principal polarization.
The inclusions of the kernels are the ones in (123),(124),
with $\psi$ sign-preserving, $\varphi$ sign-reversing.
In particular both kernels are fixed by deck rotation on points.
This identification is unchanged after scalar twists.

For the geometric isogeny pairing write
$e_{-\alpha}=-e_\alpha$ in additive notation. On $U$ the pairing
$e_\psi$ is alternating, of multiplier $\chi$ on both arguments
transformed by a lower Galois element. On $T$ the pairing
$e_\varphi$ is symmetric and has multiplier one, since the
multiplier $\chi$ from the value in roots of unity and the
factor $\chi$ from conjugating the isogeny cancel. The same
calculation gives multiplier one on $V$ and on
$W\times W'$ for the indicated $\lambda$ pairings. After taking
local degree-two invariants the comparisons have signs plus
on $H^1(U)$ and minus on $H^1(T),H^1(V)$, because a field
automorphism preserves the invariant on the Brauer group.
The cup on the former is symmetric and those on the latter
are alternating. Thus the two signs are individually self-dual
for the first comparison and paired against each other for
the second and third. This distinction does not introduce
a sign on Cassels–Tate composed with $\psi$: that polarization
itself is defined over $k^+$. Naturality gives
$\langle\lambda_B x,\psi y\rangle=-\langle x,\psi\lambda_B y\rangle$.
If $\Sha(B)[\psi]=0$, perfect duality and finiteness make
$\psi$ an isomorphism on the three-primary groups. The bound
on the $\varphi$-kernel thus bounds the $\lambda_B$-kernel
on this signed perfect alternating group, exactly as required
for §53.2.

### The branch third-divisions determine both local maps

With the convention of §63 put
$R_i=P_i-\pi^*q_i\in \operatorname{Pic}^1(Y_{\bar k})$.
They have norm $p$ and
$$
      3R_i=\pi^*p,\qquad \sum R_i=(r/3)\pi^*p .
$$
The second equality uses the indicated normalization of the
$q_i$ and the trivialization of the branch root line after
pullback against the sum of the ramification points. Equivalently
one can use its tautological section on the cyclic cover.
Consequently the map $a\mapsto\sum a_iR_i$ using integer lifts
of total sum zero is a well-defined linear section of (123)
over geometric constants. Deck rotation fixes these classes.
For $s$ in the lower Galois group one has
$sR_i=R_{si}-\pi^* b_{si}(s)$. Thus on an invariant
branch class the connecting reading at upper Frobenius
$\sigma$ is
$$
                 D_\sigma(a)=-\sum_i a_i b_i(\sigma)
                                     \pmod{(\sigma-1)U}.
$$
The possible displacement by a constant is harmless by the
sum relation. If $\sigma=F^2$ and $Fa=\epsilon a$ modulo
constants, then contraction with $b(F^2)$ is
$(1+\epsilon F)\sum_i a_i b_i(F)$.
In particular at the two U-removal types take zero translation
on the designated fixed label, and opposite translations $v,-v$
on two other labels of distinct $a$ values, with $Fv=\epsilon v$
on the chosen semisimple plane. The reading is a nonzero
multiple of $2v$ in the indicated coinvariant space. Choosing
the zero translation simultaneously makes $q_1$ fixed and
gives a local degree-one class of norm $p$ directly by $R_1$.

For arbitrary inert good places let $d$ denote the dimension
of each eigenspace $U^{F^2,F=\pm1}$, and $t_\pm,e_\pm$ as
in §55.3. The dimensions on $U$ agree without a semisimplicity
hypothesis: invariants for each sign of $F$ are dual to the
opposite coinvariants and kernel and cokernel dimensions agree.
Likewise $W,W'$ have equal invariant dimensions at *each*
sign by their multiplier-one pairing. Reading their two
filtrations gives
$$
  d+t_\epsilon-e_\epsilon
         =t_\epsilon+d-\operatorname{rank} E_{F^2}|_{U^{F=\!-\epsilon}} .
$$
The negative input sign on the right occurs because $\varphi$
reverses the signs, not because of a relabeling of the $q_i$.
An unramified cohomology value has the same sign as its
coefficient eigenvalue. Evaluation on a tame inertia generator
reverses it, since conjugation by lower Frobenius inverts the
order-three tame quotient. Thus for the two isogenies one
gets the following direct checks of the local dimensions.

| condition, sign $\epsilon$ | unramified intersection | inertia rank | total new dimension |
| --- | --- | --- | --- |
| $\psi$ | $e_\epsilon$ | $d-e_\epsilon$ | $d$ |
| $\varphi$ | $e_\epsilon$ | $t_{-\epsilon}-e_{-\epsilon}$ | $e_\epsilon+t_{-\epsilon}-e_{-\epsilon}$ |

Indeed at good places away from three, old torsion is
unramified. Twisted inertia fixes exactly the deck kernels,
since the scalar is ramified of order three. On division
of a point in the opposite kernel the resulting inertia
difference is the other isogeny applied to the point up to
a nonzero constant on the first module. The relevant division
is killed by three because its $\lambda$ image is killed by
$\lambda$. Zero inertia means one can take this division in
$W$ or $W'$ already, giving the two intersection images.
This also checks the sign of the difference contribution
$t_--t_++e_+-e_-$ in (125). In the two U-removals the
other local images are unchanged, even on the signs where
their dimension is positive, since their full inertia ranks
are zero.

### Global conditions

With (144), translation on each simultaneous family of old
Selmer classes modulo the marks is onto. In fact the
fixed translation module has no maps to $U$ since an
$S_r$-invariant class modulo constants is zero, and none
to the two heart modules by the symplectic central minus.
Each heart is absolutely simple by transposition differences.
Its first cohomology on the symmetric group is one-dimensional:
use the augmentation sequence, Shapiro on the permutation
module, and the absence of a 3-part in $H^2(S_N,\mathbf F_3)$.
The latter also follows by lifting adjacent transpositions
uniquely to involutions in a central extension by three.
The commutation and braid relations hold on these lifts
by uniqueness of the involution lift of each conjugate.
Hence the extension splits. A proper image on the kernel
of (144) would have a simple quotient of the direct sum
annihilating that image and so give a forbidden inflation
relation. The argument works simultaneously on both
signs after restriction to the upper group.

There is no additional abelian 3-quotient in the enlarged
group since all these simple modules have zero coinvariants,
the translations of (144) also have zero coinvariants and
the linear factors have no such quotient. Thus the ray
condition only requires raising the chosen prime to an
exponent prime to three. Its valuation is still nonzero
modulo three at each designated upper place. No control
of the angular unit is used in the changes. The U reduction
uses symmetric local comparison in one sign and transverse
rank one. The V,T reductions at split places use both
signs simultaneously so that the occupied unramified
condition on the full pair of places is its own annihilator.
At inert places with no $U^{F^2}$, the ordinary signed
dimension comparison gives all the changes of §63.4.
In particular $(2,D_0-2)$ has no fixed label over the lower
field but does have one over the upper field, exactly the
one needed for the norm and point test. Neither this
choice nor the other ones change any condition at earlier
listed places. I find no arithmetic counterexample to the
conditional argument of §63. This check does not establish
the separate realization of (144) or the geometric inputs.
