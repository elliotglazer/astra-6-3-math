> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A fixed odd-dimensional Hecke Prym for a cubic surface

29 December 2026. The family over a line has degree four in the plane parameters. This allows a fixed abelian variety before seeking inert good primes for high twists. It does not solve the residual control problem.

## 1. Three tangencies
Use a general simultaneous centre z of conductor_three §1 over k₀. In the plane of planes through z, singular sections form an irreducible curve Δ of degree 12 by Bertini and biduality (the tangent map of X pulls back a hyperplane to 2H of square 12). Outside a finite set the section is irreducible with one ordinary node. The second fundamental form is generically nondegenerate by separability, and planes containing lines of X form finitely many pencils in dual space.

For a general line m in this parameter plane the twelve tangents to Δ at its intersection points have no concurrent triple. Indeed monodromy is S₁₂ since ordered distinct pairs give irreducible incidence and a general tangent is simple, tangent at just one point and avoids the singularities (biduality in characteristic zero). Thus one concurrent triple generically would give every triple, making twelve distinct points collinear on Δ∨. But Δ∨ has degree at most six. It is the projection from z of the ramification curve on X cut by the first polar at z. The tangent line to Δ at T_pX consists of planes through z containing p.

By Hilbert irreducibility specialize with full group disjoint from k₀(ζ₃). Pass to the field of an unordered triple of planes h_i, of degree 220 prime to three. Identify the source line with m and let b_i correspond to the selected planes.

## 2. Quartic interpolation
Let L_i be equations of the three tangent lines, ℓ_i linear forms vanishing at b_i. Fix equivariant nonzero lifts of the h_i in the O(4) fibres by choosing one over the cubic residue field. Take a vector of binary quartics h with those values and ℓ_i² dividing L_i(h). The equations are linear over the ground field by descent. Over the algebraic closure the L_i form coordinates. In coordinate i choose ℓ_i² times a quadratic with two prescribed values at the other marks. Thus the space is affine of dimension three. The variation in coordinate i is a scalar times ℓ_i ℓ₁ℓ₂ℓ₃.

Off the marks evaluations are surjective. By incidence dimension and generic smoothness a general h has no common zero, avoids all exceptional targets in Δ and is transverse to Δ off the marks. At b_i the derivative along the tangent can be varied by the two other coordinates, and the normal second derivative varies independently in coordinate i. The contact has order exactly two. Choose a general such h over the ground field.

The family has 42 I₁ fibres and three I₂ fibres on its minimal resolution. Indeed the only singular sections are irreducible nodal, with total intersection 48. At contact order two the local surface equation is xy=t² up to a unit, hence the resolved fibre I₂. The family maps to X. Every smooth member over a finite extension of the simultaneous centre field is everywhere locally soluble over that extension.

## 3. The label curve
Over geometric constants any line of X gives a section by intersection, including at exceptional values by properness. The nonisotrivial Jacobian E has no geometric-function-field point of order three. Any such section specializes to the identity component at all bad fibres. It is disjoint from the zero section since torsion is étale in characteristic zero. The difference of these two sections would have a multiple vertical and be orthogonal to the fibre components, hence square zero. This contradicts the negative self-intersection of the two disjoint sections (each −4 by the elliptic surface formula).

The 45 geometric inertias are nontrivial transvections on E[3]. If their fixed lines coincided, their common fixed vector would give such a section. They generate SL₂(F₃), since inertia generates over the geometric projective line and two transvections with different fixed lines suffice. Let D be the connected cover of the base by nonzero labels T of E[3], normalized and completed. At each singular member the permutation is two fixed points and two triples, or one fixed point and one triple on D₊=D/(±1). Riemann–Hurwitz gives
    2g(D)−2=−16+4·45=164,    2g(D₊)−2=−8+2·45=82.
Thus g(D)=83, g(D₊)=42, D→D₊ is étale and the Prym A has odd dimension 41. The signed Hecke correspondence of conductor_three §20.2 over k=k₀(triple,ζ₃) gives U²=−3 with adjoint −U and first kernel of order 3⁴¹.


## 4. Marked obstruction and degree test

For the generic cubic C/k(t) take b=ob_C(T) in Br(k(D))[3]. This extends to D. At smooth parameters use properness of the relative Picard in degree zero. At bad parameters the nodal cubic has a smooth point over its residue field (project from its rational node), so b vanishes over the completion by Hensel. At every number field completion all closed-point evaluations vanish by the centre property and the same argument at bad fibres. Local duality for proper smooth curves gives b_v=0.

The Hochschild–Serre image is in Sha(A/k)[3] since b is odd under label negation. Inverting two identifies the odd part of geometric Pic with the Prym summand. The edge kernel consists of constants, on which this projector is zero, so vanishing implies b=0.

Suppose b=0 and X has index three. Extend an actual degree-zero divisor of class T to Z on the resolved family over D. This surface maps to X, so Z² is a multiple of three. Choose a geometric line section as origin. It avoids every node, since the tangent plane would contain the line. At an I_j fibre (j=1,2) the two fixed labels have component zero, and the two ramified labels become I_{3j} with components j and 2j by the Tate curve. Vertical correction to Z² at each ramified label is 2j/3 modulo integers by the inverse A_{3j−1} intersection matrix. Unramified corrections are integral. The integral differences are constant on each Galois orbit and every orbit size is divisible by three since the parameter determines a unique node on X.

The corrected square vanishes since three times Z is vertical up to linear equivalence, and after correction it is orthogonal to all fibre components. But the correction sum is congruent to (4/3)(42+2·3)=64 modulo 3, a contradiction. Thus b=0 suffices to produce a point on X over the original number field by the prime-to-three degree theorem for cubic surfaces, since the extensions used have degree prime to three.

The label class is in fact killed by U. The Brauer obstruction is functorial under field extension and corestriction. On the common triple-label correspondence the three partner labels sum to zero, hence U annihilates b. Thus the edge class is in Sha(A/k)[U]. What remains is the simultaneous realization of the arithmetic test for this odd-dimensional representation. Changing the degree of the parameter curve does not establish that test.
