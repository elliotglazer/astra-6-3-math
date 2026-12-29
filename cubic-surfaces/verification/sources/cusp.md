# The controlled collision and the signed local index

**Source and application record, 29 December 2026.** This record checks the collision in §7.3, its preservation in §§7.4–7.5 and the parity calculation in §10.4. The manuscript under review is *family-proof.md*, SHA-256 **5672E13C59FD780BC06238E4318F7569722B5DD6B033812744301E53720DFA54**. Equation numbers refer to that text. See [Protocol A, edition 2 with the December amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md).

| Entry | Claim | Manuscript use |
| --- | --- | --- |
| [CU-01](#cu-01) | Inert prime, open condition and local starting point | §7.3, (20) |
| [CU-02](#cu-02) | Pointed lift and one degree-one completion | §§7.3–7.5 |
| [CU-03](#cu-03) | Regular two-component model | §10.4, (37) |
| [CU-04](#cu-04) | Identity component of the Néron model | §10.4 |
| [CU-05](#cu-05) | Good reduction and integral torsion comparison | §§10.2, 10.4 |
| [CU-06](#cu-06) | Descent, inertia and the first kernel on the tail | §10.4, (37) |
| [CU-07](#cu-07) | Local Kummer images and the minus sign | §§10.2–10.4, (37) |
| [CU-08](#cu-08) | Quadratic base change and global parity | §§10.3–10.4, 11.2–11.3, (35)–(37) |
| [CU-09](#cu-09) | Editions, comparisons and scope | All preceding entries |

## CU-01

The signed fields at this step satisfy $k=K(\mu_3)$ and $[k:K]=2$. By [Serre, §2.1, Théorème 1, p. 131](https://www.numdam.org/item/PMIHES_1981__54__123_0.pdf#page=10), applied to the nonidentity class in this finite Galois group, the inert primes have density $1/2$. One can discard all previously excluded places, the supports of $2,3,d_0$, the finitely many bad primes of the surface and starting torsor of §3.4, and any bounded range of norms. Take $v_0$ of residue size $q>d+2$, with $d=3(r+e)$ and $r,e$ positive even integers from §§4.1–4.2. Frobenius acts on $\mu_3$ by inversion, so $q\equiv-1\bmod 3$. Every unit is a cube here. Cubing permutes the nonzero residue classes and its derivative at a unit is a unit.

Write $\alpha$ for the unit denoted $c$ in (20), reserving $c$ for the arithmetic involution. Choose integral $b_0$ and $d-2$ distinct residue classes different from $\bar b_0$, and let $G$ be a monic lift of the polynomial with these $d-2$ simple roots. For a uniformizer $\varpi$ the polynomial
$$
  ((t-b_0)^2-\alpha\varpi)G(t)
$$
is separable. The two displayed factors are coprime on reduction. The differential of multiplication on monic factors of fixed degrees is invertible there, by reduction modulo each factor and the degree bounds. Thus all nearby coefficient vectors admit nearby monic factors. Completing the square in the quadratic factor preserves valuation one of its discriminant on this neighborhood. This establishes openness with $b_0,\alpha,G$ allowed to vary. An open box meets every dense Zariski open in affine space since a polynomial vanishing on a box over an infinite local field vanishes identically.

For the local starting point one can give the following direct argument. The number of affine zeros of the reduced cubic in four variables is zero modulo the residue characteristic, by summing $1-G_3^{q-1}$ over the four coordinates. Each monomial has some exponent below $q-1$, whose sum is zero, including exponent zero. The origin is one zero, so there is a projective zero. It is smooth. Use the full starting torus torsor $\mathcal P\to X$ of §3.4 before deleting exceptional starting points. At the chosen good primes this torsor and the surface have smooth models, obtained by clearing the finitely many denominators in the smooth charts, torus splitting data and torsor identities. Its fibre over the residue point has a rational point. Indeed over an algebraic closure the Frobenius difference on the torus is represented in split coordinates by $qP-I$ for a finite-order integral matrix $P$. Its determinant is nonzero, so the adjugate and surjectivity of nonzero power maps give surjectivity. This permits translating any geometric point of the fibre to a Frobenius-fixed one.

Smooth lifting now supplies a local point. Here and below, a unit Jacobian minor allows successive correction modulo increasing powers of the uniformizer with the free coordinates fixed. Equivalently one can use local parameters at a smooth point over the field and shrink until Newton iteration applies. Their values then contain an open box. In a smooth integral chart the complement of a dense open has lower dimension and so does the closure of its image in the parameter space. The box therefore meets the desired open. This allows all the ordinary exclusions on the starting lift in §§3.4–3.5, even if the original residue point belonged to an excluded set.

## CU-02

Use the smooth component of §§4.1–4.4, the pointing of §6.1 and its spread to the good coefficient open. With $u\ne0$ the final monic form $F$ is independent of $f,h,u$ in (11), since $A_*=(F-fh^3)/u^4$ has degree below $d$. The open of [CU-01](#cu-01) can therefore be combined with the auxiliary open conditions. A single general polynomial vector on the base line and a common starting lift give an equal-sheet point of $\mathscr L$ on this component, smooth over the coefficients by §4.4. The smooth starting chart and independent polynomial parameters have locally dense points as above. One uses the section of the pullback of the finite étale cover $E$ along $\mathscr L$ supplied by §6.1. No local surjectivity of an arbitrary finite étale cover is needed.

The other marked point $Q$ from §7.2 has $u=0$, whereas the local point here has $u\ne0$. High-degree equations through $Q$ can have prescribed values and first derivatives at the local point. In projective coordinates multiply a linear expression by a high power of a separating form vanishing at $Q$ and invertible at the local point, and reverse the two roles to prescribe the other jets. Linear expressions in an affine chart span the first jets of an embedded smooth variety. Choose independent relative differentials at both points as in §7.4. For small changes of coefficients the implicit equations still have a nearby local solution, by fixing the unused coordinates and solving with an invertible minor. The condition (20) remains open there. In the extra cubic normalization use $b(F_Q)=1$ with $b$ sufficiently close to the leading form $a$ locally. The ratio $a/b$ at the local solution is then sufficiently close to $1$ to have a simple local cube root. The same interpolation applies to the cuts down to $\Gamma$.

These finite local conditions enter the Bertini and Hilbert steps of §§7.1, 7.4–7.5. The [specialization record, SP-03–SP-07, SP-11 and SP-13](specialization.md), gives the simultaneous approximation and retention arguments. In the last linear system $|mQ|$ a simple local zero suffices. Indeed a nonconstant function in this system has nonzero differential away from finitely many points in characteristic zero. Vary the local point slightly within the open and subtract the value of the function there. Its resulting simple zero persists under small coefficient changes. This yields one degree-one local factor in the degree-$m$ specialization field, with the lower completion unchanged and the cyclotomic extension still inert there. There is no demand on the other factors at $v_0$. Since $3\mid d$, the coordinate $y/t^{d/3}$ at infinity has cube $d_0$ there, so every factor has a point at infinity. From here on $E$ denotes the selected **lower local field**, as in §10.4.

## CU-03

Put $r_0^2=\alpha\varpi$, $E'=E(r_0)$, $M=E'(\mu_3)$, $\sigma^3=r_0$, and $L=M(\sigma)$. The quadratic and cubic uniformizer equations are Eisenstein. Explicitly the valuations of the roots over their respective base fields are $1/2$ and $1/3$, forcing ramification of at least the full degree. The residue size of $E'$ is still $q$, so $M/E'$ is unramified quadratic. The extension $L/M$ is cyclic, totally and tamely ramified of degree three, and $L/E'$ is Galois. Write $R=\mathcal O_L$. The residue characteristic $p$ exceeds three.

Blow up the base line over $\mathcal O_M$ at $(a,r_0)$ with $a=t-b_0$, and then change base to $R$. The two charts containing the exceptional line have $x=a/r_0$ and $ab=r_0$ with $b=1/x$ on the overlap. In the finite $x$ chart the covering equation is
$$
  y_1^3=d_0(x^2-1)G(b_0+r_0x),\qquad y_1=y/\sigma^2.
$$
The special branch points there are simple. Off the node the main chart likewise has only simple branch points. At infinity use $t^{-d/3}y$ with cube a unit. In these regions the covering charts are smooth over $R$, by the partial derivative in the source coordinate at a simple root and the partial derivative in the covering coordinate elsewhere.

Near $a=b=0$ put $w=d_0(1-b^2)G(b_0+a)$, a unit, so $y^3=a^2w$. The finite normalization there is obtained by adjoining
$$
 A=a/y,\qquad B=\sigma/A,\qquad
 A^3=a/w,\quad B^3=bw,\quad AB=\sigma,\quad y=A^2w.
$$
Indeed after adjoining a unit $z$ with $z^3=w$ by an étale extension, set $A'=zA$ and $B'=B/z$. The chart becomes $a=(A')^3$, $b=(B')^3$, $A'B'=\sigma$, with the same étale unit extension. This description has no vertical torsion and agrees with the generic field algebra after inverting $\sigma$. It is regular at the node since $A',B'$ generate the maximal ideal of the two-dimensional local ring there. Thus the finite birational chart is normal and gives the normalization. The charts glue by uniqueness inside the generic function field. They are finite over the projective blown-up base, hence proper, and flat over the discrete valuation ring by torsion-freeness.

The geometric special fibre has two smooth components meeting transversely at just one point. They are the normalizations of
$$
 C_0:\ y^3=\bar d_0(t-\bar b_0)^2\bar G(t),\qquad
 C_1:\ y_1^3=\bar d_0(x^2-1)\bar G(\bar b_0).
$$
Each is connected, since a simple root prevents the right side from being a cube. On each branch of the node the parameter downstairs is the cube of a parameter upstairs. This accounts for the entire degree there. The term *cusp* refers to the unnormalized double-root equation on the main component. The final curve model has a separating node.

For the genera one can calculate the pushforward of the structure sheaf under the finite map to the line. For a binary form of degree $3n$ with simple roots it is the sum of $\mathcal O,\mathcal O(-n),\mathcal O(-2n)$ by the basis $1,y,y^2$ in local frames. At a single double root with local parameter $s$ one replaces the last generator by $y^2/s$, by the local parametrization $s=z^3,\ y=z^2$ after removing a unit. This raises the last degree by one. On the line $h^1(\mathcal O(-j))=\max(j-1,0)$ for $j\ge 0$, by Laurent monomials on the overlap of the two affine charts. Taking $n=d/3$ gives genus $d-2$ generically and $d-3$ on $C_0$. The tail has a third simple branch point at infinity after homogenization to degree three, hence has genus one. Its two finite branch points are rational.

## CU-04

Let $f:\mathcal C\to S=\operatorname{Spec} R$ be the model of [CU-03](#cu-03) and $J$ the generic Jacobian over $L$. Use the fppf Picard functor $P$, the schematic closure $E_{\rm id}$ of the generic identity, and $Q=P/E_{\rm id}$, local notation in this entry. Superscripts $0,\tau$ select the identity component and the inverse image of torsion in the component group fibre by fibre. See Raynaud [(1.2), p. 28](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=3), [(3.2)(d), p. 40](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=15) and [(8.0)–(8.0.1), p. 63](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=38). In particular $Q$ is smooth and separated and the generic fibre of $Q^\tau$ is $J$, since the degree group of a smooth geometrically connected curve has no torsion.

1. Raynaud [(8.1.3) and Théorème (8.1.4)(a), pp. 65–66](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=40) make $Q^\tau$ the finite-type Néron model $\mathcal J$. Indeed $f$ is proper and flat with equidimensional one-dimensional fibres. Regularity suffices for the stated factoriality hypothesis after strict henselization, as the theorem explicitly notes. The residue field is finite, hence perfect.
2. Raynaud's property $(N)^*$ and total multiplicities are in [(6.1.1), (6.1.4), p. 48](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=23). The reduced nodal fibre has no embedded components and the total space is regular at its component generic points. Also $f_*\mathcal O_{\mathcal C}=\mathcal O_S$. A global function is a scalar on the proper geometrically integral generic fibre, and regularity along the special fibre forces the scalar to be integral. The geometric multiplicities are both one. Thus [(8.2.1), (i) to (vi), and the first paragraph of its proof, pp. 66–67](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf#page=41), give the canonical isomorphism $P^0\to Q^0=\mathcal J^0$.
3. Over an algebraic closure of the residue field, line bundles on the nodal union are line bundles on the two components with an identification of their fibres at the node. Locally this is descent along the ring of pairs with equal residues at the node, in which matching trivializations yield a free rank-one module. In families the identification can be chosen locally on the parameter base. Two choices differ by a unit on that base, absorbed by a scalar automorphism on one component. Thus restriction is an isomorphism of Picard functors after sheafification. Taking identity components gives
$$
  \mathcal J^0_{\bar s}\ \simeq\ J(C_0)\times J(C_1).
$$
In particular there is no torus from gluing. This assertion concerns the identity component. The next step deals with the entire fibre.

## CU-05

The geometric special fibre of $\mathcal J$ has finitely many components. Each is a translate of the proper product in [CU-04](#cu-04), so the entire special fibre is proper. Apply [Serre–Tate, Lemma 3, pp. 495–496](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf#page=5) to this smooth separated finite-type model with geometrically connected generic fibre. The result is properness of the model and geometric connectedness of its special fibre. This proves good reduction of the **Jacobian** over $L$. The displayed model of the **curve** still has a node.

For $m$ prime to $p$, [Serre–Tate, Theorem 1(a) to (b), p. 493](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf#page=3) shows that inertia over $L$ fixes $J[m]$. The residue field is perfect. Their [Lemma 2, p. 495](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf#page=5) identifies the inertia invariants by reduction with geometric $m$-torsion on the special fibre. Combining these gives the integral comparison
$$
  J[m](\bar L)\ \simeq\
     J(C_0)[m](\overline{\mathbf F}_q)\ \oplus\
     J(C_1)[m](\overline{\mathbf F}_q).
$$
Equivalently, multiplication by $m$ is étale at the identity by its invertible tangent map, so the subgroup reducing to the identity is uniquely $m$-divisible. This is the lifting step in Lemma 2. The isomorphisms commute with passage between levels and apply in particular to every $m=3^j$. There is no assertion that the generic Jacobian splits.

The blown-up base descends to $\mathcal O_{E'}$ since its centre is $(t-b_0,r_0)$. Its base change and the normalization in the given cubic cover admit the semilinear descent action by uniqueness of normalization. The deck maps act too. These actions preserve both components by their maps to the two base components. The relative Picard construction, the quotient by the identity closure, restriction to components and reduction all commute with these isomorphisms. Hence the comparison is equivariant for the full lower decomposition group and deck maps, including the action on roots of unity. For a smooth proper curve model with smooth geometrically connected special fibre the same argument with just one component gives the ordinary good-reduction comparison used away from the collision.

## CU-06

Let $\zeta$ be a primitive cube root of unity, write $\rho$ for rotation of the covering coordinate by $\zeta$, and let $\lambda=\rho-\rho^{-1}$. On each Jacobian $1+\rho+\rho^2=0$. On divisors this sum is pushforward to the quotient line followed by pullback, also at the totally ramified points, and the line has trivial degree-zero Picard group. Hence $\lambda^2=-3$ and $\lambda=\rho^{-1}(\rho+1)(\rho-1)$ with the first two factors invertible. All these statements are unchanged if one uses the inverse generator.

Choose a lift $F$ of lower arithmetic Frobenius fixing $\sigma$. It exists since $\sigma^3=r_0$ and $M/E'$ is unramified, or by the automorphism of $L$ acting by inversion on $\mu_3$ and fixing $\sigma$. It acts on the special curves in the displayed coordinates by the $q$-power map. Over $M$ a generator of the descent inertia group has $\tau\sigma=\zeta\sigma$. On geometric points the main coordinates $t,y$ reduce unchanged under inertia. On the tail,
$$
  x(\tau P)=\tau(x(P)),\qquad
  y_1(\tau P)=\zeta^2\,\tau(y_1(P)).
$$
These follow by dividing the transformed $y$ by the fixed coordinate denominator $\sigma^2$. Thus the action on the special fibre is identity on $C_0$ and a nontrivial rotation on $C_1$. The inverse convention for pullback exchanges the two generators, with the same invariant subgroup. Inertia over $L$ is already trivial on the torsion under consideration.

On the elliptic Jacobian $J(C_1)$ the inertia-fixed three-primary subgroup is therefore exactly $\ker\lambda$. This subgroup has order three. Indeed $[3]$ has nine geometric kernel points in characteristic $p\ne3$ by the prime-to-characteristic torsion formula [Serre–Tate, p. 493](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf#page=3), and $\lambda$ is surjective with square $[-3]$. The two points over $x=1,-1$ give a nonzero difference. Otherwise a rational function with just one simple pole would give a degree-one map of a smooth genus-one curve to the line. The difference is fixed by rotation and three times the difference is principal by $(x-1)/(x+1)$. It spans the kernel and is rational over $\mathbf F_q$. The corresponding generic branch sections $t=b_0\pm r_0$ specialize to these points in the smooth tail chart. Their difference has multidegree zero, so restriction in [CU-04](#cu-04) gives exactly this class on the tail and zero on the main component. In particular the tail kernel has lower Frobenius sign plus.

## CU-07

Write $V=J[\lambda]$ as in (32), and take all dimensions over $\mathbf F_3$. The two summands of [CU-05](#cu-05) on three-primary torsion will be denoted $D_0,D_1$, with $V_i=D_i[\lambda]$. The comparison is one of Galois modules with deck action. It suffices for computing Kummer classes since any $\lambda$-division of a three-primary point is again three-primary by $\lambda^2=-3$.

Here is the precise reduction to torsion. On $J(L)$ the kernel of reduction to the finite group of residue points is uniquely three-divisible by [CU-05](#cu-05). Its intersection with $J(M)$ has the same property by uniqueness of division and Galois invariance. Call this intersection $B$. The finite quotient $J(M)/B$ has its three-primary part lifted isomorphically by $N=J(M)[3^\infty]$. Indeed for a coset killed by $3^j$ subtract from a representative the unique division in $B$ of its $3^j$-multiple. On $B$ and on the prime-to-three part of the quotient, $\lambda$ is invertible by its square. It follows that
$$
  J(M)/\lambda J(M)\simeq N/\lambda N,\qquad
  N=D_0^{G_M}\oplus D_1^{G_M}.
$$
These identifications respect $c\in\operatorname{Gal}(M/E')$ on the point quotients. The Kummer injection $\partial$ into $H^1(M,V)$ satisfies
$$
  c\,\partial(P)=-\partial(cP).
$$
Indeed if $\lambda Z=P$, then $\lambda(cZ)=-cP$, and conjugating the cocycle $gZ-Z$ gives the cocycle of $cZ$. The anti-equivariance uses the action on $\mu_3$. Thus the contribution from the tail to the Kummer image is a **minus** line because $D_1^{G_M}=V_1$ is a plus line by [CU-06](#cu-06), and $\lambda$ kills it. Its plus local dimension is zero while $\dim V_1^{G_{E'}}=1$.

On $D_0$ inertia is trivial and $\lambda$ is surjective on geometric three-primary torsion, since its square is $[-3]$. Division in $D_0$ gives unramified Kummer cocycles. On the finite group $D_0^{G_M}$ the sizes of kernel and cokernel of $\lambda$ coincide, so the dimension of this Kummer image is $\dim V_0^{F^2}$. This equals the dimension of the entire unramified subgroup $V_0/(F^2-1)V_0$. In fact a procyclic cocycle is determined by its value on $F^2$, every value works by passing to an order divisible by three times the order of the action, and coboundaries give precisely the indicated image. Conjugation by $F$ acts on this quotient by $F$ on values. Its plus dimension equals
$$
  \dim V_0/(F-1)V_0=\dim\ker(F-1\mid V_0).
$$
For the first equality of dimensions with the plus part use the relatively prime factors $F-1,F+1$ of $F^2-1$ as polynomials, then use rank-nullity. No semisimplicity of $F$ on $V_0$ is required.

The main summand consequently contributes zero. Adding the tail gives exactly
$$
   \dim L_{\rm loc}^+-\dim V^{G_{E'}}=0+(0-1)=-1.
$$
This proves (37). At any good finite place away from three, the same unramified argument for the whole $V$ gives zero difference at an inert place. At a split place the two upper local groups are interchanged and the plus subspace is one copy. The unramified dimension in that copy again equals the lower invariant dimension.

## CU-08

Take $K$ at the stage of §10.4 and let $\Omega/K$ be a finite Galois field containing $k$, the normal closure of the field giving (29) and any other finite data to be kept disjoint. Choose one further good prime of odd residue characteristic unramified in $\Omega$. Prescribe a square class equal to $\alpha\varpi$ at $v_0$, of valuation one at this extra prime, trivial at every other exceptional finite place and at all places over three, and positive at real places. Impose sufficiently precise congruences on integral representatives by the Chinese remainder theorem, then add a sufficiently large positive rational integer divisible by the finite modulus. A unit congruent to $1$ with error of valuation greater than twice the valuation of $2$ has a square root by Newton iteration from $1$. This also handles places above two.

The quadratic extension $K'/K$ so obtained has the required completion $E'$ at $v_0$. It is disjoint from $\Omega$ since it ramifies at the extra prime. Thus $k'=K'k$ remains quadratic over $K'$, and restriction over $k'$ retains (29). A point over an earlier field or its completion persists under extension. The restriction of $V$ to the upper field still has the full symmetric action on the augmentation space modulo constants. If a class is fixed, subtract its representative from its transform under a transposition. The difference must be constant and vanishes on untouched coordinates, hence is zero. Every coordinate is then equal, so the class vanishes. The dot product on the augmentation space has radical exactly the constants, and $k'$ contains $\mu_3$. This also gives vanishing of invariants for the Cartier dual $V^*=\operatorname{Hom}(V,\mu_3)$. Both lower global invariant dimensions consequently vanish.

Use the duality and order-formula checks of [SL-04, SL-05 and SL-09](selmer.md) for §10.3. In detail, $V^*$ identifies over $K'$ with the twist of $V$ by the character of $k'/K'$. Restriction to $k'$ identifies the two lower problems with the plus and minus upper problems, since the degree two is invertible. Local duality makes the Kummer image its own annihilator upstairs. The pairing changes sign under $c$, so its two signed parts are exact annihilators across the two signs. Restriction multiplies the local invariant by two, with summation over the two places in the split case. This unit factor preserves annihilators.

Writing $L_v^+$ for the descended plus condition and $h^0$ for the dimension of ordinary invariants, the order formula gives
$$
  \dim S_C^+-\dim S_C^- =
  h^0(K',V)-h^0(K',V^*)+
  \sum_v\bigl(\dim L_v^+-h^0(K'_v,V)\bigr).
$$
This is the additive form of (SL9) in [SL-09](selmer.md), with the lower field $K'$ and the module $V$. For the number-field statement compare [Oesterlé, Appendice IV, pp. 353–354, (1)](https://www.numdam.org/item/SB_1994-1995__37__333_0.pdf#page=22), taking base-three logarithms. His module is finite with continuous action, his dual is the same because $3V=0$, and the conditions are unramified almost everywhere by [CU-07](#cu-07). The formula there counts ordinary local $H^0$, including at infinity, where $H^1$ vanishes for these coefficients. The proof reference he gives addresses the rational field and he indicates the generalization. The separate derivation in SL-09 supplies the number-field comparison.

There is one term $-1$ at the selected completion. All other old exceptional terms, including those over three and at infinity, occur twice by splitting. Good finite places away from three contribute zero, even at the auxiliary ramified prime, since smooth proper good models remain so after base change. Hence the initial difference is odd as asserted in (36). The subsequent changes use (35), with the parity of (36) entering the prescription of the first difference in §11.3.

## CU-09

**Versions read and comparison with publication.** The source texts checked were scans of the following published editions, using their printed pagination. SHA-256 values below identify the PDF copies read. The numerical values play no role in the proof.

* Jean-Pierre Serre, [*Quelques applications du théorème de densité de Chebotarev*](https://doi.org/10.1007/BF02698692), Publications Mathématiques de l’IHÉS **54** (1981), 123–201. [NUMDAM journal scan](https://www.numdam.org/item/PMIHES_1981__54__123_0.pdf), §2.1, Théorème 1, p. 131, also numbered 331 in the footer. Only the finite qualitative density theorem is used, in CU-01. SHA-256 BFCDA9821742B02801E4F1264750AEBEB656141FBD53FB61B8662333E1491830.
* Michel Raynaud, [*Spécialisation du foncteur de Picard*](https://doi.org/10.1007/BF02684651), Publications Mathématiques de l’IHÉS **38** (1970), 27–76. [NUMDAM journal scan](https://www.numdam.org/item/PMIHES_1970__38__27_0.pdf), pp. 28, 40, 48, 63–67, especially (8.1.4)(a) and (8.2.1), used in CU-04. The first proof paragraph of (8.2.1) gives the particular map on identity components required here. SHA-256 FDBA4B96E9F3FA3EEB158868217B95FFD4172F128148A70013115666CF04CF92.
* Jean-Pierre Serre and John Tate, [*Good reduction of abelian varieties*](https://annals.math.princeton.edu/1968/88-3/p05), Annals of Mathematics (2) **88**, no. 3 (November 1968), 492–517. [Published issue](https://doi.org/10.2307/1970722), [JSTOR scan](https://wstein.org/papers/bib/Serre-Tate-Good_Reduction_of_Abelian_Varieties.pdf), §1, pp. 493, 495–496, Theorem 1 and Lemmas 2–3, used in CU-05–CU-07. The reduction map in Lemma 2 starts from inertia invariants. Theorem 1 supplies their equality with the entire torsion over the good-reduction field. SHA-256 93A2F4E0CD8D9E49C4D96BAA76753CA8DEBF2D1F06E58D563FE1F30FD81DFEB7.
* Joseph Oesterlé, [*Travaux de Wiles (et Taylor, …), partie II*](https://www.numdam.org/item/SB_1994-1995__37__333_0/), Séminaire Bourbaki 1994–95, exposé 804, Astérisque **237** (1996), 333–355. [NUMDAM volume scan](https://www.numdam.org/item/SB_1994-1995__37__333_0.pdf), Appendice IV, pp. 353–354, (1), used for comparison in CU-08. SHA-256 2998EA84F6148A41DB03A68A886B6DFD6009465F06AC045E3EF61A84335C5B3A.

**Corrections and scope.** The publication records and searches by title for corrections disclosed no applicable change to the cited statements. No final text in this list remains inaccessible. In §10.4 the phrase “extension for good reduction” should explicitly refer to the Jacobian. The special curve is of compact type with a separating node, and the direct product comparison applies integrally to prime-to-$p$ torsion. No change to (37) or (36) is required.

The local argument assumes the starting and section constructions in §§3.4–4.4, the pointed cover and marked charts of §6, the global Bertini and Hilbert assertions of §7.1, and the finite image of §9.4. See the [section and interpolation record](matching.md), [monodromy record](monodromy.md) and [Selmer record](selmer.md) for the corresponding inputs. CU-02 checks the compatibility of this particular local condition with the stated global slicing procedure. This record does not independently prove those global inputs or any later scalar-change, Cassels–Tate or descent assertion.
