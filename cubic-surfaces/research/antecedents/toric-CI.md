> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Local complete intersections for toric switches on a fixed finite cover

Proof for audit, 28 December 2026. This addresses the local divisor problem of [prime_values.md, §§50–53](prime_values.md). The parameter space is allowed to have dimension at least two, as happens before cutting it down to a curve. Two features matter. The curve is chosen **after** the fresh primes, and most of the eventual local points may be totally ramified over their residue fields with ramification index a multiple of three. The test left over concerns the fixed ambient variety.

## 1. Specialization statement

Let $Z/k$ be a smooth projective geometrically integral variety of dimension $d\ge2$ over a number field, with $P\in Z(k)$. Fix a dense open $U\subset Z$ containing $P$, a smooth proper projective spread outside finitely many places, and a bound $r$. Use $\kappa_v$ for the residue field and $Z_v$ for the special fibre. One can shrink $U$ for the following application. Fix another dense open $U_{\rm good}\subset U$ containing $P$, also spread out.

At any finite set of sufficiently large fresh places $v$ with $\mu_3\subset\kappa_v$, make the following assumptions about the local conditions on parameter points over finite extensions of $k_v$.

* Every lift in $U$ of a point in $U_{{\rm good},v}$ is allowed if the ramification index is divisible by three.
* There are distinct closed points $Q_j\in Z_v$ distinct from $\bar P$, of total residue degree at most $r$, with admissible local lifts in $U$ over the unramified extensions of degrees $[\kappa_v(Q_j):\kappa_v]$. For each $Q_j$ a nonempty open of such lifts is specified.
* For some $a_j\in\mathbf F_3$ one has the equality of functionals
$$
       \sum_j a_j\,\operatorname{ev}_{Q_j}
                        =\operatorname{ev}_{\bar P}
              \quad\text{on }H^1_{\rm et}(Z_v,\mathbf F_3).           \tag{1}
$$
Here evaluation is the value on arithmetic Frobenius over the residue field of the point. Equivalently, restrict a character and transfer to $H^1(\kappa_v,\mathbf F_3)$. Constants in (1) give $\sum_j a_j\deg Q_j=1\bmod3$.

At an additional finite set of old places one may require all branches to be split, lying arbitrarily close to $P$. The two sets of places are disjoint.

**Conclusion.** There is a closed point of $U$ of degree prime to three satisfying every indicated local condition, at every place of its residue field over each specified place. The lower bound on fresh residue characteristics and sizes depends only on the original spread, the chosen embedding and $r$, not the particular $Q_j$, their local neighborhoods, or the number of fresh places. The construction uses one smooth projective complete intersection curve over $k$ through $P$. One may require it to stay in additional nonempty Zariski opens of the parameter space of complete intersections through $P$.

The condition (1) applies to any weighted sum of admissible toric residues. If the toric points are chosen from some available set of uniformly bounded individual degree and $\operatorname{ev}_{\bar P}$ belongs to the span of their evaluations, then $r$ can be fixed in advance. Indeed the dimension of the test space is at most $1+\dim H^1_{\rm et}(\bar Z,\mathbf F_3)$ by smooth proper base change and the cohomological dimension of a finite field. A basis of the span suffices.

In the intended third-layer application the first bullet holds when the representation is arithmetically constant on $Z$ through the required three digits and unramified at the fresh prime, the marked third cocycle is constant there with inertia only in the bottom exponent-three layer, and the abelian variety has good reduction on the good residue locus. Restricting to a field with ramification index divisible by three kills that inertia, and the unramified condition is Kummer at good reduction. At a toric residue one must check actual local Kummer membership instead. This statement does not require the $Q_j$ themselves to be away from the boundary. Their lifts, including the ones ultimately used, must belong to $U$.

## 2. A curve with no additional Frobenius invariants

Fix a projective embedding and take $d-1$ hypersurfaces of a common sufficiently large degree $m$ independent of $v$. We prove that through $\bar P$ and the $Q_j$ there is a smooth projective geometrically connected intersection curve $C_v$ with
$$
 H^1(\overline C_v,\mathbf F_3)^{F}
       =\operatorname{im}\big(H^1(\overline Z_v,\mathbf F_3)^{F}
                                         \to H^1(\overline C_v,\mathbf F_3)\big),
                                                                    \tag{2}
$$
where $F$ is Frobenius. The indicated restriction is injective. All cohomology groups in §§2–3 are étale, or the corresponding singular groups when working over the complex numbers.

### 2.1. Pencils through the specified points

Let $R$ be the reduced set of all specified geometric points, including $\bar P$, of size at most $r+1$. First take $d-2$ hypersurfaces of degree $m$ through $R$ cutting out a smooth surface $S$ on $Z_v$. For $d=2$ use $Z_v$ itself. On $S$ use a pencil of degree $m$ hypersurfaces through $R$. We can arrange smooth transverse base locus, geometrically smooth general member and finitely many singular members, each with one ordinary node away from the base and no other singularity. The discriminant along the pencil is reduced.

Here are details of the uniformity in this choice. Take $m$ large enough to separate the required jets at all the prescribed points and at two further points simultaneously. For example a bound exceeding the sum of the lengths of all these ambient jets suffices. Surjectivity for a subscheme of length $b$ at degree $b-1$ follows in an affine chart avoiding its support at infinity, since the spaces of polynomials of increasing degree in the coordinate algebra strictly increase until they exhaust it. Work with first jets at the base points and up to second order at the other two. Ordinary Bertini away from the finite set follows by the one-point singularity incidence, and at the finite set one chooses independent differentials. In the surface linear system a singularity at one of the prescribed points costs two conditions, and two distinct singularities elsewhere cost at least two after the points vary. A degenerate quadratic part at a singular point costs one condition beyond the singularity incidence, in characteristic different from two. At an ordinary isolated node the smoothing parameter has nonzero differential in the system since one can vary the value at the point. Hence a general line in this system has the stated properties. Smoothness and geometric connectedness of the ample cuts follow by the usual connectedness theorem, or by lifting the smooth cuts and using the characteristic-zero statement and smooth proper base change. The prescribed points are simple base points by the differential choices.

All these open conditions have bounded complexity over the configuration schemes of at most $r+1$ distinct geometric marked points. More explicitly the spaces of forms vanishing on these reduced sets are vector bundles over the corresponding étale configurations, by the jet surjectivity. The bad conditions are constructible by the incidences just described and their projections. They are contained in a proper closed subset on each parameter fibre. In fixed affine charts the closures on each fibre have bounded degrees, by elimination with fixed numbers and degrees of equations, or by finite stratification of the configuration schemes. Thus for all sufficiently large finite fields the bad set cannot exhaust the rational parameter vectors. This deals also with nonrational marked points, since the linear spaces descend for every reduced set defined over the residue field. The genus $g$ of a smooth curve of this type and a bound on the number of singular values are fixed. One can use adjunction and the discriminant incidence for these bounds.

### 2.2. Geometric monodromy modulo three

Let $V=H^1(\overline C,\mathbf F_3)$ at a geometric smooth reference fibre of this pencil, with its alternating pairing. Let $W$ be the image of $H^1(\overline Z_v,\mathbf F_3)$ there. Restriction is injective. The geometric monodromy contains symplectic transvections with common fixed space precisely $W$. We need neither irreducibility of the complement nor a splitting of $W$ as a nondegenerate subspace.

For a verification lift the equations of the surface and pencil to the local ring over $v$. One may take the equations over the number field, by lifting the residue coefficients. The smooth base, ordinary singularities with transverse parameter and distinct discriminant points persist. In detail the relative critical locus after blowing up the base is proper, étale at all its special-fibre points by the nondegenerate Hessians and hence finite étale after localization. Its image is disjoint over the strict henselization by the distinct reductions. The lifted projective family is smooth off that divisor. In characteristic zero use complex topology. The surface is obtained from $Z$ by smooth ample cuts, so restriction on $H^1$ to the surface is an isomorphism by weak Lefschetz. Blowing up the base points preserves $H^1$. For the resulting Lefschetz fibration with a section, the fundamental group of the total space is the quotient of the fibre group by the normal subgroup of vanishing cycles. One can see this by cutting the base into a disc containing the critical values, with disjoint paths from a regular fibre, and its complementary disc. The thimbles over the paths kill the vanishing cycles. The remaining gluing loop from the base dies along the section. Compare [Baykur–Hayano, p. 28 of the PDF](https://msp.org/gt/2016/20-4/gt-v20-n4-p10-p.pdf#page=28). On taking homomorphisms into $\mathbf F_3$ the common annihilator of these cycles is exactly the image from the total space. Each nonzero vanishing class gives a transvection by the local Dehn twist formula, with precisely this individual annihilator as its fixed hyperplane. Zero vanishing classes impose no condition. This proves the assertion on the generic fibre integrally at the level needed for mod-three coefficients.

For clarity, specialization here can be checked on a finite cover without a claim about all monodromy in positive characteristic. Exclude residue characteristics dividing $|\mathrm{GL}_{2g}(\mathbf F_3)|$. On the smooth pencil locus take the finite étale frame cover of its first mod-three cohomology. The normalization of the projective parameter line in this cover is smooth proper over the local ring. Indeed étale locally along the discriminant one adjoins an $N$-th root of a parameter for the single branch section, with $N=|\mathrm{GL}_{2g}(\mathbf F_3)|$. The branch inertia has order dividing $N$. The normalized pullback is unramified in codimension one by the tame ramification lemma, and hence étale by purity of the branch locus. Over a strict henselization it is split. Taking the cyclic quotient gives, component by component, the usual smooth root charts of order dividing $N$. This proves the assertion. The geometric connected components of this proper smooth cover are therefore identified under specialization, compatibly with the frame permutations. Removing the branch fibres does not change geometric connected components. The geometric monodromy group on frames, which is the stabilizer of a chosen component after identifying a frame with the identity, is the same in the two characteristics. Smooth proper base change for one good reference member identifies the alternating form and the ambient restriction. This gives the assertion over $\overline\kappa_v$.

### 2.3. Choosing the Frobenius

Let $G$ be the geometric monodromy group on $V$. Let $F_0G$ be the arithmetic Frobenius coset of the pencil over $\kappa_v$. All its members are symplectic since $\mu_3\subset\kappa_v$, and all restrict to the same Frobenius on $W$. Choose $F$ in the coset. If $x\in\ker(F-1)$ is outside $W$, one of the above transvections $T$ has a direction $u$ with $(x,u)\ne0$. Now $u\notin\operatorname{im}(F-1)$, since this image is perpendicular to every fixed vector. For a vector $y$ fixed by $TF$, the vector $(F-1)y$ is a multiple of $u$, hence zero. Thus
$$
                    \ker(TF-1)=\ker(F-1)\cap u^\perp .
$$
The dimension drops by one. Continuing gives an element of the coset with no fixed vectors outside $W$.

For large residue fields this element occurs, up to conjugacy, at a rational smooth parameter. Here is the effective reason that the size restriction is uniform. In the proper frame cover take a geometric component and twist its Frobenius descent by the inverse frame permutation for the chosen coset element, in the convention of a right frame action. The resulting descent preserves the component. Its genus is bounded by tame Riemann–Hurwitz with degree at most $N$ and the fixed branch bound. The Weil bound gives a rational point away from the at most $N$ times the branch bound excluded points, uniformly for large residue fields. Its image is the required parameter by the definition of the twist. Equivalently this is finite-field Chebotarev for the given arithmetic coset. The fixed-space equality in (2) follows. This argument works for a prescribed finite set of residues on the curve, not only one.

## 3. From ambient evaluations to an admissible divisor

Assume here the points $Q_j$ are distinct from $\bar P$, as happens for boundary residues. Fix the representatives $a_j=0,1,2$ in (1). Write $D_v=\sum a_j Q_j$ on $C_v$ and $r_v=\deg D_v$. Pullback induces a surjection
$$
                 H^1(Z_v,\mathbf F_3)\longrightarrow
                 H^1(C_v,\mathbf F_3).
$$
In fact both groups surject onto the Frobenius invariants of their geometric first cohomology, with the same constant kernel, since finite fields have cohomological dimension one. Apply (2). It follows from (1) that
$$
                     [D_v-r_v\bar P]\in3\operatorname{Pic}^0(C_v).
                                                                    \tag{3}
$$
Here are details of the pairing. For a degree-zero divisor $D$ the functional $\sum n_Q\operatorname{ev}_Q$ is cup product with $c_1(\mathcal O(D))\in H^2(C_v,\mu_3)$ followed by trace, by the projection formula for each closed point. The Kummer map of $\operatorname{Pic}(C_v)/3$ into this group is injective. Its degree-zero part belongs to $H^1(\kappa_v,H^1(\overline C_v,\mu_3))$ in Hochschild–Serre. Pairing this group with $H^1(\overline C_v,\mathbf F_3)^F$ is perfect by geometric Poincaré duality and the elementary identification of finite-field first cohomology with Frobenius coinvariants. Hence vanishing of the evaluations against all characters is enough. This proves (3).

Choose a common smooth geometrically integral $k$-curve $C$ through $P$ with the indicated reductions $C_v$ by weak approximation on the spaces of equations vanishing at $P$. One can arrange that on $C$ there are lifts in the chosen opens of each $Q_j$. Indeed first choose one such local lift of $Q_j$, and include its conjugates. They have distinct reductions, including from $\bar P$. Through these lifts and $P$ the defining equations of $C_v$ lift with the same reductions, since the evaluation map on the corresponding integral sections is surjective modulo the maximal ideal by the degree choice, hence surjective. Under sufficiently small changes of the lifted equations, a nearby point survives over the same unramified extension by the implicit function theorem. This proves the claimed simultaneous approximation. The generic smoothness and geometric integrality conditions can also be imposed over $k$ by Bertini and weak approximation. If a coefficient $a_j=2$ take two distinct sufficiently close lifts on this local curve in the same open. Let $\widehat D_v$ be the resulting reduced effective local divisor.

Choose $n$ sufficiently large with $n\equiv1\bmod3$. Over $\mathcal O_{k_v}$ put
$$
                 \mathcal L=\mathcal O_C(nP-\widehat D_v)
$$
on the smooth proper local curve model. Its reduction has the class of $3D'_v$ with $D'_v$ an effective divisor of degree $(n-r_v)/3$ supported in the good open and avoiding every $Q_j$. Indeed (3) gives the class of $D'_v$ over the finite field, and for sufficiently large degree a section nonvanishing at the finitely many exclusions exists by Riemann–Roch and interpolation. The good open on the curve is nonempty because it contains $\bar P$. There is no requirement that $D'_v$ be reduced.

Take a section of $\mathcal L$ reducing to a section with divisor $3D'_v$. The high degree guarantees existence by vanishing of $H^1$ on reduction and base change. We may require at every point $R$ in the support of $D'_v$ that its value at an unramified lift be a uniformizer times a unit. Indeed change the section by a uniformizer times a lifted section with prescribed residue values there. Surjectivity follows from
$$
             n-r_v-\deg (D'_v)_{\rm red}\ \ge\ 2(n-r_v)/3 .
$$
In the disc over each such point, with its unramified residue extension understood, the zeros now give one totally ramified point of degree $3\,\operatorname{mult}_R D'_v$. In a local parameter this is Weierstrass preparation with reduction a power of the parameter and constant coefficient of valuation one. Its polynomial is Eisenstein, and separability holds in characteristic zero. This applies also if the multiplicity is divisible by the residue characteristic. Thus the residual zeros satisfy the first local requirement. Together with $\widehat D_v$ they give a simple divisor in $|nP|$ satisfying the full local condition. Small changes preserve the required neighborhoods and ramification indices by simple-root continuity and Krasner's lemma.

At every old place use the split divisor construction of [prime_values.md, §51](prime_values.md) with the reference point $P$ itself in the desired open. The class condition there is automatic. For completeness, differences of $g$-tuples in that open have image containing an open ball of the Jacobian by the Abel map at a tuple cutting out all regular differentials. Positive sums of the point differences generate an open subgroup since the Jacobian is compact and the sums contain a coset of an open subgroup. Thus every sufficiently large length admits a sum zero, by first using two disjoint submersive tuples, balancing their sum by further points and padding by $P$. The spare submersive tuples permit small perturbations to avoid all coincidences. For real or complex places the identical argument uses open balls in the compact Lie group. 

Finally approximate in the $k$-linear system $|nP|$ on $C$. Simple zeros and the required arithmetic conditions are open at the finitely many places. We can avoid $C-U$ since this set is finite. One of the closed points of the resulting divisor has degree prime to three, and all its local branches meet the specified conditions. This proves §1.

**What remains.** This removes the additional Jacobian that an arbitrary prior curve can introduce. It does not supply the ambient equality (1). It also uses extensions of the original arithmetic field with degree prime to three. The fixed data being preserved are the finite representation and the particular marked lift pulled to that field. No bound on the new Selmer classes of that field is asserted.

## 4. Keeping every new prime harmless by a prescribed boundary norm

There is a more useful version when the family can have bad reduction along a divisor on the characteristic-zero parameter space. The idea of imposing a boundary norm is from the author of [prime_values.md](prime_values.md). Let $\mathcal B=Z-U$ now be a reduced simple normal crossings divisor on the smooth projective variety, after a compactification and resolution if necessary. Work with a good spread of the pair, and retain a fixed good subopen of $U$ containing $P$. Let $L/k$ be a finite Galois extension of bounded degree, possibly chosen **after** the fresh primes. At each fresh place $v$ assume its ramification index $e_v$ is divisible by three.

Replace the last two bullets in §1 by the following conditions.

* The marked closed points $Q_j$ are in the smooth part of the boundary in the special fibre, of bounded total degree. Fix a nonzero normal direction $\nu_j$ at each, over its residue field. At every such point there is an admissible open of lifts defined as follows. In a local parameter $b$ cutting out the boundary one can use unramified local lifts reducing to $Q_j$ with $b\ne0$ and leading unit modulo cubes prescribed by the normal direction, at sufficiently large order of $b$. For the statement here it suffices to require admissibility of all such lifts with positive order divisible by three and leading unit prescribed modulo cubes. If every lift sufficiently close to the boundary point and off the divisor is allowed, there is no leading-unit condition to check. The precise weaker requirement on the curve in the proof is given below.
* For some $a_j\in\mathbf F_3$ there is an equality
$$
      \sum_j a_j\operatorname{ev}_{Q_j,\nu_j}
                          = \operatorname{ev}_{\bar P}
                  \quad\text{on }H^1(U_v,\mathbf F_3).               \tag{4}
$$
Here evaluation with the tangent direction means the following. In a local frame with boundary $b=0$, a Kummer representative has the form $b^a u$ modulo cubes, with $u$ a unit. Evaluate the class of $b(\nu_j)^a u(Q_j)$ in the residue field, using the differential of $b$ on the normal line. This is independent of the frame. One can use a fixed identification $\mu_3=\mathbf F_3$ at the split prime. The representative exists in the regular local ring after removing cubes, by factoriality and the unramified condition off the boundary.

Assume for all primes outside a fixed finite set and the fresh primes that an arbitrary branch is admissible whenever it reduces in $U$ and has unramified data there. Assume also that a branch over which $L$ splits is admissible regardless of reduction, provided it belongs to $U$ in characteristic zero. At all remaining finitely many places require that a split point sufficiently close to $P$ is admissible. In particular this must hold at any auxiliary exceptional places added **after** constructing the global curve. In the application one checks this on the original parameter $P$, and the openness follows for the specified finite local condition. Under the local hypotheses just stated the conclusion of §1 holds with a global curve whose boundary points all have residue fields containing $L$. The only extra hypothesis on the number of fresh primes is the same bounded degree of $L$ for uniformity.

**A necessary precision about lifts.** If the horizontal curve has reduction tangent to the boundary, an arbitrary lift of its equation can lower the $v$-adic contact order in a residue disk. In using this version we impose the following sufficient condition, or directly require the indicated admissible branches in the actual local pencil. There is a fixed positive integer $h$ such that all lifts with $v(b)=h m_j$ and leading unit in the prescribed cube class are admissible, where $m_j$ is the contact multiplicity at $Q_j$ below. This can be any sufficiently large $h$. Choose the local sections whose norm cuts the boundary with all their imposed zeros at an actual unramified lift of $Q_j$. This makes their characteristic-zero boundary restriction vanish there to the exact order $m_j$. On the local curve the boundary equation then takes values with the required valuation and leading unit by taking the curve parameter of valuation $h$. All these assertions persist in a sufficiently small neighborhood of the **local equations** and of the chosen off-boundary points. Thus the global construction requires approximation to high enough precision, not just approximation of equations modulo the residue characteristic. No lift of $Q_j$ itself on the boundary is used for the final divisor.

### 4.1. Surface and special pencil

First choose $d-2$ smooth ample cuts through $P$, prescribing at the fresh primes a smooth surface $S$ through all the marked residues and transverse to all boundary strata. The same jet counting as in §2.1 works, including transversality at the fixed points, and one lifts the equations globally by weak approximation. Use $S$ also for a local or geometric fibre when indicated. Write $B=S\cap\mathcal B$, with canonical section $b$ of $\mathcal O_S(B)$, and fix a very ample class $H$ from the original embedding. In positive or zero characteristic the restriction
$$
              H^1(\bar U,\mathbf F_3)\ \longrightarrow\
              H^1(\overline {S-B},\mathbf F_3)
                                                                    \tag{5}
$$
is an isomorphism for these choices. To see this in characteristic zero apply the usual weak Lefschetz theorem on $H^1,H^2$ of smooth proper varieties, using injectivity in degree two. In the localization sequence for the smooth complement the extra term between $H^1$ and $H^2$ is the direct sum of one residue line per geometric boundary component. Removing intersections of boundary components does not affect this calculation by purity in codimension two. Each component meets the surface in one geometrically connected smooth ample intersection curve. The residue spaces therefore identify, and injectivity on $H^2$ proves the claim. The same proof applies by smooth proper base change to the chosen lifts of the pairs. This also proves the needed compatibility in families of good reduction.

Put $m=[L:k]n_0$ for a sufficiently large $n_0$. We give first the construction at one fresh residue field $\kappa=\kappa_v$. Choose a section $s$ of $n_0 H$ over the product of the residue fields of the primes of $L$ above $v$ and consider on $B$ the restriction
$$
                         r_B=\prod_{w\mid v}
                      N_{\kappa_w/\kappa}(s_w|_B)^{e_v}.
                                                                    \tag{6}
$$
Impose zeros at all the $Q_j$ on each factor, including all the conjugates, with simple orders before taking products. Choose everything else general, avoiding the crossing points of $B$ and other specified points, and avoiding coincidences of the remaining geometric roots. All required open conditions on the restrictions hold for large fields by the same incidence estimates. Geometrically the factors before taking the powers (including the conjugate factors in the norms) are independent. This follows from separability of residue fields. Hence the zero divisor is supported at smooth points of $B$, with multiplicities $m_R$ all divisible by three and bounded by $[L:k]$ when there are no coincidences beyond those imposed. In this prescription $m_{Q_j}=[L:k]$.

Choose $s_0\in H^0(S,mH)$ restricting to $r_B$ on $B$ and vanishing at $P$. Make the normal derivative at every contact nonzero. At each $Q_j$ prescribe its value so that the leading coefficient of $b$ on the curve $s_0=0$ equals the prescribed normal direction modulo cubes. Indeed in local coordinates $x,b$ the equation is
$$
                   x^{m_R}A(x)+bD(x,b)=0,\qquad A(0)D(0,0)\ne0 .
$$
The coefficient of $x^{m_R}$ in $b$ is $-A(0)/D(0,0)$. Its cube class is independent of the parameter along the boundary since $3\mid m_R$. These prescriptions are possible by adding $b$ times sections of $mH-B$ with the required evaluations at the bounded list of marked points and $P$, and then taking general values at the remaining contacts. We need only avoid zero there, which is a proper linear condition for each geometric point. Uniform jet separation off the imposed points follows from high degree. All degree and genus bounds can be chosen uniformly for surfaces of the fixed complete intersection type by relative Serre vanishing on their bounded parameter families.

Use the pencil
$$
                        s_0+t b^2s_2=0,\qquad
                    s_2\in H^0(S,mH-2B),\quad s_2(P)=0 .            \tag{7}
$$
For sufficiently high degree and general choices, $D_2=(s_2=0)$ is smooth geometrically integral, transverse to $B$, and avoids the contacts. The ordinary basepoints off $B$ are transverse, including $P$. Each finite member is smooth along $B$ and has precisely the same contacts and leading normal coefficients. All finite singular members have a single ordinary node off the base locus, transverse in the pencil parameter. For the latter assertion vary $s_0$ by $b^2$ times sections of $mH-2B$ vanishing at $P$, and vary $s_2$ independently in the same space. This separates all required jets off $B$ exactly as in §2.1. Imposing two simultaneous singularities or a degenerate singularity costs at least two conditions before varying $t$. A singularity at $P$ also costs two. Transversality of the base locus implies transversality at the remaining ordinary nodes because the coefficient of $t$ is nonzero there. All conditions may be imposed over $\kappa$ for sufficiently large residue fields. The number of excluded singular values and the genus are bounded uniformly by the fixed degrees.

## 5. Exact invariant space for the constrained pencil

### 5.1. The finite total space

Over geometric characteristic zero let $\Sigma\subset S\times\mathbf A^1$ be the total space of (7). It is smooth by the basepoint conditions. Its projection to $S$ is an isomorphism over $S-(B\cup D_2)$. The restriction map identifies
$$
                   H^1(\Sigma,\mathbf F_3)=H^1(S-B,\mathbf F_3)
                                                                    \tag{8}
$$
as subspaces of the cohomology of this common open. Indeed all classes on the right extend over $\Sigma$. At each contact $R$ the pullback of $B$ has multiplicity $m_R$ along $\{R\}\times\mathbf A^1$, by the displayed local equation in §4.1. It has no other components. The residues of classes from $S-B$ vanish after this pullback, and purity gives extension. Conversely a class on the left can only have a new residue on $D_2$ in $S-B$. At the transverse basepoint $P$ the exceptional line in the finite pencil has valuation one on $D_2$. In the strict local neighborhood of $P$ a Kummer class ramified only on $D_2$ is a power of its parameter times an unramified unit modulo cubes. Its pullback therefore has that same residue on the exceptional line. It must be zero. The irreducibility of $D_2$ and purity prove the converse. The argument also works directly for étale first cohomology in the large residue characteristics under consideration.

The finite family is proper over $\mathbf A^1$ and has a section at $P$. The common invariant subspace of the ordinary finite vanishing transvections on the smooth fibre $C$ is the image of (8), injectively. In the complex topology the thimble argument used in §2.2 is even simpler here. Use a disc containing all critical values and the fibration over its outer collar. The total space is homotopy equivalent to the fibre with the vanishing thimbles attached, so $H^1$ is exactly the common annihilator of the vanishing loops. No singular fibre over infinity needs to be included in this computation. Under (8) the injection is the pullback to the punctured $C$ followed by its unique extension over the contacts. This description matters for the subsequent Frobenius and evaluation assertions.

### 5.2. Specialization and infinity

Lift $S,B$ by their original good model. To lift the pencil for the monodromy comparison, one can lift each residue section in (6) to an unramified extension, requiring it to vanish at the prescribed distinct unramified lifts on $B$. Keep the exponents $e_v$. Every other zero on $B$ is simple before the powers, with distinct reduction, so the contact multiplicities persist on the lifted pencil. Lifting $s_0,s_2$ and the equation through $P$ uses the same high-degree section surjections as in §4.1. The coefficient field here may be a local field. The characteristic-zero geometric computation can equally be made after descending the finite set of algebraic data to a finitely generated field and embedding into $\mathbf C$.

It is essential that the finite critical values not escape to infinity in this comparison. Here is the local check on the projective parameter line with coordinate $w=1/t$. Its equation near infinity is $w s_0+b^2s_2=0$. Away from $B$ the central member is already smooth. Along $B$ away from the contacts, $s_0$ is a unit. The local map to the $w$-line is a unit times $b^2$ if $s_2$ is a unit, or a unit times $b^2 y$ with $y$ an independent parameter at a crossing with $D_2$. In the first case differentiation in $b$ rules out nearby finite critical points, and in the second use differentiation in $y$. These arguments concern the closure of the finite critical locus, with $b=0$ excluded whenever $w\ne0$ in these charts.

At a contact of order $a=m_R$ the section $s_2$ is a unit. Dividing by it gives
$$
             wF(x,b)+b^2=0,\qquad F=x^a A(x)+bD(x,b)
$$
with $A,D$ units over the lifted strict local base. A finite critical point specializing there would satisfy $F_x=0$ and $wF_b+2b=0$. Thus $b\ne0$ and $2F=bF_b$, giving
$$
            b(D-bD_b)=-2x^a A .
$$
Consequently $b$ equals $x^a$ times a unit, but then $F_x$ is $x^{a-1}$ times a unit because $a$ is prime to the sufficiently large residue characteristic. This is impossible. The check also covers critical values over ramified extensions. It proves by properness that the finite critical locus has no specialization to infinity. It is finite étale over the local base by the ordinary finite-node calculation, with pairwise distinct critical values. Infinity itself is one additional fixed puncture of the base.

Now apply the frame-cover specialization argument of §2.2, including the puncture at infinity. This proves equality of the geometric monodromy groups over the lifted characteristic-zero field and the residue field, up to the compatible choice of frames. The ambient classes in $H^1(\overline{S-B},\mathbf F_3)$ specialize with the same dimension and inject into the fibre by the same map. For example one can see the compatibility on the punctured fibre by the localization sequences for the smooth lifted pair and the reference smooth fibre with disjoint marked sections, using smooth proper base change and the multiplication of residues by the contact orders. Equivalently the maps of the complements on those smooth loci induce compatible maps of the corresponding locally constant first-cohomology sheaves. The injection of the proper curve cohomology into that of its punctured curve identifies the extended classes uniquely.

This proves that the common fixed space of the indicated transvections in residue characteristic is exactly the embedded $H^1(\overline U_v,\mathbf F_3)$ via (5), (8). If we restrict to the special pencil (7), these maps are defined over the residue field. Applying §2.3 with this possibly larger space gives a smooth rational parameter whose fibre $C_v$ satisfies
$$
                    H^1(\overline C_v,\mathbf F_3)^F
                          =H^1(\overline U_v,\mathbf F_3)^F
                                                                    \tag{9}
$$
under this identification. No nondegeneracy assertion about the embedded subspace is used.

### 5.3. Evaluations on the curve

By the residue calculation every class in $H^1(U_v,\mathbf F_3)$ pulls back from $C_v\cap U_v$ to a class extending uniquely across $C_v$. Equation (9), the finite-field exact sequences and the identical constant kernel show that these extensions give every class in $H^1(C_v,\mathbf F_3)$. The evaluation of such an extension at $Q_j$ is $\operatorname{ev}_{Q_j,\nu_j}$. Indeed the local normal equation on $C_v$ is $b=x^{m_{Q_j}}u(x)$, where $u(0)$ is the prescribed leading normal coefficient, and $3\mid m_{Q_j}$. The power of $x$ disappears modulo cubes. The restriction at $\bar P$ is ordinary evaluation. Hence (4) gives exactly (3) for these curves.

## 6. Lifting with the genuine norm and the last specialization

We now use the actual possibly ramified field $L$. The local lifts of the pencil used to compare monodromy need not be equations on the eventual global curve.

At a fresh $v$ take sections $\widehat s_w$ of $n_0 H$ over each $\mathcal O_{L_w}$ lifting the residue choices in (6), with simple zeros on $B$ at the prescribed unramified lifts of the marked geometric points, made compatibly with conjugation. These conditions mean that the section vanishes on the base change of the reduced lifted marked subscheme. They are achievable by the surjectivity of evaluation at that bounded subscheme. Their product of local norms has exactly the restriction (6) on reduction. In fact the determinant of multiplication on $\mathcal O_{L_w}/\pi_v$ is the $e_v$-th power of the residue norm, by the filtration by its maximal ideal. On the characteristic-zero boundary the norm vanishes to order $[L:k]$ at each specified lifted $Q_j$ since all conjugate sections have the imposed simple zero there.

Lift the selected smooth member of (7) over $k_v$ as
$$
                      N_{L\otimes k_v/k_v}(\widehat s)+b\,u ,
                   \qquad u\in H^0(S,mH-B),                        \tag{10}
$$
using integral coefficients. The difference between the selected reduction and the reduced norm vanishes on the entire Cartier divisor $B$, so division by $b$ is legitimate there. The lifted $u$ can impose the exact equation through $P$ since $b(P)$ is a unit. By high degree the sections can be lifted with these conditions. At $\widehat Q_j$ the normal differential of (10) is a unit. The equation restricted to $B$ has a zero of order $m_{Q_j}=[L:k]$ with unit leading coefficient in a local parameter $x$. Consequently on the local curve $b=x^{m_{Q_j}}$ times a unit with prescribed leading cube class. Take $x$ of valuation $h$ in the specified unramified completion. This gives the admissible off-boundary points described in §4. It suffices that the local hypotheses guarantee the desired points in this particular disk. As it is open, two distinct choices can be taken if necessary.

Finally choose global $s\in H^0(S_L,n_0H)$ and $u\in H^0(S,mH-B)$ defining the curve by (10), with the global norm, sufficiently close to the chosen local sections. The condition at $P$ is solved by setting one evaluation coordinate of $u$ equal to $-N(s)(P)/b(P)$. This leaves affine coordinates for weak approximation. Over the algebraic closure the conjugate sections are independent because they are the factors of a restriction of scalars. Thus we may require in characteristic zero that their boundary zero sets are simple, pairwise disjoint, and avoid the crossings, despite the special congruences at the fresh places. These are nonempty open conditions. The global curve can be taken smooth and geometrically integral by varying $u$ off $B$ and at $P$, since the boundary restriction has only simple zeros and $mH$ is ample. The off-boundary local points with their open conditions persist under this approximation.

Every closed boundary point on this global curve has residue field containing $L$. Indeed exactly one of the conjugate sections vanishes at any specified geometric boundary point. Its stabilizer must therefore fix that factor, and the action on the factors is regular over $L/k$. The boundary is a finite étale subscheme of the curve after omitting finitely many primes, and the maps from its components to $\operatorname{Spec}L$ spread after the same kind of omission. Include the primes ramified in $L$ other than the designated fresh ones among the finitely many additional old places. At any remaining prime, if a local branch reduces to this finite boundary, its residue field contains the residue field induced from $L$. Since $L/k$ is unramified there, local Hensel lifting gives the required splitting over the branch field. All other reductions at remaining primes are in the ordinary good open. Therefore no new local obstruction arises outside the prescribed places and the finite additional set handled at $P$.

Apply §3 to this global curve. Its fresh reductions have (3) by §5.3, and all the required unramified lifts of the marked boundary residues lie in the prescribed local opens. The residual Eisenstein packets can be supported off the entire boundary. At the old and additional places use the split divisors near $P$. This completes the norm version of the specialization proof.

The stronger test (4) on the open is essential in this argument. Ramified ambient characters genuinely become unramified after restriction to a curve with the prescribed triple contact orders. The argument gives no automatic vanishing of their evaluations.

## 7. Geometric toric subgroup at all congruence levels

This calculation is independent of §§1–6. It uses the toric degeneration and grade-one and grade-two calculations of [prime_values.md, §§53, 56](prime_values.md). Write $D_n$ for the geometric monodromy on ordered axes through level $T/U^n$, and $\widetilde G_n$ for the extension by the geometric elementary cover of the corresponding good level open. Denote by $H_{z,n}\subset D_n$ and $\widetilde H_{z,n}\subset\widetilde G_n$ the radial decomposition images as there. The underlying toric direction is $z=\ell+E_1+E_2$ modulo three and we set $u=E_1-E_2$. The other orders of the labels follow by permutation.

**Claim.** For every $n\ge 2$ the kernel of the first-digit map on $H_{z,n}$ equals $[H_{z,n},H_{z,n}]$. In particular any combination of the abelianized meridians realized in $\widetilde H_{z,n}$ whose first digit vanishes is represented in $\widetilde G_n^{\rm ab}$ by an element of $\widetilde H_{z,n}\cap\ker(\widetilde G_n\to D_n)$. This applies to the tritangent combinations (92) in the cited note.

### 7.1. Upper bounds

Choose an isotropic $z'$ with $(z,z')=1$, $(u,z')=0$ in the residual lattice $M$, and put $W=\{z,z',u\}^\perp$. The toric filtration gives
$$
       z^\perp/\langle z\rangle \simeq \langle u\rangle\perp W,
        \quad \dim W=5 .
$$
Here the indicated first summand is the bubble line. To check this identification, the sixteen grade-two commutators computed in the cited §56.2 include $\bigwedge^2\{z,u\}^\perp$. They act on the quotient as the full skew algebra on $W$. A nondegenerate invariant line is fixed by all these skew operators, and the common kernel is precisely $\langle u\rangle$. The bubble line is nondegenerate by the anti-elliptic tail calculation there.

Write a geometric element of congruence order at least $m\ge2$ as $1+U^m A$ modulo $U^{m+1}$. Its image satisfies
$$
                        A^\dagger=(-1)^{m+1} A,\quad Az=0 .
$$
The first statement follows by expanding the isometry equation with $U^\dagger=-U$. For the other restrictions recall that the geometric actions on the toric line and the bubble line, and the determinant on the remaining rank-five quotient, are finite. Indeed each determinant belongs to $\mathbf Q(\zeta_3)^\times$ since the subquotients used here are preserved and have the rational Eisenstein action. It is an algebraic unit since the geometric action and its inverse preserve integral homology lattices. It would also suffice that these determinants be products of eigenvalues on integral homology. The units of the imaginary quadratic ring of Eisenstein integers form a finite group, with only the identity congruent to one modulo $U^2$. The sublattices and subquotients in question are saturated at three. In particular the toric line is fixed at these orders, and on the reduction of $z^\perp/\langle z\rangle$, $A$ kills $u$ and has trace zero on $W$.

Use $a\wedge b$ and $a\odot b$ for the skew and symmetric maps $x\mapsto a(b,x)\mp b(a,x)$, and $a^2$ for $x\mapsto a(a,x)$. The bounds are
$$
 \begin{aligned}
 m\ \mathrm{even}:\quad
  K&=\bigwedge^2 W \oplus z\wedge W \oplus\mathbf F_3(z\wedge u),\\
 m\ \mathrm{odd}:\quad
  S&=\operatorname{Sym}^2_0 W\oplus z\odot W
                       \oplus\mathbf F_3(z\odot u)\oplus\mathbf F_3 z^2 .
 \end{aligned}                                                     \tag{11}
$$
Indeed killing $z$ forces the tensor into the symmetric or alternating square of $z^\perp$, and the quotient description removes the terms mixing $W$ with $u$ and the $u^2$ coefficient. The subscript zero is ordinary trace zero. The dimensions are 16 and 21.

### 7.2. Brackets attaining the bounds

The grade-one space contains $u^2,(u+z)^2$ and $r_b^2$ for each line $b$ skew to $\ell$, with $r_b=b-E_3$, by §56.1 of the cited note. In particular $r_b\in W+\langle z\rangle$. Their images $p_b$ in $W$ have norm one and span, with connected graph of nonzero inner products. One verification uses $\ell=e_1$ in a plane model. The five exceptional lines $e_2,\ldots,e_6$ are mutually skew. The other skew-to-$\ell$ lines are the ten pair lines on these indices and the conic omitting $e_1$. Each pair line is skew to at least one of these exceptional lines. The conic is skew to the pair lines. Skew lines $b,c$ give $(r_b,r_c)=-1$. The vectors from the five exceptional lines and $h-e_3-e_4$ already span the six-dimensional space $W+\langle z\rangle$.

By §56.2 the full grade $K$ occurs at $m=2$ by commutators. For each even grade present, bracketing it with the grade-one space gives all of $S$. For the quotient on $W$, the brackets of $p_b^2$ with $\bigwedge^2 W$ span $\operatorname{Sym}^2_0W$. Indeed a self-adjoint map annihilating these brackets under the trace pairing commutes with all the $p_b^2$, by cyclicity and the perfect skew trace pairing. It preserves each line $\langle p_b\rangle$, hence is scalar by the connected spanning property and self-adjointness. Taking the annihilator proves the assertion. For the other terms, bracketing $r_b^2$ with $z\wedge w$ for $(r_b,w)\ne0$ gives a nonzero multiple of $z\odot r_b$. The brackets of $u^2$ and $(u+z)^2$ with $z\wedge u$ separately give nonzero multiples of $z\odot u$ and $z\odot (u+z)$. These supply $z^2$ as well.

Conversely the grade-one space bracketed with $S$ spans $K$. Brackets of $p_b^2$ with trace-zero self-adjoints give $p_b\wedge w$ for every $w\perp p_b$, using $p_b\odot w$. As the $p_b$ span and have norm one, these span $\bigwedge^2 W$. The brackets with $z\odot W$ give $z\wedge W$ by the same spanning property. Bracketing $u^2$ with $z\odot u$ gives $z\wedge u$.

For two congruence elements the leading coefficient of their commutator is the matrix commutator at the sum of the two orders. Thus each higher bound in (11) is attained by commutators inductively. Given an element trivial through the first digit, successively cancel these leading coefficients by commutators, stopping at level $n$. This proves the claim for $H_{z,n}$. Lifting each of these commutators from the decomposition group and subtracting their product does not affect the abelianized class in $\widetilde G_n$, proving the final assertion.

The same proof for the full ordered group is easier. At grade one its image consists of all self-adjoint matrices, at even grades it contains all skew matrices, and at odd grades at least three it contains all trace-zero self-adjoints by the same bracket argument. For any isotropic nonzero $z$ the values $Az$ for skew $A$ run through $z^\perp$. For the trace-zero self-adjoints they run through all of $M$, since any symmetric assignment on $z$ extends and its trace can be corrected by a nonisotropic square in $z^\perp$. These are geometric freedoms, independent of the separate question of realizing a required arithmetic Frobenius.

## 8. Higher toric readings, conditional on the reference controls

Use the notation of [prime_values.md, §§54–59](prime_values.md) and [e8-stop.md, §§2–3](e8-stop.md). Here $n\ge4$ is the next requested digit. Assume an ordinary Selmer cocycle $X_{n-1}$ with prescribed reduction
$$
                   X_2=\eta+U\xi,\qquad
                   \eta_g=gE_1-E_1 .
$$
Write $\chi$ for the nontrivial cyclotomic sign, $s=\chi^n$, and $M_s$ for the corresponding signed first module. The obstruction at digit $n$ is tested on the first space $S_s$. Let $F_s\subset S_s$ be the subspace inflated from the surface lines, basepoint labels and sign, with the independent full $S_3$ on the labels. Write $C_s$ for the first alternating Cassels–Tate form on $S_s$. The radical is precisely the first image of the two-layer Selmer group.

Use the version of the finite constant field $C_*$ and reference controls of §§54–55 of the cited note for level $n$. The symbol $C_*$ is unrelated to the pairing $C_s$. We assume these controls, including the simultaneous line and independent tangency controls, the isolated root meridians split on constants, and the isolated line controls with every allowed constant-field Frobenius. We also assume the geometric toric charts as in §§53 and 57 of that note. Let $\Gamma_c$ be the kernel on these constants and the labels, $\Gamma_n$ its further kernel on the frame through $U^n$, and $K_n$ the kernel on the full arithmetic specialization of $\widetilde G_n$ inside $\Gamma_c$. These kernels are normal, using the ordered tower with the unordered action as in §54.1. Write $V_n=\ker(\widetilde G_n\to D_n)$ and $v:\Gamma_n\to V_n$.

### 8.1. Joint image

The proof of (91) works without a change at level $n$:
$$
                   \Gamma_c\longrightarrow
                     \widetilde G_n\times M,\qquad
                   g\longmapsto(\bar g,\xi(g))
                \quad\text{is onto}.                               \tag{12}
$$
Indeed $\widetilde G_n$ is a finite three-group and the 84 root meridians still have order three, since the finite root monodromy already has order three integrally on the ordered cover and the elementary cover extends across the good normalized root divisors. They generate the abelianization by rationality of the ordered space and purity. Thus the isolated controls give the full image on $\widetilde G_n$. If $\xi$ modulo a subspace descends to this group, then in the frame of each simple remaining label $k_0$ its homomorphism has the isolated meridian values $e(r,E_{k_0})r$ modulo the same subspace. The crossing with the independent tangency has nonzero line order modulo three and zero actual reading in that frame. The tangency root is perpendicular to $E_{k_0}$. Thus the subspace contains each $\ell-E_{k_0}$ and is all of $M$.

More generally
$$
 X_{n-1}(K_n)=U T/U^{n-1} T.                                       \tag{13}
$$
On $K_n$ this is an additive homomorphism whose image fills the first indicated quotient by (12). Choose $\gamma\in\Gamma_c$ with first digit $I$. By conjugation the image is stable under $\rho_{n-1}(\gamma)-1$, which has leading digit $U I$. Iterating gives every successive leading quotient, proving (13). This argument uses the restriction to $K_n$, where the entire coefficient action is trivial. In particular, over any prescribed $v(g)$ on $\Gamma_n$ the other readings of $X_{n-1}(g)$ can be chosen arbitrarily in the indicated target.

### 8.2. Local tests

For each toric direction $z$ choose one geometric radial component and the framed lift $Z_z$ of its toric lattice generator through level $n-1$. Use as tests
$$
 g\in\Gamma_n,\qquad v(g)\in V_{z,n},\qquad
              X_{n-1}(g)\in \overline{T^0}_{n-1,z},                 \tag{14}
$$
where $V_{z,n}=\widetilde H_{z,n}\cap V_n$. The last condition is orthogonality to the toric lattice in the semistable filtration, with the implicit bottom inclusion from the vanishing of $\eta(g)$. For a fixed $z$ these readings allow all $\xi(g)\in z^\perp$. Indeed the semiabelian sublattice is saturated of codimension one over the Eisenstein ring with reduction $z^\perp$, and (13) permits arbitrary higher readings. They allow $X_{n-1}(g)=0$ for every $v(g)$ specified there.

By the tangential argument of §57 of the cited note, with the higher finite cover, a sufficiently large good split prime of such type admits a boundary residue and normal direction meeting (4), with the single residue of weight one. In using this assertion the normal coordinate is that of the **level cover**, whose ramification index on the original radial arc kills the unipotent operator modulo $U^n$. The split semistable test (86) gives local Kummer membership of $X_{n-1}$ along the indicated lifts. A first cocycle unramified except possibly for inertia $m z$ there meets the first Kummer condition exactly when its Frobenius reading is perpendicular to $z$.

The test space (14) is slightly smaller than necessary. No assertion is made that the old Frobenius reading at every scalar class can be prescribed independently of these finite conditions.

### 8.3. Detection for a derivative of an inflated class

Let $y\in F_s\cap\operatorname{rad}(C_s)$. Take a two-layer Selmer lift $Y_2=y+U\xi_y$ in the same coordinate convention, with $y$ a fixed inflated representative. Suppose that for some $a\in S_{s\chi}$,
$$
              (z,\xi_y(g)-a(g))=0
                       \quad\text{for every test (14)}.              \tag{15}
$$
Then $y$ is proportional to $\eta$ if $s=+$, and is zero if $s=-$. The condition is independent of the chosen lift, since changing two-layer Selmer lifts with the same literal first reduction changes the bottom class by an opposite first class.

Here is the proof. The homomorphism $\xi_y-a$ on $K_n$ kills the kernel of $X_{n-1}$ there since the $z$ span and $v=0$. Thus it is additive in the values of (13). It is invariant under conjugation by $\Gamma_c$ on $K_n$, as the top inflated class is zero on $\Gamma_c$ and the action on $K_n$ is trivial. The element $\gamma$ used in (13) shows that this additive map kills $U^2 T/U^{n-1}T$. Hence it equals $L\xi$ there for a linear endomorphism $L$ of $M$. For each $z$ the readings with $\xi\in z^\perp$ show $L^\dagger z\in\langle z\rangle$. Thus $L=cI$. For instance any rectangle of two distinct lines and two distinct missing labels gives a minimally dependent quadruple of toric directions. The two differences are independent and pair to zero with $H_X$, while each original vector pairs to one. The eigenvalues agree on each rectangle, and these connect the whole set. For $s=-$, conjugation by a negative sign element on $K_n$ now forces $c=0$, since the signs of $\xi_y-a$ and $\xi$ are different and $\xi$ fills $M$.

Put $x=y-c\eta$ when $s=+$ and $x=y$ otherwise. On $\Gamma_c$ the homomorphism
$$
                       b=\xi_y-a-c\xi
$$
descends to $\widetilde G_n^{\rm ab}$. By adding a top coboundary to $x$ and its corresponding bottom change $f(g)m$ to $b$ on this kernel, take $x$ zero on the independent $S_3$. This is possible since $H^1(S_3,M)=0$, as $M$ restricted to $S_3$ is the three-letter permutation module plus trivial modules. This adjustment has no effect on (15) on $\Gamma_n$ or on the vanishing of the $z$-readings on $V_{z,n}$ obtained by taking $X_{n-1}(g)=0$.

The isolated meridian controls imply $b(\tau_r)\in\langle r\rangle$. In fact over the ordered split control the inflated top classes vanish locally, and the bottom local Kummer condition has inertia only along the moving root. The frame correction $f(g)m$ has the same property. By conjugation the normalized meridian readings are $e b_\ell r$ for $r=\ell-E_i$, independent of $i$, and zero for pair roots because of the transposition reversing the root. Here $e$ is the common first-digit unit in (90). For an arithmetic permutation $g$ one has
$$
                 b_{g\ell}=s(g)b_\ell-(g r,x_g).                    \tag{16}
$$
Indeed on a normalized meridian the unnormalized conjugate is $s(g)\chi(g)\rho(g)b(\tau)-f_{g\tau g^{-1}}x_g$, and the meridian orientation contributes $\chi(g)$. Use orientations of the positive geometric loops in the common first-digit convention.

For each tritangent $\ell+m+n'=H_X$ take $z$ with underlying line $\ell$ and apply §7 to (92). The $z$-reading of this sum is zero. The sum of the three roots of each individual line is $-H_X$ and $(z,H_X)=1$. Consequently
$$
                         b_\ell+b_m+b_{n'}=0
                         \quad\text{for all tritangents}.
$$
By the elementary 27-line calculation of §58.2 of the cited note there is $D\in\operatorname{Pic}(\bar X)/3$ of degree zero with $b_\ell=(\ell,D)$. Thus $D\in M$. Formula (16) gives $(g r,x_g)=(g r,s(g)gD-D)$ for every line root. Those roots span $M$, so $x$ is a coboundary, as claimed.

In particular any nonzero linear functional on $F_s\cap\operatorname{rad}(C_s)$ which vanishes on $\eta$ in the plus case is realized by a **finite combination** of the tests $(z,\xi_y(g))$ with weights $d_j$ satisfying
$$
                   \sum_j d_j(z_j,a(g_j))=0
                                 \quad(a\in S_{s\chi}).             \tag{17}
$$
Choose the lifts of a basis linearly for this statement. It follows by ordinary duality in the finite-dimensional direct sum of that space and $S_{s\chi}$, applying (15) to the annihilator of the test span.

## 9. Prescribing a first-pairing row without a scalar twist

Here we remain on the reference arithmetic field for the construction of all cocycles. In passing to actual parameters we use the norm specialization of §§4–6 once. All of (12)–(14), the signed hypotheses, and the stated local toric charts are assumed. Keep $\chi\ne1$ and the independent full $S_3$ of labels. When $s=+$, the given class $\eta$ belongs to $F_s\cap\operatorname{rad}(C_s)$ because $X_2$ is a Selmer lift.

**Claim.** One can change the axis over one extension of degree prime to three, preserving its framed representation through $U^n$, the prescribed $X_{n-1}$ as a Selmer lift, and the reference meridian controls. On the changed axis the radical of the first pairing intersected with the inflated space $F_s$ consists of at most the line $\langle\eta\rangle$ for $s=+$, and is zero for $s=-$. The comparison concerns inflated classes, not arbitrary new first classes over the extension.

### 9.1. The list of types

Put $R_s=F_s\cap\operatorname{rad}(C_s)$. First choose finitely many types $(g_j,z_j)$ from (14) and finitely many columns $(d_j)_j$ as in (17) so that the functionals
$$
               y\longmapsto \sum_j d_j (z_j,\xi_y(g_j))
                                                                    \tag{18}
$$
on $R_s$ span its dual in the minus case and the annihilator of $\eta$ in the plus case. This follows from §8.3. For each such column we will construct a first class over $k$ with the indicated **total** inertia coefficients per type and impose its literal local Frobenius equation at every new prime. Simultaneously we will continue a basis of the old first group $S_s$ by balanced corrections, preserving its pairing with $F_s$. For these latter columns all $d_j=0$. The joint list is finite.

### 9.2. Regular sources

Use the regular sources and their off-diagonal reciprocity rule of [e8-stop.md, §3](e8-stop.md), with the field $L_0$ equal to the original residual splitting field including the sign and labels. Denote its Galois group by $G$. Importantly the larger cover data and the $X_{n-1}$ readings are prescribed as finite **reference data** for elements of $G_{L_0}$, not adjoined to $L_0$. Include the old first spaces and all fields used in (18). Use a finite protected set $\Sigma$ containing the old bad places, the places above three, and the ramification of all reference data. Enlarge it for the class group and private columns as in the cited proof. The private inertia adjustments to the references do not affect any of the prescribed data. After this, require common readings per type on a basis of the finite space of all first classes unramified outside $\Sigma$ too, using the actual adjusted references.

For each fresh split candidate $p$ of type $j$ this construction supplies a regular cocycle $B_p$ in $\mathbf F_3[G]$ whose coefficient at the identity has unit residue at the distinguished prime upstairs. Write
$$
             B_p(z_j)=\pi_j B_p,\qquad
                        \pi_j(e_g)=s(g)\rho(g)z_j .
$$
This first cocycle has residue $z_j$ at $p$, is unramified outside $\Sigma\cup\{p\}$, and has protected localization depending only on $j$. The corresponding **regular** localizations also depend only on the type. These statements are in local cohomology. They follow by choosing mutually orthogonal protected columns for the reference evaluations on the old scalar characters, using the class group and local duality to prescribe the conjugate regular residues, and applying Shapiro. For reference see also [affineswitch.tex, lines 1–201](../reductions/affineswitch.tex).

For a column $d$ satisfying (17), seek a global first cocycle of the form
$$
             W=W_0+\sum_p m_p B_p(z_{j(p)}),
                          \qquad \sum_{p\ {\rm of\ type}\ j}m_p=d_j.
                                                                    \tag{19}
$$
Here $W_0$ is unramified outside $\Sigma$ and chosen to give the old Kummer conditions at $\Sigma$. Such a correction exists. For example take one temporary assignment of the $m_p$ with these totals. At the fresh primes prescribe the indicated inertias modulo the old unramified conditions and impose all remaining old Kummer conditions. The full dual test in Poitou–Tate is exactly (17), by the tame-unramified local formula. Subtracting the regular sum from a resulting global class gives $W_0$ as claimed. Since the protected localization of the sum depends only on $d$, the same $W_0$ works for every assignment and every candidate selection using the same protected columns. For a balanced continuation of an old class take $W_0$ to be that class itself.

### 9.3. The local graph on a triple of primes

At the selected fresh primes the only additional first equation on (19) is
$$
                    (z_{j(p)},W(\operatorname{Fr}_p))=0 .           \tag{20}
$$
Indeed inertia is allowed in exactly the indicated line by the split toric test. Put $D_{pq}=(z_{j(p)},B_q(z_{j(q)})(\operatorname{Fr}_p))$. The diagonal is independent of the lift of Frobenius since the toric direction is isotropic.

For different types set the raw off-diagonal group-ring entries equal to zero. Between two distinct candidates of the same type the two scalar entries $D_{pq},D_{qp}$ can be prescribed **independently**. In fact the raw entries are $C_{pq}$ and $C_{pq}^{\#}$ with $g^\#=\chi(g)g^{-1}$, using the notation of the regular-source lemma. A coefficient of $g$ in $C_{pq}$ contributes
$$
               s(g)(z,\rho(g)z)\,(1,\chi(g)).
$$
For each of the two signs of $\chi(g)$ there is such a $g$ with nonzero pairing. Given any action on the surface lines of the desired sign, the independent permutations of labels allow the missing labels to agree or differ. Their respective pairing values are $\ell\cdot g\ell-2$ and $\ell\cdot g\ell-1$. They cannot both be zero. Since two is invertible, the two scalar readings are free. There is no scalar twist or extra scalar-sum condition in this use of the sources.

Select three primes of each type whose unknown diagonal values are equal to some $a_j$ and whose whole scalar block is
$$
          D_j=\mathbf 1(a_j\mathbf 1-w)^{\!t}+w u^t,\qquad
            u=(1,1,0)^t,\quad w=(0,1,0)^t,\quad\mathbf1=(1,1,1)^t .
                                                                    \tag{21}
$$
This prescription has the required diagonal. The choice despite the unknown diagonal uses the same finite-graph argument as in the regular-source lemma. Preassign the off-diagonals on sufficiently many candidates so every subset of density at least a third contains each of the three desired ordered off-diagonal patterns. For a fixed large subset there are quadratically many edge-disjoint triples by a greedy choice, so the independent random assignment fails with probability exponentially small in the square of the number of candidates. A union bound over the subsets and three patterns suffices. Keep a largest diagonal colour. All Chebotarev choices can first be made with the whole finite graph prescribed, using the disjoint generating inertias of the earlier regular sources.

For **any** column (19), let $b_j=(z_j,W_0(g_j))$, with the adjusted reference understood. The three local equations at this type are
$$
                        D_j m=-b_j\mathbf1,\qquad \mathbf1^t m=d_j.
$$
They always have a solution because they amount to
$$
           \mathbf1^t m=d_j,\qquad u^tm=0,\qquad w^t m=a_jd_j+b_j .
$$
These three coefficient rows are independent. Thus all columns (19), including every balanced continuation of an old class, can be realized on the very same primes with their required Frobenius equations. This construction did not assert an invertible response on the full fresh space. The spare degrees of freedom in (21) are used to prescribe the totals.

### 9.4. Realization on a new axis

Retain the active primes, those where at least one of the columns has nonzero inertia. At the others the original reference point on the parameter space is adequate. For each active prime use the component in (14) and the corresponding boundary residue and tangential evaluation of §8.2. Equations (14), (20) give the toric Kummer condition on $X_{n-1}$ and on **all** the columns. Include in the boundary norm field $L$ the splitting fields of the level, all fixed global cocycles being used, and all the regular sources in the selected triples. Its degree is bounded in terms of the prior finite data and number of selected primes, before choosing their norms. The ramification index at each active prime is divisible by three because at least one first cocycle has nonzero inertia on a residual-split prime. The first bullet of §1 for the residual packets follows from unramifiedness of $X_{n-1}$ and the exponent-three inertias of the first classes. For all sufficiently large inactive good primes the reference conditions hold, and the boundary norm removes any new bad boundary test elsewhere as in §6.

Use the construction of §§4–6. Take the global degree large and congruent to one modulo three, and prime to the order of every relevant fixed finite Galois group, including the signs and constants. We may take the final divisor irreducible by Hilbert irreducibility with the indicated local approximation. Indeed the incidence of a point and a member of the basepoint-free complete linear system $|dP|$ is a projective bundle over the geometrically integral curve. It is irreducible and generically of degree $d$ over the linear system. The Hilbert choice can also be made disjoint from fixed constant fields. At each active prime there is exactly one ordinary unramified branch of degree one with the specified toric condition. The other branches there have ramification indices divisible by three and good reduction. Use complete splitting sufficiently close to the reference point at the original controls, so the isolated-meridian and crossing conditions persist. The underlying extension field still has nontrivial sign and the prescribed residual group.

All inflated classes in $F_s$ remain first Selmer. At the fresh primes their cocycles are zero. At new boundary reductions the norm field splits, and at the remaining good places they are unramified. Conversely an inflated class which is first Selmer on the new axis satisfies the old conditions at all old exceptional primes by the split approximation, and automatically at all other originally good primes. Thus the inflated first space identifies with $F_s$.

### 9.5. Verification of the new first pairing

Let $k'$ be the new field and use the framing to identify the coefficients of length at most $n$. At each old exceptional place we may retain the full local Kummer subgroups through this length. For clarity, on any fixed local field at an interior parameter, rational points of the fibres of a smooth family extend to local analytic sections by the implicit function theorem. A fixed finite isogeny in characteristic zero has locally constant connecting class along such sections in a fixed level frame. One way to see this is by lifting a division point over a finite Galois extension by the implicit function theorem, using étaleness, and observing that its finite Galois differences stay unchanged. This gives inclusion of each of the finitely many original Kummer classes. Conversely the rational points in nearby fibres stay near the original fibre's rational points by properness and local compactness. Étale lifting in a neighborhood of each such point and compactness then give the reverse inclusion. This argument also applies above three.

Write $C'_s$ for the first alternating pairing over $k'$ with the new local conditions. For $y\in R_s$ and any column $W$ of (19) the global two-layer cocycle $Y_2$ may be restricted to $k'$. It still lifts $y$ and is Kummer at every place apart from the selected toric branches. Indeed at the finitely many protected places we use the preceding paragraph. At a new unanticipated bad place the entire data split by the norm prescription. At the remaining good places use unramifiedness. At the toric branch over $p$ the first class $y$ is literally zero and we can use zero for its local lift. The discrepancy is unramified with bottom reading $\xi_y(g_{j(p)})$. The local invariant formula of [e8-stop.md, §2](e8-stop.md) gives, with the same unit $e'\in\mathbf F_3^\times$ in all the prescribed orientations,
$$
                  C'_s(y,W)=e'\sum_j d_j(z_j,\xi_y(g_j)).
                                                                    \tag{22}
$$

For a balanced column with $W_0\in S_s$ one has the stronger identity
$$
                 C'_s(y,W)=[k':k]C_s(y,W_0)
                             \qquad(y\in F_s).                      \tag{23}
$$
In particular this comparison does **not** require a global two-layer cocycle lifting $y$. Here is the cochain check.

Choose a set-theoretic two-layer lift $\widetilde y$ of its normalized inflated cocycle by a section sending zero to zero, and set $O=d\widetilde y$ with values in $M_{s\chi}$. This two-cocycle factors through the finite group $J=\operatorname{Gal}(k(T/U^2,L_0)/k)$, where $k(T/U^2,L_0)$ denotes the compositum of the level splitting field and $L_0$. Its restriction to the kernel of $J\to G$ vanishes literally. Put $E=\mathbf F_3[G]$ and let $\pi_j^\vee:M_{s\chi}\to E^\vee(1)$ be the Cartier dual of the projection in §9.2. The $J$-module $E^\vee(1)$ is coinduced from the trivial module over this kernel, since $L_0$ contains the sign field. By Shapiro,
$$
                    \pi_j^\vee O=d H_j
$$
for a normalized one-cochain $H_j$ on **this finite group**. Indeed restriction followed by evaluating the identity coefficient is the Shapiro map, and the restricted cocycle is zero.

Write $B^{(j)}=\sum_{p\ {\rm of\ type}\ j} m_p B_p$. Take a global primitive $h$ of $\langle O\smile W_0\rangle$ over $k$, which exists by cohomological dimension at three. A primitive for the pairing with $W$ over $k'$ is the restriction of
$$
                     h+\sum_j \langle H_j\smile B^{(j)}\rangle .
$$
For each new local lift $Y_{2,w}$ with literal reduction $y$, put $D_w=\widetilde y-Y_{2,w}$, so that $dD_w=O$. After subtracting the local discrepancy terms, the additional terms beyond $h-\langle D_w\smile W_0\rangle$ are local cups of one-cocycles
$$
           \sum_j \left\langle
                      (H_j-\pi_j^\vee D_w)\smile B^{(j)}
                   \right\rangle .
$$
They have zero invariants. At protected places each $B^{(j)}$ is locally a coboundary by the balanced totals and the equality of the regular protected classes. At designated fresh primes, $J$ splits and $y$ is literally zero, so we can take $D_w=0$ and all $H_j$ vanish. This holds also on their good filler branches. At unanticipated bad branches the regular sources split, while at all remaining good places the indicated cocycles may be taken unramified.

The baseline terms are precisely the restrictions of the original local terms for $C_s(y,W_0)$. Indeed one can choose restrictions of the original local lifts at the protected places, zero lifts at fresh and new split places, and restrictions of unramified lifts at other good places. At new split places $y$ is zero on the new decomposition group, and one can include in the norm field the old finite global coefficients and cochains needed here. More explicitly, at a previously good place where the new cocycle $y$ vanishes, a restricted old unramified lift may differ from a zero lift by an unramified bottom cocycle. Its cup with $W_0$ has zero invariant, since $W_0$ is unramified there too. Thus no extension of the norm field by arbitrary local lifts is needed. Summing the invariants and using restriction of local Brauer classes gives (23).

If $y\in F_s$ is radical on the new axis, (23) applied to the balanced continuations of a basis of the original $S_s$ forces $y\in R_s$. Formula (22) and the choice of the other columns then force $y=0$ in the minus case and $y\in\langle\eta\rangle$ in the plus case. The latter line is still radical because the prescribed $X_2$ was retained. This proves the claim of §9.

## 10. Passage from $n-1$ to $n$ digits

Here is a consequence under the cited geometric and initial inputs. Assume that the first marked class $\eta$ is nonzero in cohomology. A zero class has compatible zero lifts on the original axis after adjusting by a coboundary. Work with $n\ge4$ and an axis with the hypotheses of §8. We allow finite extensions of degree prime to three, always retaining the initial finite controls. The conclusion concerns **any preassigned finite depth**, with the axis and field allowed to change.

### 10.1. Killing the obstruction against the inflated group

Apply §9 for $s=\chi^n$. Use the resulting field and axis as reference in the rest of this section. The first pairing now has
$$
      F_s\cap\operatorname{rad}C_s\ \subset\
      \begin{cases}\langle\eta\rangle,&s=+,\\0,&s=-.\end{cases}      \tag{24}
$$
We have retained $X_{n-1}$, the controls in §8 and all shallower frames. Write $q_n(y)$ for the obstruction pairing of $X_{n-1}$ with $y\in S_s$ for the sequence
$$
     0\longrightarrow M_{s\chi}
      \xrightarrow{\,U^{n-1}\,} T/U^n T
      \longrightarrow T/U^{n-1}T\longrightarrow0 .
$$
The right term is the $U^{n-1}$ kernel on $A^s$. Its Kummer class maps to $x\in\Sha(A^s)[U^{n-1}]$, and $q_n(y)$ is, up to consistent sign, the alternating polarized Cassels–Tate evaluation of $x$ against the image of $y$ in $\Sha(A^s)[U]$. This follows also by functoriality of the finite Selmer pairing and the Kummer diagrams. The same pairing with the bottom inclusion $U^{n-2}W$ for $W\in S_s$ is $C_s(W,y)$ up to a fixed unit, since the pullback along the bottom inclusion is precisely the two-layer sequence on $T_s$. We use the pairing and duality conventions of [e8-stop.md, §2](e8-stop.md) and [opposite_selmer.md, §1](opposite_selmer.md).

For even $n$ the image of $\eta$ is $U^{n-2}x$. This is a **scalar integral** multiple of $x$ since $U^2=-3$, whence $q_n(\eta)=0$ by alternation. It follows from (24) and the linear algebra of the alternating first form that there exists $W\in S_s$ such that replacing
$$
                  X_{n-1}\ \longmapsto\ X_{n-1}+U^{n-2} W
                                                                    \tag{25}
$$
makes $q_n$ vanish on all of $F_s$. Explicitly the image of $S_s\to F_s^\vee$ by $C_s$ is the annihilator of $F_s\cap\operatorname{rad}C_s$. This preserves the literal $X_2$ and the first controls. It can change the chosen last digit of the previous lift. From now on use the adjusted $X_{n-1}$ in every test (14).

In particular the ordinary obstruction in $H^2(k,M_{s\chi})$ is zero. Indeed it is locally zero, and every everywhere locally trivial dual class vanishes on the residual kernel by Chebotarev, so is inflated. Its strict duality pairing with the obstruction is the same $q_n$ by the cochain formula. Nondegeneracy therefore gives the assertion. The argument is identical to the one preceding (81) in [prime_values.md, §50](prime_values.md).

### 10.2. Detecting all remaining old obstructions

On $S_s$ consider the readings $(z,y(g))$ for (14). Their common kernel lies in the sum of $F_s$ and the first torsion Kummers. We include the sign check, which differs between even and odd $n$.

For $y$ in the kernel, (13) and the argument of §8.3 show $y=c\xi$ on $K_n$. Indeed $y$ factors additively through the restriction of $X_{n-1}$, conjugation by the element with first digit $I$ kills its dependence on $U^2T$, and all $z$ are eigenvectors of the adjoint of the resulting endomorphism. Here $c=0$ if $s=+$ by the opposite signs of $y$ and $\xi$. On $\Gamma_c$ the homomorphism $y-c\xi$ descends to $\widetilde G_n^{\rm ab}$. Its meridian values are
$$
   \begin{cases}
     e\bigl(c_a-c(r,E_1)\bigr) r,&r=a-E_i,\\
                     -ec(r,E_1) r,&r=E_i-E_j,
   \end{cases}
      \qquad c_{ga}=s(g)\chi(g)c_a .
$$
As in [prime_values.md, §58.1](prime_values.md), the $y$-readings at the isolated controls are in the corresponding root line by the Kummer condition. The normalized pair reading vanishes by permutation symmetry, and transporting the line reading divides by the cyclotomic orientation. The stated law follows. For every $v\in V_{z,n}$ one may take $X_{n-1}(g)=0$ in (14). Thus the $z$-reading of $y-c\xi$ at the tritangent sum (92) vanishes by §7. The calculation of the cited §58.2 gives
$$
          c_\ell+c_m+c_{n'}=c,\qquad
          c_a=a\cdot D,\qquad H_X\cdot D=c .
$$
Uniqueness gives $gD=s(g)\chi(g)D$. If $c\ne0$ we would have $s=-$, so $D/c$ would be a fixed degree-one centre, contrary to the assumption on $\eta$. Therefore $c=0$ and $D\in M_{s\chi}^{G_k}$ in signed coordinates. Its first torsion Kummer has values $f(g)D$ on the residual kernel, so subtracting this Kummer kills the entire restriction to $\Gamma_c$ by the meridian generation. The additional constant-field inflations are excluded just as in the cited §58.3 by the isolated line controls for every allowed constant-field Frobenius. These Frobenius elements have trivial sign, so the same proof applies to both $s$. The resulting inflation belongs to $F_s$.

Thus $q_n$ vanishes on the common kernel by (25) and the vanishing of the pairing against rational Kummers.

### 10.3. The two rounds at the required precision

Apply the following extension of [prime_values.md, §59](prime_values.md). Choose a finite list of tests in §10.2 cutting out the common kernel. Realize each by Chebotarev at a distinct large fresh prime $p$, with the full finite data in the test, the first Selmer classes, and the embedding fixing the specified Frobenius. Allow bottom inertia in $\langle z_p\rangle$ there in addition to the old unramified condition. At all other primes retain the old conditions. There is a cocycle $X_n^0$ above $X_{n-1}$ meeting these relaxed conditions, by the ordinary lift of §10.1 and Poitou–Tate for the bottom correction. In detail, subtract local Kummer lifts from an ordinary lift, obtaining bottom classes modulo the local bottom Kummer condition. Local lifts and the bottom preimage property follow from the two composable Kummer diagrams. The Poitou–Tate dual condition on the finite space $S_s$ is exactly the indicated common kernel, by the split tame local formula, and the corresponding functional is $q_n$. Its vanishing was proved in §10.2. The correction therefore exists, and a lifted coboundary gives literal equality on reduction.

At first primes of nonzero bottom inertia the toric Frobenius equation through $U^{n-1}$ already holds by (14). The last equation can be met by adding $U^{n-1}W'$ for a cocycle in $M_{s\chi}$ unramified there with
$$
                     (z_p,W'(\operatorname{Fr}_p))=d_p              \tag{26}
$$
for some $d_p$. Indeed the semiabelian quotient is cut out by one primitive Eisenstein linear functional whose reduction is the functional of $z_p$. Changing a bottom coordinate changes the last equation by this reduction. A change of Frobenius lift by the permitted inertia does not affect the equation, because $z_p$ is isotropic. Omit the first primes of zero inertia, where ordinary good reduction suffices.

There is such a $W'$ satisfying the old local Kummer condition outside these primes and a second set of fresh primes at which first inertia along $z_q$ is allowed. For the latter use the tests
$$
       g\in K_n,\qquad
       X_{n-1}(g)\in\overline{T^0}_{n-1,z_q},\qquad
       \xi(g)\in z_q^\perp\setminus\langle z_q\rangle .              \tag{27}
$$
Before introducing the second primes the dual local system at the first primes permits arbitrary unramified values and inertia along $z_p$, by the homogeneous part of (26). Any resulting dual cocycle $y$ ramified at a first prime is detected by some (27). In fact choose inertia $t$ there with $y(t)\ne0$, take a direction $z_q$ pairing nontrivially with $y(t)$, and take $g$ as in (27) by (13). Both $g$ and $gt$ satisfy (27) since the previous data are unramified at the first primes. Their $z_q$-readings of $y$ differ. Choose finitely many such tests cutting the new finite dual space down to classes unramified at the first primes, and realize them by Chebotarev avoiding the exceptional places of $X_n^0$. The remaining dual classes pair trivially with the target in (26), since it can be represented by unramified classes. This proves the claim by Poitou–Tate.

Put $X_n=X_n^0+U^{n-1} W'$. The prescribed toric conditions hold at the active first primes. At the active second primes one is free to change the toric component by a deck element
$$
                     1+U^{n-2}A\pmod {U^{n-1}} .
$$
Its effect on the primitive toric equation at $X_n(\operatorname{Fr}_q)=U\widehat\xi+O(U^2)$ is zero through $U^{n-1}$ and, at the last digit, a fixed unit times $(\xi(g),Az_q)$. This follows by transporting the equation by the inverse deck matrix, expanding through $U^n$, and using $A^\dagger=(-1)^{n-1}A$ on the residue. Multiplying the equation by a unit leaves its zero set unchanged. The possible $Az_q$ contain $z_q^\perp$ by §7, so (27) gives complete freedom in this last scalar. Every translate is available for the tangential test since $v(g)=0$. The toric inertia condition is unaffected. At any second prime with zero final inertia keep good reduction.

Use §§4–6 once more, now for the field splitting the level and the affine cocycle $X_n$. At every active fresh prime its ramification index is three, since the level is split and the only nonzero inertia is a bottom vector. Its degree is bounded before the choice of primes by the finite affine group size. The prescribed toric branches meet the full length-$n$ Kummer condition. At the other branches at these primes the ramification indices divisible by three kill the bottom inertia. The remaining local checks are the same as in §9.4. The restriction of $X_n$ is therefore a length-$n$ marked Selmer lift on the resulting axis.

### 10.4. Quantifiers

Under the inputs of [prime_values.md, §§53–60](prime_values.md), take an arbitrary finite $N\ge4$. Include the finite constants and tame charts through every level $m\le N$ in the initial field of constants, and the corresponding finite list of controls in the initial construction. The construction through three digits starts the induction. At each change use split neighborhoods at the original controls sufficiently small for their finite specializations through the desired depth, and degree prime to the orders of the fixed constant and residual groups. The meridian generation and the independent crossing test in (12) then apply anew. For subsequent steps only $X_2$ and those controls are fixed, so (25) does not interfere. This gives a field of degree prime to three, an ordinary axis and a marked Selmer lift through $U^N$. In particular the argument does not require an a priori bound on the new unramified first Selmer spaces.

The conclusion has the quantifiers $\forall N\ \exists(k_N,\text{axis}_N,X_N)$. The first radical property (24) is only on the **inflated** part and only after the intermediate change. The full first spaces and local conditions can change again. Even finiteness of every individual three-primary Tate–Shafarevich group supplies no uniform exponent on this sequence. This proof does not supply a terminating procedure for the original cubic-surface question.
