> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Deciding one affine cubic over the rationals, conditional reduction to smooth surfaces

Research note, 21 December 2026. The input is one polynomial $f\in\mathbf Q[x_1,\ldots,x_m]$ of total degree at most three, with any finite number of variables. The question is existence of a zero in $\mathbf Q^m$. Simultaneous equations and integer zeros are different problems.

## 1. Precise implication

Use the following two hypotheses.

* **E3.** For every elliptic curve over $\mathbf Q$, the $3$-primary part of its Tate–Shafarevich group is finite.
* **W.** Every smooth cubic surface over $\mathbf Q$ with a point over each completion and full $W(E_6)$ Galois action on its 27 lines has a rational point. It even suffices to assume this when the line field is linearly disjoint from a prescribed fixed finite extension of $\mathbf Q$, for instance $\mathbf Q(\zeta_3)$.

**Under E3 and W an algorithm for rational points on smooth cubic surfaces over $\mathbf Q$ decides the affine problem.** Under the unqualified W it is enough to decide the remaining smooth surfaces without full line group. Under the weaker W include the full-group surfaces excluded by its disjointness proviso. Conversely the affine problem includes deciding rational points on smooth cubic surfaces by dehomogenizing, since any one rational point on a smooth cubic surface gives Zariski density. Thus under the stated hypotheses smooth surfaces constitute the remaining decision problem.

In particular, if one proves W and proves sufficiency of the Brauer–Manin obstruction on the remaining smooth cubic surfaces, this gives a decision procedure. An oracle for smooth surfaces by itself, without W or a replacement for the higher-dimensional implication, does not justify the slicing argument. The note makes no assertion that the hypotheses have both been proved.

Here is the classification used after the reductions of §2. Write $n$ for the number of variables of the homogeneous cubic, so $X\subset\mathbf P^{n-1}$ has dimension $n-2$. All singular dimensions are geometric, with reduced support. Put $c=n-2-\dim\operatorname{Sing}X$, taking $c=\infty$ in the smooth case. The table assumes geometric integrality and no cone directions.

| Case | Decision argument |
|---|---|
| $n\le2$ | No such geometrically integral cubic occurs. |
| $n=3$ | Singular plane cubics are rational here. For smooth plane cubics use E3, including the excluded points at infinity. |
| $n=4$, singular | Hasse principle, unconditionally. |
| $n=4$, smooth | Surface problem. Full line group is covered by W, with the disjointness proviso if used. |
| $n=5$, singular | Positive-dimensional singular set forces a point. The only isolated counts needing arithmetic are $3,6,9$. Use the Hasse principle for $3,6$ and a Brauer–Manin test on the blowup for $9$. |
| $n\ge6$, $c\le2$ | A rational point exists. |
| $n\ge6$, $c=3$ | Hasse principle by the linear-divisor argument in [codimension-three-hasse.md](codimension-three-hasse.md), summarized in §6 below. |
| $n\ge5$, $c\ge4$ | Hasse principle assuming W. This includes every smooth case in that range. |

Thus the nine-node threefold is kept separate from a plain local-solubility test. No high-dimensional zero-cycle-to-point conjecture is used.

## 2. Removing the hyperplane at infinity correctly

Deal directly with a constant and factor a nonconstant input over $\mathbf Q$. Test the nonconstant factors separately. Linear factors are immediate. For a quadratic use ordinary elimination of its radical and completion of the square. A nonzero linear term on the radical solves the equation. Otherwise one tests representation of a rational number by a nonsingular form. Zero is represented by the zero vector. For a nonzero target, use isotropy of the homogenized quadratic form and the Hasse–Minkowski algorithm. An isotropic vector at infinity suffices if the original form is already isotropic, since a hyperbolic plane represents every scalar. One-variable cases can also be decided by rational factorization.

Homogenize an irreducible cubic to $F$ with the omitted linear form $L$, originally the homogenizing coordinate. The problem is now a nonzero vector with
$$
                          F(v)=0,\qquad L(v)\ne0.
$$
If $F$ is geometrically reducible its three linear factors are conjugate. A rational zero lies in the intersection of the three kernels, and conversely. Solve the rational linear equations obtained by expanding one factor over a number field, including the test that $L$ is nonzero somewhere on the resulting vector space. These steps and all subsequent dimension, smoothness and factorization tests are effective by polynomial arithmetic over number fields and elimination.

Write $F(v)=B(v,v,v)$ for its polarization and compute
$$
           R=\{z:B(z,V,V)=0\}
$$
by rational linear algebra. This is exactly the vector space of cone directions, unchanged by extending scalars. If $L$ is nonzero on $R$ we are done. Otherwise descend **both** $F$ and $L$ to $V/R$; the affine question is equivalent on this quotient. Counting original variables before doing this would be wrong, since a rational cone vertex can lie entirely at infinity.

For dimension at least two, [Kollár, Theorem 2](https://arxiv.org/pdf/math/0005146#page=1) applies over $\mathbf Q$ and over each completion. A point on a geometrically integral cubic which is not a cone gives unirationality and a smooth point. All these fields are infinite, so points are then Zariski dense. In particular any projective rational point implies one off $L=0$, and local points can be taken off any prescribed proper closed subset. In dimension one use §3 instead.

## 3. The curve case and the boundary

A geometrically integral singular plane cubic has exactly one geometric singular point. Two would force the line joining them into the cubic. The singular point is rational by uniqueness, has multiplicity two, and projection from it gives rational points in every nonempty open by residual intersection.

Let $C$ now be a smooth plane cubic with Jacobian $E$. Let $\xi\in H^1(\mathbf Q,E[3])$ be the torsor of flexes, defined geometrically by $3P\sim\mathcal O_C(1)$. Its image in $H^1(\mathbf Q,E)$ is the class of $C$, up to harmless sign. These data can be computed without knowing a rational point: find the nine flexes over a splitting field, take one as geometric origin, and compute the Galois action on their differences. Equivalently use the usual Jacobian and the map $P\mapsto [3P-\mathcal O_C(1)]$. One can even find equations for the descended elliptic curve by enumerating rational Weierstrass equations and geometric isomorphisms from the pointed curve, checking that the transported Galois descent acts by translations on the curve and by the prescribed rational action on differences. Existence follows from the Jacobian. Cohomology comparisons of the finite cocycles can be made on a common finite Galois splitting field.

For $r=1,2,\ldots$, compute
$$
     I_r=\operatorname{im}\big(\operatorname{Sel}_{3^r}E
                    \xrightarrow{[3^{r-1}]}\operatorname{Sel}_3 E\big).
$$
This is finite effective descent, see [Poonen, Theorem 2 and its proof](https://math.mit.edu/~poonen/f01/weakmw.pdf#page=7). The image always contains the Kummer image $K_3$ of $E(\mathbf Q)/3E(\mathbf Q)$. Modulo $K_3$ the map is multiplication by $3^{r-1}$ from $\Sha(E)[3^r]$ into $\Sha(E)[3]$, by naturality of the Kummer sequences. Hence E3 gives $I_r=K_3$ for all large $r$, without a prior bound on $r$.

Search simultaneously for a rational point of $C$ and for $r$ with $\xi\notin I_r$. The latter certifies insolubility. One search terminates exactly because $C$ has a point if and only if $\xi\in K_3$. No local-solubility prerequisite is needed for this procedure.

If the point found is at infinity, use it as origin. Compute the finite rational torsion group of $E$ by a bound from reduction at two distinct good primes and the division polynomials. For example the product of the two reduced group orders is a multiple of the torsion order by prime-to-residue-characteristic injectivity. Search simultaneously for an affine point and for $r$ with $I_r$ equal to the Kummer image of the torsion subgroup. Equality forces rank zero by Mordell–Weil, since free generators contribute independent classes modulo three. In rank zero equality eventually occurs by E3, and the explicitly known torsion list decides whether any point is affine. Positive rank gives infinitely many points and only finitely many are on the line at infinity. This handles the case where projective solubility alone would give the wrong answer.

## 4. Local tests, singular surfaces and singular threefolds

In any projective Hasse-principle case one can simply enumerate rational zeros and in parallel enumerate primes and powers $p^r$ at which no primitive zero exists modulo $p^r$, after clearing denominators. The latter is a complete negative search at finite places by compactness of the primitive vectors in $\mathbf Z_p^n$. Every real homogeneous cubic in at least two variables has a real projective zero, by continuity and oddness on the sphere. The complex place would of course present no obstruction. These searches require no effective threshold for good primes.

**Four variables.** For a singular cubic surface without a rational point, [Browning, Lemma 3](https://arxiv.org/pdf/0808.0125#page=6) leaves precisely three conjugate double points. [Colliot-Thélène–Salberger, introductory theorem](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf#page=1) gives a rational point in this case if there are points at every completion, a contradiction.

**Five variables.** [Browning, Lemma 4 and the paragraph following it](https://arxiv.org/pdf/0808.0125#page=8) reduce an insoluble singular cubic threefold to $3,6$ or $9$ isolated double points. No positive-dimensional singular locus remains. For three points the preceding theorem applies if the three are conjugate, and otherwise there is a rational singular point. For six points, [Coray–Lewis–Shepherd-Barron–Swinnerton-Dyer, Lemma 3.4, Corollaries 3.5 and 3.7 and Lemma 3.8](https://api.pageplace.de/preview/DT0400.9783110285581_A19815788/preview-9783110285581_A19815788.pdf#page=89) cover both general position and special position. In general position the smooth cubic surface underlying their conic bundle has a double-six and satisfies the Hasse principle. Existence of points on the threefold and on this surface is equivalent by Corollary 3.5. In particular this step need not assume ordinariness just from the word “double”.

For exactly nine singular points, if one is rational we are done. Otherwise [Shepherd-Barron, Lemma 3.1 and Proposition 3.2](https://arxiv.org/pdf/1210.5178#page=4) give the nine-node geometry, with nine planes arranged in a grid. Blow up the reduced finite node scheme to obtain the smooth projective $\widetilde X$. This is an effective construction. A rational point on $X$ gives one on the blowup by §2, and conversely by the morphism. The same holds at the completions. By [Shepherd-Barron, Theorem 4.5 and Proposition 4.7](https://arxiv.org/pdf/1210.5178#page=8) nonemptiness of the Brauer–Manin set on the blowup suffices for a rational point on $X$. Together with the equivalence just proved, this is a complete criterion on the smooth projective model. One need not infer a Hasse principle for nine nodes.

For any smooth projective geometrically integral model on which Brauer–Manin suffices, run the two searches of [Poonen, §8.2.6, pp. 235–236](https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=249). One searches for rational points and the other for a finite obstructing family of Azumaya algebras. Properness gives compactness of the adelic space and hence a finite witness whenever the Brauer–Manin set is empty. This argument needs no precomputed list of generators for the whole Brauer group.

## 5. Local-solubility-preserving sections

Work with $X\subset\mathbf P^N$ nonconical geometrically integral, $N=n-1\ge4$, and $c\ge3$. First there is a pencil over $\mathbf Q$ **all** of whose geometric members cut $X$ integrally. A nonintegral section would be singular along a locus of dimension at least $N-3$, either from two components meeting or from a multiple component. Since $\dim\operatorname{Sing}X\le N-4$, the offending hyperplane must be tangent on a locus of dimension at least $N-3$ in $X^{\rm sm}$. The Gauss map has source dimension $N-1$, so these hyperplanes have closure of dimension at most two. A general rational line in the dual $\mathbf P^N$ avoids that closure. Take its axis not contained in $X$.

The general member is geometrically integral by Bertini and its singular set is the intersection with $\operatorname{Sing} X$. General members also remain nonconical. A vertex $v$ in such a section must belong to $\operatorname{Sing}X$ and its polar quadric $B(v,-,-)$ must vanish identically on the hyperplane. Each such polar is nonzero by nonconicality and has at most two hyperplane factors. Thus the vertex incidence has image dimension at most $\dim\operatorname{Sing}X$. All these conditions and any further nonempty Zariski-open requirement can be imposed on the general member of the pencil.

After excluding finitely many primes, every member of the pencil in every residue characteristic remains geometrically integral. Indeed work in coefficient charts of the bundle of hyperplanes over the parameter $\mathbf P^1$. The zero form and the forms with a linear factor constitute a closed condition by projective multiplication of linear and quadratic forms. Project its inverse image to the prime spectrum. Properness of the parameter line gives a closed set missing the generic point. After also excluding small primes, uniform Lang–Weil for fixed dimension and degree, subtracting the lower-dimensional singular locus of bounded degree, supplies a smooth finite-field point on **every** member. Hensel lifting applies for every local parameter reducing to that member.

At every remaining place, including all exceptional small primes, bad primes and infinity, suppose $X$ has a local point. The rational map to the pencil line is dominant and generically submersive in characteristic zero. By §2 choose a smooth local point off the axis where it is submersive. The local implicit function theorem gives a nonempty open of parameters with smooth local points on the section. Weak approximation supplies a rational parameter in these finitely many opens and in the prescribed Zariski open. No weak approximation on $X$ is needed. For several steps a prescribed open of final sections pulls back to an open of flags, whose projection to each earlier stage is open because the flag projections are smooth. Thus iterating this argument yields a rational everywhere locally soluble section in that final open.

## 6. High-dimensional singularities

For $n\ge6$ and $c\le2$, take a general rational five-variable section. Its geometric singular locus has dimension at least one, by dimension of intersections with the initial singular locus. Browning's Lemma 4 gives a rational point.

For $n\ge6$ and $c=3$ assume everywhere local solubility. Section 5 yields a general rational five-variable section with nonempty finite singular locus and local points everywhere. If the ambient cubic has no rational point then neither does this section, and §4 leaves only nine nodes. The following is the key extra step; the detailed proof is in [codimension-three-hasse.md](codimension-three-hasse.md).

* In a general vector five-space $H$ a plane $P$ on the threefold lifts to a linear divisor on the ambient cubic. In vector notation write $H=P\oplus\langle e_1,e_2\rangle$. The two normal quadrics $q_i(x)=3B(x,x,e_i)$ on $P$ have only finitely many common projective zeros, because these are singular points of the section. They are a regular sequence with no linear syzygy. Thus the plane fibres of the flag incidence have zero tangent space. Properness and generic smoothness of its dominating reduced components allow lifting every formal arc in the base at a general $H$. Choose $\alpha$ linear on $P$ avoiding the common zeros, so it is regular modulo the two quadrics. Vary $x$ to $x+\tau\alpha(x)z$ in $H$ and permit linear corrections along $e_i$ to lift $P$. The first coefficient forces $q_z=3B(x,x,z)$ into the constant span of the $q_i$ by cancellation of $\alpha$. The kernel $U$ of $z\mapsto q_z$ has dimension $n-2$. For $z\in U$ no first-order correction is possible, and cancellation of $\alpha^2,\alpha^3$ in the next two coefficients forces $B(x,z,z)=0$ and $F(z)=0$. The second-order correction likewise vanishes by absence of a syzygy. Thus $U$ is the desired lift.
* There are only finitely many ambient linear divisors: their own two normal quadrics are again a regular sequence, now by $\dim\operatorname{Sing}X=n-5$. Their parameter scheme therefore has zero tangent spaces. A general $H$ meets all these subspaces and their relevant intersections in the expected dimensions, so the row and column hyperplane relations on the nine planes lift. Writing the six hyperplanes as $x_i=0,y_j=0$, the cubic vanishes on every $\{x_i=y_j=0\}$. Restriction to $\ker x_i$ is a scalar multiple of $\prod_jy_j$. The scalars agree on pairwise intersections because otherwise two lifted divisors in a column coincide. Subtracting gives $F=a\prod_i x_i+b\prod_jy_j$.
* Unless $n=6$ and all six forms are independent, this gives a cone. In the remaining case the singular locus is the arrangement of nine lines of the complete bipartite graph on two triples of coordinate points. The two triples, and hence the corresponding hyperplane triples, are stable over a field $K/\mathbf Q$ of degree at most two. Normalize equations equivariantly within each orbit. Then $X_K$ has equation $N_{A/K}(u)=c_0 N_{B/K}(v)$ for two cubic étale algebras. A nonfield summand gives a point. Otherwise all local points put $c_0$ in the product of the two local norm groups; if either local algebra splits, it has a degree-one factor. The local choices are idelic since units are unit norms almost everywhere. [Pollio–Rapinchuk, Proposition 13](https://arxiv.org/pdf/1203.0359#page=9) applies to the two separable prime-degree extensions and gives a quotient of global norms, hence a point. A quadratic point descends by the line joining its conjugates: the line is rational and is contained in the cubic or gives a rational residual point.

This contradiction proves the Hasse principle in that range independently of W. In particular the extra arithmetic of an arbitrary nine-node threefold cannot simply be transferred to a general slice of a higher-dimensional cubic.

## 7. Full line group on the final slice

Assume $n\ge5$, $c\ge4$, and everywhere local solubility. Section 5 gives a smooth everywhere locally soluble cubic threefold $Y/\mathbf Q$, since after $n-5$ sections the possible singular dimension is at most $3-c<0$. When $n=5$ take $Y=X$. On $Y$ choose a general rational Lefschetz pencil satisfying also §5. Its geometric group on the 27 lines of the smooth members is $W(E_6)$; see [Alexeev–Donagi–Farkas–Izadi–Ortega, introduction and §1](https://www.mathematik.hu-berlin.de/~farkas/a6.pdf#page=2).

One verification is to use all smooth hyperplane sections of $Y$. Their line incidence is irreducible by irreducibility of the Fano surface of lines on $Y$ and the projective bundle of hyperplanes containing a line. The group is therefore transitive. It is generated by conjugates of a nodal reflection by irreducibility of the dual divisor and meridians in the complement. These roots generate an irreducible simply laced subsystem. All proper irreducible possibilities have Weyl group order indivisible by $27$, by the orders in types $A_r,D_r$ with rank at most six. Transitivity forces $E_6$. The fundamental group of a general pencil surjects by the Lefschetz theorem for complements. Arithmetic monodromy is the same since incidence is preserved.

Here are additional local conditions guaranteeing the desired specialization while retaining all local points. On the smooth-parameter open the ordered marking torsor is a geometrically connected finite étale $W(E_6)$-cover. Shrink if necessary and spread out over all sufficiently large primes. Its twists by each group element have a residue-field point for all sufficiently large primes by the Weil bound on their smooth projective completions and the bounded number of omitted points. This realizes every Frobenius class. For each class take a separate good prime outside the finite approximation set, split completely in the prescribed fixed finite extension or its Galois closure. Impose one such residue parameter. The lifting surface has that unramified Frobenius class by finite étaleness. Weak approximation combines the requirements with the opens of §5.

Thus the specialized line group even over that fixed extension meets every conjugacy class. A proper subgroup of a finite group misses a conjugacy class: in the transitive action on its cosets the mean number of fixed points is one while the identity fixes more than one. The group is full over the extension, so the asserted disjointness holds. We have a smooth everywhere locally soluble cubic surface satisfying W. A rational point on it lies on $Y$ and hence on $X$.

This proves the reduction. The proof uses W exactly once. Further open conditions may be imposed within the family of sections of the fixed $Y$. An open hypothesis in the abstract moduli space of all cubic surfaces would separately require an incidence argument for each $Y$.

## 8. Algorithmic meaning

The local selection and monodromy arguments are existence proofs. In the higher-dimensional Hasse ranges the two searches in §4 already terminate, without computing a pencil, auxiliary primes or a height estimate. The other searches use §3 and the smooth-projective obstruction test of §4. Thus the algorithm is uniform in the number of variables, conditional on the named inputs and the remaining smooth-surface decision algorithm.

Given that algorithm, a computable bound on the least height for soluble inputs with any fixed bounds on dimension and coefficient height follows by finite enumeration. Decide each input and enumerate rational points on the yes-instances until a witness is found, then take the maximum. This gives no practical estimate.
