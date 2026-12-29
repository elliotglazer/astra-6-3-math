# Singular cubics, mixed intersections and the nine-node case

**Independent mathematical audit, 29 December 2026.** This report checks the singular branches of the affine decision argument over $\mathbf Q$. It gives a direct finite reduction for a cubic threefold with nine isolated singular points. The reduction uses the theorem of Colliot-Thélène and Salberger on a conjugate triple, elementary valuation arguments and effective arithmetic of number fields. It requires neither a Brauer group computation nor an effectiveness assertion about descent on an open variety.

## 1. Scope and conclusions

The reference components are identified by their SHA-256 digests.

| Component | Digest | Scope |
| --- | --- | --- |
| decision.tex | C80F60DC34C5E4B9433E5167AD125DC0EDCBF45EDC8BE301265C80768DDC3A1D | Lines 48–74, 127–176 and 178–346 |
| grid.tex | A9F0E4401B586615A9EACD7C50E23868FC0C714A1AD4B14DF37EB4A8D506395B | Proposed Brauer comparison on the blowup |

After geometric factorization and removal of cone directions, let $X=(F=0)\subset\mathbf P(V)$ be a geometrically integral cubic with no geometric vertex. Write $n=\dim V$, so that $\dim X=n-2$. The singular locus here means the geometric reduced support, with $c$ its codimension in $X$.

| Case | Conclusion | Principal input |
| --- | --- | --- |
| Singular surface, $n=4$ | Local solubility suffices | §2 |
| Singular threefold, $n=5$, except nine isolated points | Local solubility suffices | §2 |
| Threefold with nine isolated singularities | A finite list of projective tests suffices | §§3–6 |
| $n\ge6$, $c\le2$ | There is a rational point | §8 |
| $n\ge6$, $c=3$ | Local solubility suffices | §§8–10 |
| $n\ge6$, $c\ge4$ | Reduction to a smooth threefold | §8, with a separate smooth-case input |

Two points in the short argument deserve particular care. First, in recovering the third divisor of a row one needs good position for the **intersection of a sum with a third space**. Pairwise and triple intersections alone do not state the required generality. Section 9 supplies the simultaneous open. Second, a comparison of geometric Brauer groups by itself leaves an arithmetic comparison to prove. Section 7 checks the correction and records its scope. Sections 3–6 give an alternative proof that omits this comparison entirely.

The high-dimensional argument uses the geometry of the nine planes but does not need the threefold decision procedure for nine nodes. Conversely, the algorithm for nine isolated points does not assume the higher-dimensional Hasse principle.

## 2. Preliminary checks and the other singularity counts

For $B$ the symmetric trilinear polarization, $\partial_z F(x)=3B(z,x,x)$. In characteristic zero the kernel of the map from $z$ to this quadratic is exactly the radical of the full polarization and commutes with scalar extension. A triple point is a vertex, by expanding at the corresponding coordinate direction. If the omitted linear form is nonzero on the radical, there is already an admissible zero. Otherwise both the linear form and $F$ descend. Only after this step is it valid to replace the affine question in dimension at least two by projective existence. For the resulting nonconical cubic, the characteristic-zero density argument in [SN-02](../../verification/sources/singular.md#sn-02) applies over the ground field and its completions. A rational singular point also gives the immediate parametrization $x_0 q(z)+c_3(z)=0$ with $q\ne0$. Thus finding a point at infinity on a section causes no loss. The case $n=3$ is separate.

I use the following external statements with the precise hypotheses in the linked source records.

* Browning, Lemmas 3 and 4, [SN-03 and SN-04](../../verification/sources/singular.md#sn-03), classifies the relevant four- and five-variable cubics over $\mathbf Q$ **under the assumption of no rational point**. A singular surface must have three conjugate double points. A singular threefold must have exactly three, six or nine double points and no positive-dimensional singular locus. Multiplicity two alone gives no nondegeneracy of the tangent quadratic form.
* The existence part of Colliot-Thélène and Salberger, [opening theorem, p. 519](https://www.imo.universite-paris-saclay.fr/~jean-louis.colliot-thelene/CTSalberger.pdf#page=1), as recorded in [SN-05](../../verification/sources/singular.md#sn-05), applies over a number field to a cubic hypersurface in $\mathbf P^m$, $m\ge3$, with three conjugate singular points and points at all completions. The conclusion used is existence of a point. It allows further singularities. The qualification concerning weak approximation in ambient dimension four does not affect this use.
* For exactly six singularities on a threefold, use Coray, Lewis, Shepherd-Barron and Swinnerton-Dyer, Lemma 3.8 outside general position and Corollary 3.7 for nodes in general position, with the edition and application in [SN-06](../../verification/sources/singular.md#sn-06). A point exists in the former case and local solubility suffices in the latter.

For the last input the distinction between nodes and double points can be settled directly. In general position choose any five as coordinate points and scale the sixth to $(1,\ldots,1)$. Singularity at the five points kills every monomial containing a square. Divide by the product of the five coordinates on the torus and put $y_i=1/x_i$. The resulting equation is quadratic in the $y_i$. Its singular locus is a projective linear space through the sixth point. If positive dimensional it meets the torus in infinitely many singular points. Thus its vector kernel is one-dimensional and the tangent quadratic part at the sixth point is nondegenerate. Any of the six could have been the sixth. This verifies the stronger hypothesis. It also avoids assuming that a rational point on the base of an arbitrary conic bundle supplies a point on that bundle.

For three singular points a rational one suffices, and otherwise the three form a single orbit. The preceding inputs therefore settle all the indicated low-dimensional singular cases except nine. To turn a projective Hasse implication into a decision, enumerate rational points while searching also for a prime power without a primitive solution. After clearing denominators, primitive solutions modulo arbitrarily high powers of a fixed prime imply a local point by compactness of primitive vectors. The real place supplies a zero by oddness on a connected sphere. This argument works for singular forms too, as explained in [AF-09](../../verification/sources/affine.md#af-09).

## 3. Nine isolated singularities force the plane grid

Work geometrically. The grid can be obtained without presupposing that the singularities are ordinary.

There is an ordinary node. Choose a hyperplane at infinity avoiding all nine singularities. The five homogeneous partial derivatives on that hyperplane have no common point, by Euler's identity, and define a map $\mathbf P^3\to\mathbf P^4$. Take four independent linear equations through a point outside its image. The four corresponding combinations of the partials intersect in affine four-space with length at most sixteen. Indeed their four leading forms have no common projective zero and the regular sequence gives an upper bound of sixteen by the associated graded ring, as proved in [HD-07](../../verification/sources/slicing.md#hd-07). At each nonordinary point a nonzero affine Hessian kernel vector kills the differentials of all five homogeneous partials by Euler's identity. The four equations therefore vanish on a tangent subscheme of length two there. Nine such points would require length at least eighteen.

Place an ordinary node at the projection centre and write
$$
                         F=wq(z)+c_3(z),
$$
where $q$ has rank four. On the smooth quadric $Q=(q=0)$ in $\mathbf P^3$ the divisor $C=(c_3=0)$ has bidegree $(3,3)$. Its singular points correspond bijectively to the other eight singularities by $dc_3=-w\,dq$ for a fixed representative $z$. In particular $C$ is reduced. Here is the component count. An irreducible component of bidegree $(a,b)$ has at most $(a-1)(b-1)$ distinct singular points. Indeed forms of sufficiently large bidegree $(e,f)$ on it have dimension
$$
                M=af+be+1-(a-1)(b-1)
$$
by subtraction of the multiples of the defining equation. Vanish at the singular points and enough additional distinct points to impose $M-1$ conditions. A surviving nonzero class has at most $af+be$ zeros counting a singular point at least twice, by the interpolation argument of HD-07. This gives the bound. Summing it with the pairwise intersection bounds gives $8\le 3+r$ for $r$ components of $C$. Six components would be three lines of each ruling and would give nine crossings. Thus there are five components, two lines of each ruling and an irreducible $(1,1)$ conic. The conic avoids the four crossings, since it has just one intersection with each line and eight distinct singular points are required. All crossings are transverse. With $q$ as one local coordinate, absorbing the multiple of $q$ in $c_3$ into $w$ makes the tangent quadratic form at any remaining point a hyperbolic plane plus the nondegenerate crossing form. All nine are ordinary.

Write $q=z_{11}z_{22}-z_{12}z_{21}$ in ruling coordinates adapted to the four lines. On $Q$, the divisor of $z_{11}z_{22}$ is their union, so after changing $w$ by a linear form the equation becomes
$$
                    (w+l)z_{11}z_{22}=wz_{12}z_{21}
$$
for a linear form $l$ whose four coefficients are nonzero. These coefficients are its values at the four avoided crossings up to nonzero factors. Every five of the six linear factors are independent. Label the two triples $x_i,y_j$. The planes $P_{ij}=(x_i=y_j=0)$ are distinct, and the nine points supported on one $x_i$ and one $y_j$ are the nine nodes $\Delta_{ij}$.

These planes are intrinsic. On any plane its two normal derivatives have finite common zero locus of length four, being coprime conics. At a node on the plane their linear parts are independent. Indeed the plane gives a maximal totally isotropic two-space for the nonsingular tangent quadratic form in four variables. Pairing with the quotient by that two-space is perfect. Thus every plane contains four distinct nodes. Conversely the projection from each node shows that the planes through it correspond to the four lines on $C$. Counting incidences gives exactly nine planes. Two distinct grid planes meet along a line precisely when they share a row or column. The six triples of pairwise line-intersecting planes are therefore intrinsic. Their spans recover the six factor hyperplanes. At $\Delta_{ij}$ the incident planes have both indices different from $i,j$, so Galois acts on the nine planes and on the nine nodes by the same permutation of index pairs, allowing interchange of the two triples. Compare [NI-02](../../verification/sources/nine.md#ni-02).

## 4. Arithmetic coordinates and the boundary obstruction

The arithmetic below gives a direct decision procedure in the nine-node case. For the split coordinate and slot spaces, Galois descent can be made by taking one element in the fixed field of a stabilizer for each coordinate orbit and then filling the orbit by conjugacy.

Over $\mathbf Q$ the Galois group on the grid has order dividing $72$. Unless it is transitive on the nine nodes, it has an orbit of size at most three. Indeed the only nontrivial partition of nine into parts at least four is $4+5$, and five does not divide $72$. An orbit of size one gives a point. For size two the joining line is rational and is contained in the cubic by multiplicity. For size three apply the conjugate-triple theorem in §2, using the projective tests there. These cases are complete.

Now assume transitivity. Work over a finite Galois field $L/\mathbf Q$ defining all six hyperplanes, and write $G$ for its group. The subgroup preserving the two triples separately has index at most two. Its orbits on the nine slots have equal size, and there are at most two of them. Hence it too is transitive and is transitive on each triple. Normalize the six defining linear forms by evaluation at one rational vector off all six hyperplanes. They are permuted exactly by Galois. A rational vector in the original space therefore has a six-tuple of values satisfying the equivariance rule
$$
                         u_{\sigma i}=\sigma(u_i).
$$
Here the six indices include both the row and the column indices. Their values identify the original space with the hyperplane of one rational linear relation $\ell=0$ in the permutation space. All coefficients of this relation are nonzero because any five forms are independent. To obtain a rational relation choose a fixed generator of the Galois-stable line of relations, for instance by solving for the rational annihilator of the original five-space in the descended six-space.

For a rational projective point, a single zero entry would force a whole triple to vanish, hence at least one entry in the other triple and in turn all six entries. This is impossible. In these coordinates the equations on rational points are therefore
$$
      \ell(x,y)=0,\qquad
      \chi(x,y):=\frac{x_1x_2x_3}{y_1y_2y_3}=\rho,\qquad
      x_i y_j\ne0\quad(1\le i,j\le3),                     \tag{1}
$$
with $\rho\in L^\times$. Each element preserving the two triples fixes $\rho$, and one exchanging them sends $\rho$ to its inverse. Indeed the two products on the five-space are linearly independent by their factorizations, so their coefficient ratio in the original equation is uniquely determined.

Let $z=(z_{ij})$ denote a nine-tuple on the slots of the grid. Define the six-tuple of monomials
$$
                 \pi(z)=\left((\prod_j z_{ij})_i,
                                  (\prod_i z_{ij})_j\right).
$$
This is equivariant even for permutations exchanging rows with columns. Every $\pi(z)$ with all entries nonzero has $\chi(\pi(z))=1$. We shall reduce (1) to finitely many projective cubics by writing the unknown six-tuple, projectively, as $s\pi(z)$ for an effective finite list of equivariant coefficients $s$.

A potential obstruction is that one cannot simply lift an arbitrary invariant pair of valuation lists to an invariant matrix with those margins. For example, if a decomposition group rotates the rows and fixes all columns, each column sum of an invariant integer matrix is a multiple of three. A common shift of all six valuations is permitted projectively, but it cannot correct two incongruent column sums. The hyperplane equation in (1) is essential in the following argument.

## 5. Clearing valuations and reducing to a finite list

Take a finite set $S$ of rational places containing infinity, the primes ramified in $L$, the supports of $\rho$ and all six coefficients of $\ell$, and sufficiently many primes that the rings of $S$-integers in every subfield of $L$ have trivial class group. Such a set is computable by [EF-03 through EF-05](../../verification/sources/effective.md#ef-03-exact-fields-the-27-lines-and-integer-matrices). In particular EF-05 supplies a bound for representatives of every ideal class. Inverting all rational primes up to that bound makes the corresponding classes principal.

Fix an actual equivariant solution of (1), a prime $p\notin S$ and a prime $w$ of $L$ above it. Write
$$
          \alpha_i=\operatorname{ord}_w x_i,\qquad
          \beta_j=\operatorname{ord}_w y_j,\qquad
          A=\sum_i\alpha_i=\sum_j\beta_j .
$$
Our valuation is integral with $\operatorname{ord}_w p=1$. Let $D$ be the decomposition group of $w$. The two lists together are $D$-invariant. The minimum of their six entries occurs at least twice. Otherwise the linear equation $\ell=0$ would have one term of strictly smallest valuation, since all coefficients are units.

**Integral lifting.** There exist an integer $c_p$ and a $D$-invariant integer matrix $m_{ij,w}$ with row sums $\alpha_i+c_p$ and column sums $\beta_j+c_p$. Negative entries are permitted. The following cases exhaust all actions.

1. Suppose $D$ preserves the two triples and has a fixed row $i_0$ and a fixed column $j_0$. Take $c_p=0$. Put $m_{i,j_0}=\alpha_i$ for $i\ne i_0$ and $m_{i_0,j}=\beta_j$ for $j\ne j_0$. At their common slot put $\alpha_{i_0}+\beta_{j_0}-A$, setting the other entries to zero. The margins and invariance follow directly.
2. If both triples are transitive under the subgroup $D^+$ preserving them separately, both lists are constant, with the same common value by equality of sums. Take its negative as $c_p$ and the zero matrix.
3. Suppose $D$ preserves both triples and is transitive just on the rows. The $\alpha_i$ are all equal to the average of the $\beta_j$. If the $\beta_j$ are not constant, their minimum is strictly below this average and must occur twice, by the hyperplane equation. Since their sum is divisible by three, all three are congruent modulo three. This congruence also holds in the constant case. Set $c_p=-\min\beta_j$ and put $m_{ij}=(\beta_j+c_p)/3$ in every row. The row sums are correct because $A=3\alpha_i$. Transpose the construction if only the columns are transitive.
4. If an element $g$ exchanges the triples, the actions of $D^+$ on them are conjugate. Unless case 2 applies, $D^+$ fixes a row $i_0$ since an intransitive action on three elements has a fixed point. Then $j_0=g i_0$ is a fixed column for $D^+$ and $g j_0=i_0$ because $g^2\in D^+$. The formula in case 1 is preserved by the exchange of the two distinguished indices and the interchange of the lists. It is therefore invariant under the whole group.

Choose $m=0,c_p=0$ whenever all valuations vanish. Transport the matrix to every conjugate of $w$ using Galois equivariance. This is well-defined by $D$-invariance and uses the same $c_p$ at every prime over $p$. Only finitely many of these data are nonzero for any one solution.

**Principalization.** For a slot $a=(i,j)$ let $G_a$ be its stabilizer and $L_a=L^{G_a}$. The integers $m_{a,w}$ outside $S$ specify a fractional ideal on the ring of $S$-integers of $L_a$. Indeed the primes of $L$ over any one prime of $L_a$ are conjugate under $G_a$, and there are no ramification factors outside $S$. Choose a generator $z_a\in L_a^\times$ of that ideal. Do this on one representative per orbit and transport to all slots by conjugacy. This gives an equivariant nine-tuple with the required valuations. Multiplying the original six-tuple by the rational scalar $\prod_{p\notin S}p^{c_p}$ and dividing entrywise by $\pi(z)$ gives a tuple $s$ of $S$-units with $\chi(s)=\rho$. The use of the slot fields is essential here. A generator chosen independently in $L$ for each slot would not guarantee equivariance.

**Effective finite quotient.** Let $U$ be the group of equivariant six-tuples with entries in $\mathcal O_{L,S}^\times$. Compute a finite presentation of $U$, the homomorphism $\chi:U\to\mathcal O_{L,S}^\times$ and its kernel $U_0$. One can take a product of the unit groups of the fields of representatives of the orbits on the six indices and evaluate the six conjugate entries. The exact unit presentations and the integer linear algebra are in [EF-06](../../verification/sources/effective.md#ef-06-effective-presentations-of-units-and-s-units) and EF-03. Expressions of specified units in the generators are found by enumerating words and checking equality in the field. The computation retains the torsion subgroups. The fibre at $\rho$ is empty or a coset $s_0 U_0$. In the latter case take the finite list of representatives modulo $U_0^3$, for example all products of generators with exponents $0,1,2$ times $s_0$.

For $h=(h_i,h'_j)\in U_0$ put $z'_{ij}=h_i h'_j$. This array is equivariant. With $P=\prod_i h_i=\prod_j h'_j$ we have
$$
                          \pi(z')=P h^3.
$$
The scalar $P$ is fixed even by the elements exchanging the triples, hence lies in $\mathbf Q^\times$. Thus every solution of (1) equals $s\pi(z)$ projectively for some $s$ in the finite list and an equivariant array $z$ with nonzero entries. The list is computed without a solution. The argument with its valuations proves exhaustiveness.

## 6. The terminating projective tests

For each representative $s$ construct the cubic
$$
                Z_s\qquad  \ell(s\pi(z))=0                      \tag{2}
$$
on the projective eight-space of the nine-slot permutation vector space. In a rational basis the coefficients are rational, since the formula is Galois invariant. Over $L$ this is a sum of the three row and three column monomials, with nonzero coefficients. A nonzero rational vector representing a point on it has all nine entries nonzero, by transitivity. Its image in (1) is therefore well defined. Conversely §5 places every rational point of $X$ in the image of one of these cubics.

Here are additional checks on the hypotheses of the arithmetic step. The nine-variable form is nonconical. Each product of two distinct entries in the same row occurs in exactly one first partial derivative with a nonzero coefficient. It is geometrically integral as well. A linear factor would restrict on every row to a nonzero multiple of a coordinate, since the restriction of the cubic there is a nonzero product of three coordinates. The same holds for each column. Its support would be exactly one permutation of three slots. Set two of those entries nonzero with their contributions to the linear factor cancelling and set the third to zero. Fill the two other entries of the first chosen row with nonzero values and leave all remaining entries zero. Only one row product survives and all column products vanish, contradicting divisibility by that factor.

Each of the six coordinate planes supported on a permutation is singular on $Z_s$. Indeed each row and column has at most one nonzero slot there, so every derivative vanishes. Permuting rows and columns and transposing permutes the two triples of these planes classified by parity, possibly interchanging the two triples. Over an extension $K/\mathbf Q$ of degree at most two the two triples are separately stable. In a chosen triple a fixed plane gives a $K$-point by linear descent. Otherwise the three planes are conjugate. In each plane take the point with its three selected entries one and all other entries zero. These points are conjugate and distinct, since permutations of one parity have disjoint supports. The three points are even linearly independent.

If $Z_s$ has points over all completions of $\mathbf Q$, it has points over all completions of $K$. Apply the theorem of Colliot-Thélène and Salberger from §2 to these three singular points in $\mathbf P^8_K$. This gives a $K$-point. If it is not rational over $\mathbf Q$, the line through it and its conjugate is defined over $\mathbf Q$. Either the line is contained in the cubic or the restricted binary cubic has the conjugate pair as a rational quadratic factor and hence a rational residual linear factor. This gives a rational point in every case. The local points in this argument need not avoid the coordinate boundary. Full support is required only of the resulting rational point, where it is automatic.

Thus in the transitive case
$$
   X(\mathbf Q)\ne\varnothing
     \quad\Longleftrightarrow\quad
   \text{some }Z_s\text{ has points over every completion of }\mathbf Q .
$$
An empty list gives a negative answer. Otherwise run the projective searches of §2 on this finite list. A positive witness for any member or a negative witness for each member terminates the decision. No local-to-global principle for the original nine-node threefold was assumed.

**Constructibility.** Singularity counts and reduced supports can be obtained by the elimination procedures in [SN-08](../../verification/sources/singular.md#sn-08). Alternatively the nine planes can be found by enumerating rank-three bases over finite number fields and testing containment and distinctness. The count in §3 certifies completeness. Their spans, the equation of the resulting hyperplane, the two products and their ratio are found by linear algebra. Take a finite Galois closure and compute its action as in EF-03. The Galois-stable permutation spaces, their rational bases, the tuple representatives and (2) are all obtained by finite field operations and the indicated terminating integer computations. No assertion that the searches will be small is needed.

## 7. Check of the alternative Brauer comparison

This section concerns the proposed use of the nine-node paper in decision.tex and grid.tex. It is logically separate from §§4–6.

Let $Y$ be the blowup at the reduced nodes, $U=X^{\mathrm{sm}}$, and $\Delta$ the geometric set of nodes. Dividing by the square of the exceptional parameter gives smooth exceptional quadrics and a smooth total space. In the absence of a rational node, rational points on $X$ lift to $Y$, and blowdown always gives the converse. A rational node can be handled directly by projection. The question is whether the Brauer test on $Y$ suffices.

**The potential gap.** Geometric rationality of $Y$ and a geometric purity calculation for $U$ do not by themselves identify arithmetic Brauer groups. One needs the comparison on the Galois cohomology of the Picard lattices, including its compatibility with the obstruction maps. The publisher-access qualification and the issue with the proposed individual explicit class in the preprint are documented in [NI-01](../../verification/sources/nine.md#ni-01). Neither the nine-node chapter nor an asserted generator of the Brauer group is needed in §§3–6.

Here is a check of the lattice repair. On projection from $\Delta_{33}$, the open $q\ne0$ of $\bar U$ is $\mathbf P^3\setminus Q$. Its units are constant and its Picard group is $\mathbf Z/2$ generated by the hyperplane class. The five boundary divisors are the four cones over the lines and the cone over the conic of §3. Each has multiplicity one in $q=0$. They are independent since the smaller open has constant units. Their sum is twice the hyperplane class $H$, giving the sole relation after adjoining $H$ since its restriction has order two. Thus $P=\operatorname{Pic}\bar U$ has basis $H$ and the four planes incident to the chosen node. Localization gives
$$
         0\longrightarrow \mathbf Z[\Delta]\longrightarrow
         \operatorname{Pic}\bar Y\longrightarrow P\longrightarrow0.
$$
There is no kernel on the left because the exceptional components are distinct and $\bar U$ has only constant units. The strict transforms and exceptional quadrics generate the middle lattice, since the sum of a row supplies $H$ after restriction. Both actions therefore factor through the same grid group $G_0\le(S_3\times S_3)\rtimes C_2$.

A Sylow 2-subgroup fixes a node, since nine is odd, and permutes the associated basis of $P$. Its first cohomology on $P$ vanishes. Restriction and transfer then make $H^1(G_0,P)$ 3-primary. Node stabilizers have order dividing eight. By decomposing the permutation module into induced trivial modules, its $H^1$ vanishes and its $H^2$ is 2-primary. The exact sequence therefore identifies the two first cohomologies. Here it matters that the $H^2$ computation is done on the **finite grid group**. The absolute Galois stabilizers need not have order dividing eight. First cohomology of the lattices agrees with that on the finite group because continuous homomorphisms from the action kernel to a torsion-free discrete lattice vanish.

For the remaining comparison one may use [NI-08](../../verification/sources/nine.md#ni-08). Both geometric varieties contain the common dense open $\mathbf A^2\times\mathbf G_m$ obtained by setting $z_{11}=1$ in the quadric complement and using the determinant as a coordinate. Its geometric Brauer group vanishes by the affine-line calculation and the function-field injection there. This gives vanishing on both geometric varieties. The two arithmetic Brauer groups modulo images of constants are consequently kernels of the maps from Picard $H^1$ to the same $H^3(\mathbf Q,\overline{\mathbf Q}^{\,\times})$. Naturality identifies these kernels. No separate vanishing of this last group is required.

For the adelic step a finite set of representatives suffices since the two first cohomologies are finite. At the finite set of exceptional places one must use local constancy of the evaluations and density of $U$ in the smooth local charts on $Y$. Outside that set one needs integral points in $U$, including extension of the representatives to the model. It would be inadequate just to move one point independently at each place without any integrality assertion on this nonproper open. There is a simpler way to avoid the issue altogether. The decision algorithm in §§3–6 never moves an adelic point. For the distinct claim of Brauer–Manin sufficiency, [NI-04 through NI-07](../../verification/sources/nine.md#ni-04) instead construct a torsor directly on $Y$ and apply torus duality. Their final permutation-plane argument is the one checked in §6. The direct decision proof does not infer Brauer–Manin sufficiency from the finite tests.

## 8. Higher-dimensional slicing with a mixed singular locus

Assume $n\ge6$. If $c\le2$, a component of the singular locus has dimension at least $n-4$. Cutting by $n-5$ linear equations leaves dimension at least one by the projective dimension inequality. All ambient partial derivatives vanish along that intersection, so a rational five-space with nonzero restriction gives a threefold with positive-dimensional singular locus. The contrapositive of Browning's lemma in §2 gives a rational point.

For $c\ge3$ the needed assertion is stronger than existence of a good geometric slice. If $X$ has points at every completion, the rational five-space must be selectable **in any prescribed nonempty rational Zariski open** with simultaneous local solubility. Here are the uniformity checks in [HD-03 through HD-05](../../verification/sources/slicing.md#hd-03).

1. At a step with $Z\subset\mathbf P^m$, $m\ge5$, the singular locus has dimension at most $m-4$. A nonintegral geometric hyperplane section has a linear factor and is singular on a set of dimension at least $m-3$. Removing the old singular locus leaves that dimension unchanged. Such a hyperplane is a Gauss value on a fibre of dimension at least $m-3$ in a source of dimension $m-1$. Thus the closure of these hyperplanes has dimension at most two in the dual projective space. A general pencil misses it, since lines through a point have dimension $m-1$ and $2+(m-1)<2(m-1)$. Its axis can also be chosen not contained in $Z$.
2. A general single member avoids tangency on the smooth locus. It cuts the highest-dimensional components of the old singular set down by one, and avoids any zero-dimensional components. A vertex would have to be an old singular point whose nonzero polar quadric vanishes on the chosen hyperplane. Each such quadric has at most two linear factors, so these members as well lie in a proper closed exceptional set after taking the closure. These observations preserve the induction hypotheses. They apply component by component, without equidimensionality or a reduced Jacobian ideal.
3. Geometric integrality of every pencil member persists away from finitely many primes. On a finite collection of charts of the parameter line with an invertible pivot for the cutting equation, a zero or factorizable restricted form is detected by a finite polynomial system for its factors. Emptiness over the geometric generic characteristic gives unit-ideal certificates. Clearing denominators excludes finitely many primes, uniformly in the parameter. The uniform hypersurface bound stated in [HD-04](../../verification/sources/slicing.md#hd-04) now applies to the affine cone in $m$ variables at every large remaining prime. For $p>3$ make the cubic monic in one variable. Its discriminant is nonzero by separability and has degree six. At most $18p^{m-2}$ singular vectors lie over its zero set. The uniform lower bound for all solutions is $p^{m-1}-2p^{m-3/2}-3.6p^{m-2}$ for sufficiently large $p$. It exceeds this error, so a smooth projective point lifts. A fixed-member estimate without uniformity in the pencil would leave an uncontrolled dependence on the final rational choice.
4. At the finitely many remaining places, including the real one, a singular local point $x$ can be replaced by a smooth one. Choose $y$ with $B(x,y,y)\ne0$ in the current ambient space and solve $F(tx+y)=3t B(x,y,y)+F(y)=0$ for the current cubic. Near a smooth point the implicit function theorem gives Zariski density of the local points. The smooth open off the axis where the pencil is submersive is nonempty since a general member is transverse away from the old singular locus. Thus there is a nonempty local open of soluble parameters at each exceptional place. Weak approximation permits a rational parameter in them all, avoiding finitely many geometric exclusions on the pencil.
5. Pull the given final open back to the full flag variety and project to each prefix. Flag projections are open, being locally products. At each chosen prefix the next-step choices include a dense open of the relevant hyperplane parameter space. A general rational pencil meets that open and satisfies step 1, so the procedure iterates with its new finite exceptional set of places.

Consequently, for $c\ge4$ we obtain an everywhere locally soluble smooth threefold. The inference to a rational point there is the separate smooth theorem [HS-01 and HS-11](../../verification/sources/sections.md), conditional on the surface input in that argument. For $c=3$ the old singular support has dimension $n-5$, so $n-5$ general cuts leave a nonempty finite support with no new singular points. Components of smaller dimension are avoided in the final cut. Suppose the original cubic has no rational point despite local solubility. Neither can the selected section have a rational point. By §2 it has exactly nine singularities. This conclusion uses no assumption about the arithmetic of a general nine-node threefold.

## 9. Lifting and the mixed intersection condition

First work geometrically. Fix a general five-space $H$ whose section has only isolated singularities and any plane $\mathbf P(P)$ in it. Write $H=P\oplus\langle e_1,e_2\rangle$, $q_z(x)=3B(x,x,z)$ on $P$ and $q_i=q_{e_i}$. The two normal quadrics have finite common projective zero locus, as their common zeros are singular on the section. Thus they are coprime and admit no nonzero linear syzygy. Let $\alpha$ be a linear form whose line misses their common zeros. It is regular modulo the ideal $(q_1,q_2)$ even if the intersection is nonreduced. Indeed modulo $\alpha$ the two quadrics remain coprime. If $\alpha f=Aq_1+Cq_2$, then modulo $\alpha$ the pair $(A,C)$ is a multiple of $(q_2,-q_1)$. Subtract a lift and divide by $\alpha$.

The fibre tangent space of the incidence of planes in sections is the space of linear syzygies just considered. Zero fibre tangent space alone would permit a plane on an exceptional section which fails to move. To justify lifting, use the projective incidence over the Grassmannian, discard images of nondominating components and shrink the base to an open over which the reduced incidence is finite étale. Indeed the geometric generic fibre has zero tangent spaces and hence is finite, and the resulting field extensions are separable in characteristic zero. Clearing denominators in generators of the finite separable algebras and inverting the discriminants gives this open as in [HD-08](../../verification/sources/slicing.md#hd-08). Every remaining plane lifts along every formal variation of $H$. If the generic fibre is empty the assertion about its planes is vacuous.

Vary $H$ by $x\mapsto x+\tau\alpha(x)z$ on $P$, keeping $e_1,e_2$ fixed, for $z\notin H$. In this moving basis write the lifted plane as the graph of corrections $\sum_{i=1}^2\sum_{j\ge1}\tau^j L_{ij}(x)e_i$ with $L_{ij}$ linear. At order one
$$
                   \alpha q_z+\sum_i L_{i1}q_i=0.
$$
Cancellation of $\alpha$ modulo the ideal and comparison of degrees put $q_z$ in the constant span of the two quadrics. The same holds on $H$. The kernel $W$ of $z\mapsto q_z$ therefore has dimension $n-2$ and cuts $H$ in $P$. When $z\in W\setminus H$ the first graph coefficients vanish by coprimality. Order two gives $3\alpha^2B(x,z,z)$ in the ideal. Cancel $\alpha^2$ and use that the ideal has no term of degree one. The second coefficients then vanish as well, and order three yields $\alpha^3 F(z)$ in the ideal. Hence $F(z)=0$. We have proved that $\mathbf P(W)$ is a linear divisor on $X$. Any other lift containing $P$ is in the same kernel by polarization, proving uniqueness.

For every linear divisor the normal quadrics have common zero set of dimension at most $n-5$ in $\mathbf P^{n-3}$ because its points are singular on $X$. They again have no linear syzygy, hence the parameter scheme of these divisors has zero tangent space everywhere and is finite. This argument is independent of the eventual choice of $H$.

**Required open.** Before applying §8 require
$$
              \dim(H\cap A)=\max(0,5+\dim A-n)
$$
for every space $A$ among the following, as the linear divisors vary.
$$
          W,\quad W\cap W',\quad W+W',\quad
                             (W+W')\cap W'' .
$$
Each condition is open and attainable by extending a basis. Together they give a nonempty open by irreducibility. The list is Galois stable. The incidence open can likewise be imposed over $\mathbf Q$ by intersecting the finitely many conjugates of an open defined over a number field. This is the precise mixed position needed on lines 293–309 of decision.tex.

For the nine planes of §3 let the lifts be $W_{ij}$. A pair in a row meet on $H$ in vector dimension two, so their lifted intersection has dimension $n-3$. Their sum is a hyperplane cutting $H$ in the four-dimensional span of the two section planes. The third section plane lies in that span. If its lift were outside the sum, its intersection with that sum would have dimension $n-3$ and would cut $H$ in dimension two, although it contains the three-space of the third section plane. The last entry in the displayed list of spaces gives the contradiction. The column argument is identical.

## 10. The exceptional six-variable equation

We have six distinct ambient hyperplanes, already distinct on the section. Call their linear equations $x_i,y_j$ again. Then $W_{ij}=\ker x_i\cap\ker y_j$. On $\ker x_i$ the restriction of $F$ has the three distinct column factors and is nonzero by geometric integrality, hence equals $b_i\prod_j y_j$. The product is not identically zero on the intersection of any two rows. Otherwise that intersection would be contained in a column, identifying two different lifted divisors by dimension. Comparing the restrictions makes all $b_i$ equal. Subtraction gives
$$
                 F=a\prod_i x_i+b\prod_j y_j,\qquad ab\ne0 .
$$
The common kernel of the six forms consists of cone directions. Hence $n\le6$. Since $n\ge6$, we have precisely six independent coordinates.

In these coordinates the reduced singular locus is the union of the nine lines joining one of the first three coordinate vertices to one of the last three. Their pairwise intersections recover the six vertices, and the connected bipartite graph recovers the two triples up to exchange. This argument also shows that any additional singular components hypothesized at the outset are excluded in this exceptional case.

Here is a short alternative to the multinorm argument in decision.tex. Over the degree-at-most-two extension fixing the two triples separately, either a vertex is rational or a triple consists of three conjugate singular points. The original local points extend to all completions of this field. Apply Colliot-Thélène and Salberger in $\mathbf P^5$ in the triple case, then use the line descent of §6. This contradicts the assumed absence of a rational point. In particular there is no need to assume linear disjointness of the splitting fields of the two triples.

For completeness the stated multinorm route has the same conclusion. The coordinate hyperplanes are the spans of five of the six intrinsic vertices. Normalize their equations over the intermediate field as in §4. They give two cubic étale algebras by permutation descent and the equation is an equality of one norm and a nonzero scalar times the other. A product algebra supplies a nonzero vector of zero norm. When both are fields the local ratio follows from a projective point if both local algebras are fields. If either splits locally its degree-one factor represents every nonzero local scalar. At almost all places use unit representatives by the finite-field norm and lifting the principal-unit correction as a cube away from three. The applicable assertion is Pollio and Rapinchuk, Proposition 13, for two separable fields of the same prime degree, as discussed in [HD-11](../../verification/sources/slicing.md#hd-11). Its application here includes coincident fields. The direct triple argument above avoids this dependency.

## 11. Limits of the verification

I found no remaining gap in the exceptional reductions **using the explicit replacements above and the stated inputs**. The finite-list argument proves a decision reduction. It neither asserts a projective Hasse principle for every nine-node threefold nor establishes a general conjecture on rational points.

* The published inputs on singularity counts, conjugate triples and the six-point case are identified in §2. The uniform finite-field input is the bound in HD-04. This audit checks their use against the accompanying source records. It does not report a new inspection of the published editions or a new erratum search.
* The cited elementary number-field algorithms, the density result in SN-02, and the geometric incidence and dimension arguments are used under their stated hypotheses. None of §§3–6 uses an algorithm for evaluating arbitrary Brauer classes. Section 7 keeps the extra source and effectiveness questions about that route separate.
* For $c\ge4$, the conclusion after slicing depends on the smooth theorem, including the full-line-group surface implication there. This report does not supply that implication. The smooth surface decision, the elliptic-curve hypothesis for the separate plane-curve argument, and the hypotheses underlying the full affine claim remain outside its scope.
* The exceptional arguments are proofs over the indicated fields. No result of a numerical search or a finite sample is a premise. The component hashes identify the text checked. Any integration of the replacement into another version requires checking the final cross-references, the hypotheses carried over from the source records and the actual wording of that version.
