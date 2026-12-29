> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Moving flex lines on an arbitrary smooth cubic surface

Research note for general termination, 26 December 2026. Let $k=\mathbf Q$ and let $X\subset\mathbf P^3_k$ be any smooth cubic surface. The geometric arguments work over number fields. A **flex line** here is a line containing three distinct flexes of a smooth plane cubic, not an inflectional tangent.

**Summary.** A general point $z\in\mathbf P^3(k)$ produces seven marked plane sections counted geometrically. Their parameter algebra is generically a field of degree seven. Each section over its residue field comes with an invariant flex line and therefore a specific class for a 3-isogeny. At least one residue degree is prime to three. Any finite list of local Kummer requirements can be met at once if $X$ is locally soluble there. The remaining local conditions involve tritangent planes, and the global Kummer requirement remains separate. No general termination theorem follows.

A fixed plane pencil has a different limitation. Away from two geometric alternatives, its generic fibre on a surface without a point acquires no nonempty proper Galois-stable subset of flexes even after arbitrary base change of degree prime to three. Choosing a 3-isogeny direction alone is easier. It has a four-sheeted parameter curve, usually of genus at least three. Sections 5–6 distinguish the two questions and describe the exact remaining test when arbitrary changes of the first class are allowed.

## 1. What the first class tests

Write $C$ for a smooth plane section over a field $K$ of characteristic zero, $E=\operatorname{Pic}^0 C$, $D=\mathcal O_C(1)$ and $M=E[3]$. The flex scheme is the $M$-torsor $3P\sim D$ with class $\alpha\in H^1(K,M)$. Its image in $H^1(K,E)$ is $[C]$ up to sign. A direction is a subgroup $U\subset M$ of order three. With a geometric flex as origin, a coset of $U$ consists of three collinear flexes by the plane group law. Conversely every collinear triple of flexes is such a coset. There are four directions, three cosets apiece.

If a flex line is defined over $K$, its direction $U$ is defined over $K$ and the triple supplies a class $b\in H^1(K,U)$ mapping to $\alpha$. For $\phi:E\to E/U$, the Kummer sequence gives
\[
 b\in\partial_\phi((E/U)(K))\ \Longleftrightarrow\ C(K)\ne\varnothing .
 \tag{1}
\]
The same equivalence holds locally. If $[K:k]$ is prime to three, a point on this section gives a point on $X$ over $k$ by [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/pdf/2609.15930#page=2). The construction below gets as far as the actual class $b$, with no condition on the Galois group of the 27 lines.

## 2. A degree-seven construction for every input

Write $F(v)=f(v,v,v)$ with $f$ symmetric trilinear on the four-dimensional coordinate space. Choose a point $z$ off $X$, also denoting any representative by $z$, and put
\[
 W=\ker f(z,z,-),\qquad B_z=f(z,-,-).
\]
Then $W$ has dimension three and $z\notin W$. On $G=\operatorname{Gr}(2,W)\simeq\mathbf P^2$ write $\mathcal S$ for the tautological rank-two bundle. For $S\in G$ contract two slots of $f|_S$ with the adjugate of $B_z|_S$. This defines a section
\[
 s_z\in H^0(G,\mathcal S^\vee\otimes(\det\mathcal S^\vee)^2).
 \tag{2}
\]
Indeed the adjugate of a bilinear form on $S$ lies in $\operatorname{Sym}^2 S\otimes(\det S^\vee)^2$. The vanishing condition is unchanged by scaling $z$. In a basis with binary quadratic matrix $(b_{ij})$, its two equations are
\[
 b_{22}f_{11i}-2b_{12}f_{12i}+b_{11}f_{22i}=0\quad(i=1,2).
\]
These give an explicit algorithm on the three usual Grassmann charts.

**Theorem.** There is a nonempty open subset of $\mathbf P^3_z$ over which the zeros of (2) form a finite étale cover of degree seven. For every zero the plane $H=\mathbf P(S+kz)$ cuts out a smooth cubic and $\mathbf P(S)$ is a flex line. The cover is geometrically integral.

**Good zeros.** Work over the algebraic closure. If $B_z|_S$ has rank two, choose coordinates $x,y$ on $S$ in which it is a nonzero multiple of $xy$. Vanishing in (2) says exactly that $F|_S=A x^3+D y^3$. In coordinates $(x:y:t)$ with $z$ the last coordinate point, the equation on $H$ becomes
\[
 A x^3+D y^3+M xyt+C t^3=0,\qquad M C\ne0.
 \tag{3}
\]
The $t^2$ terms vanish since $S\subset W$. If $AD\ne0$ and the section is smooth, the three points at $t=0$ are flexes, for instance by the Hessian test. With $AD\ne0$ a singular member of (3) is a triangle. Indeed after diagonal rescaling singularity forces the mixed coefficient to be $-3$ times a cube root of unity, and the sum-of-three-cubes identity factors the equation. Such a plane is one of the finitely many tritangent planes of $X$.

**Excluding degeneracies.** The full $B_z$ is nonsingular for general $z$. The gradient map of $F$ is base-point-free and pulls back $\mathcal O(1)$ to $\mathcal O(2)$, hence is finite, and is generically étale in characteristic zero. Its affine differential is the Hessian up to scaling, with the radial direction mapping to the nonzero radial direction. Since $W=z^\perp$ and $F(z)\ne0$, the restriction to $W$ is nonsingular too. In particular $B_z|_S$ cannot have rank zero.

For $v\in X$ let $T_v=\ker f(v,v,-)$ be the vector tangent plane. The quadratic form $f(v,-,-)$ on $T_v/kv$ has rank two generically, by generic separability of the finite Gauss map on $X$ onto its image. Its rank-one locus has dimension at most one. Rank zero occurs only at Eckardt points, a finite set. In fact rank zero makes the tangent section a cone with vertex $v$, hence three concurrent lines. A plane section cannot contain a double line, since in an equation $l^2m+tQ=0$ a zero of $Q$ on $l=t=0$ would be singular on $X$.

* In rank one for $B_z|_S$, let $v$ span its kernel. Equation (2) says $f(v,v,S)=0$. Also $f(v,v,z)=0$ and $f(v,z,z)=0$, so $v\in X$ and $S+kz=T_v$. The class of $z$ is in the radical of $f(v,-,-)$ on $T_v/kv$, since $B_z(v,S)=0$ and $f(v,z,z)=0$. Consequently $z$ lies on the unique radical line through a rank-one point or in the tangent plane at an Eckardt point. These choices have dimension at most two in $\mathbf P^3_z$.
* In rank two for $B_z|_S$ but $AD=0$, take isotropic basis vectors $v,w$ of $S$ with $F(v)=0$. Then $f(v,v,S)=f(v,w,w)=0$ and $f(v,v,z)=0$. Again $T_v=S+kz$. On $T_v/kv$, the classes of $z,w$ are the two distinct isotropic directions since $f(v,z,w)\ne0$ and $f(v,z,z)=0$. Fix $v$ and the ordered directions. Up to scaling, write $z=z_0+a v$ and $w=w_0+b v$ with fixed lifts. The equation $f(z,z,w)=0$ becomes
\[
 f(z_0,z_0,w_0)+2a f(v,z_0,w_0)=0.
\]
All terms involving $b$ vanish, and the displayed linear coefficient is nonzero. This leaves at most one $z$ per choice of ordered directions and hence a locus of dimension at most two.

Avoiding their closures and the tritangent planes leaves only good zeros.

**Degree and smoothness.** Over the open set of smooth planes in the dual projective space the pairs $(H,\text{flex line})$ form a finite étale cover of degree twelve. This follows either from the flex torsor or from the coset description in §1. For each such pair the point $z$ giving (3), if it exists, is unique. To see this, make the restriction to the line $Ax^3+Dy^3$ with $AD\ne0$. A transverse lift of the third coordinate vector is unique up to scale after making both coefficients of $tx^2,ty^2$ zero by translation in $x,y$. Write the two remaining quadratic-in-$t$ coefficients as $t^2(ax+by)$. The Hessian at $t=0$ is
\[
 72ADxy(ax+by)-6M^2(Ax^3+Dy^3).
\]
Vanishing at the three distinct roots is equivalent to $a=b=0$. In particular the lift gives $S\subset W$, and $C\ne0$ because otherwise the section would be singular at $z$. On the open where $M\ne0$ one recovers (2).

This identification holds for the schemes on these open sets. One can choose the binary coordinates étale-locally by ordering the distinct factors of the binary cubic and normalizing the three points of $\mathbf P^1$. In the reverse direction the two isotropic directions of a nonsingular quadratic can also be chosen étale-locally. The coordinate eliminations just made require only units. In the diagonal binary cubic the two Hessian directions are its coordinate axes, agreeing with the two isotropic directions in (3). Uniqueness thus identifies the two constructions, including over infinitesimal bases. The good incidence is smooth of dimension three where nonempty.

With $h=c_1(\mathcal O_G(1))$ the universal sequence gives $c_1(\mathcal S^\vee)=h$ and $c_2(\mathcal S^\vee)=h^2$. Hence
\[
 c_2(\mathcal S^\vee(2))=h^2+2h^2+4h^2=7h^2 .
\]
In particular (2) has a zero for every $z$ off $X$, since a nowhere-vanishing section would give zero top Chern class. The projection to general $z$ is dominant with zero-dimensional generic fibre by the dimension calculation. It is proper there by the Grassmannian construction. The zero scheme on a general such $G$ has length seven by the [top Chern class formula](https://stacks.math.columbia.edu/tag/0FA8), and shrinking the target gives a finite étale map by generic smoothness. Geometric integrality follows from the transitivity in §5 below.

In particular one can find a suitable rational $z$ by enumeration and exact elimination, testing for length seven, reducedness and the good conditions. Factor the finite algebra. The sum of the residue degrees is seven, so at least one is prime to three. Alternatively Hilbert irreducibility gives a single degree-seven field.

## 3. Local conditions on all seven branches

**Any prescribed finite set.** Suppose $X(k_v)\ne\varnothing$ for $v$ in a finite set. For each $v$ choose a local point $P$ off the 27 lines, possible by smooth local density. Over every extension $L/k_v$ of degree at most seven, each $L$-plane through $P$ has a smooth $L$-point on its section. This is $P$ unless the plane is tangent. The tangent section is an irreducible singular plane cubic since $P$ is on no line. Projection from its rational singular point makes it rational, with smooth points over the infinite field $L$.

The planes with a smooth local point form an open set in the local topology, by the implicit function theorem. The incidence of a point and a plane is closed in a product of compact projective spaces. Projecting the complementary closed incidence shows that every plane through any $z$ sufficiently close to $P$ still has a smooth local point. There are only finitely many isomorphism classes of extensions of a fixed local field of bounded degree. Intersect their neighborhoods on $\mathbf P^3(k_v)$. Weak approximation, also with Hilbert irreducibility if a field is desired, now meets all these conditions. This enforces (1) locally above the given places on **every** branch, without making an assumption about primes.

**Unprescribed good primes.** Exclude finitely many primes, including 2, 3 and primes of bad reduction or degeneration of the line configuration. Over a finite residue field a reduced plane cubic has a smooth rational point unless it consists of three lines cyclically permuted by Frobenius. In fact a smooth cubic has a point by Hasse, an absolutely irreducible singular one has rational normalization and at most two points removed, and a rational line component has at most two intersections to avoid. For a nonconcurrent triangle cyclically permuted there is no rational point at all, since a rational point would lie on all three lines. A concurrent triple can instead have a rational singular point and needs separate analysis.

Consequently outside this finite set a local failure on a branch can occur only if its reduction plane is a tritangent of the indicated kind. All the reduction planes contain the reduction of $z$. If the reduction of $z$ avoids every geometric tritangent, Hensel lifting suffices for all the branches. This argument uses proper specialization of the planes and does not require the degree-seven map to have good reduction at $z$.

Here is a converse for nonconcurrent triangles. Over the field of a tritangent $H_0$ the incidence (2) has an étale branch over the general point of $H_0\subset\mathbf P^3_z$, with reduction plane $H_0$ itself. The following verification uses geometric coordinates; the branch point in the fibre is intrinsic, given by $S=W\cap H_0$ in vector notation.

Write $F|_{H_0}=x_1x_2x_3$, and choose $z$ off the three lines. Rescale to $z=(1,1,1)$ in $H_0$ and renormalize $F$. Write $F=x_1x_2x_3+tQ(x)+O(t^2)$, with $t=0$ on $H_0$. Smoothness of $X$ gives $Q(e_i)\ne0$ at all three vertices. The Fourier coordinates in which $z$ is the last axis put the product into the form $x^3+y^3+s^3-3xys$. Thus $S$ is a zero of (2) with nondegenerate binary quadratic and three distinct binary roots. This calculation also works when the triangle is nonsplit, by extension and descent.

A first-order motion of $H_0$ through fixed $z$ is $t=\epsilon\sum a_i x_i$ with $\sum a_i=0$. If it stays in (2), then in a moving basis it is of shape (3). Its three first-order smoothing values at the original vertices must therefore agree in the chosen normalization. Indeed the vertices in Fourier coordinates have the four monomials $x^3,y^3,s^3,xys$ all equal to the same scalar, independent of the vertex when starting with the three coordinate vectors $e_i$. A first-order change of basis contributes zero at a singular point. In the original coordinates these three values are $a_iQ(e_i)$. Hence the motion vanishes provided
\[
 \sum_i Q(e_i)^{-1}\ne0 .
\]
Before rescaling $z$ this condition is $\sum_i (z_i^2 Q(e_i))^{-1}\ne0$ up to a common nonzero scalar, so it holds on a nonempty open of $H_0$. The plane determines $S$ uniquely via $W\cap H_0$, and the two equations on the smooth two-dimensional Grassmannian now have invertible derivative. This proves the étale assertion.

It follows that if a rational $z$ reduces to this open on a residue-rational tritangent with Frobenius cycling the three nonconcurrent lines, Hensel gives a degree-one local branch with no point on its section. For a specialization giving one septic field this prevents the mark from lying in the Selmer group. For a reducible algebra it excludes the affected factor only.

When $X$ has no geometric Eckardt points these give an exact criterion at unprescribed good primes outside a codimension-at-least-two exceptional locus in $\mathbf P^3_z$. Remove the pairwise intersections of tritangent planes and the closed exceptional subsets in the preceding derivative calculation on each plane. A rational reduction of $z$ now lies on at most one tritangent, which is necessarily residue-rational. If its lines are not cyclically permuted, no power of Frobenius cycles them. All residual plane sections on all branches then have a smooth rational point over the respective residue fields. If its lines are cycled the preceding obstruction applies. Equivalently the conditions away from this exceptional locus concern Frobenius at divisors of the tritangent linear forms evaluated at $z$, interpreted over their fields of definition. A finite collection of local neighborhoods does not impose those conditions at all new primes.

## 4. Varying covers and the quantifiers in termination

A positive criterion with an actual converse is available if the centre is allowed to move over bounded extensions. The following are equivalent.

1. $X(k)\ne\varnothing$.
2. Over some extension of degree $1,2,4$ or $8$, there is a centre in the good open of §2 and a rational zero $S$ of (2) whose class $b$ is zero.
3. Over such an extension there is a good pair $(z,S)$ with $b$ Kummer.

The implications from 2 to 3 and 3 to 1 follow from (1) and prime-to-three descent. For the remaining implication one may use the Zariski density of rational points on a pointed smooth cubic surface by unirationality, as recalled after [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/pdf/2609.15930#page=2). Over the smooth planes consider the incidence of a flex $P$ and a flex line containing it. The geometric monodromy in §5 acts transitively on these flags, so the good open of §2 pulls back to a dense open of this threefold. Forgetting the line is finite, so outside a proper closed subset of the incidence of $(P,H)$ every one of the four choices gives a good pair.

The projection of $(P,H)$ to $X$ is dominant. For a general $P$ off the lines the two isotropic directions of the quadratic tangent form give two lines of triple contact with $X$. A general plane through either one cuts out a smooth cubic by Bertini away from the base point and transversality there. Conversely any smooth plane section flexed at $P$ uses one of these two directions. Thus over a general $P$ the fibre is open in two projective lines, and the discarded closed subset of dimension at most two has at most finite fibre there. Choose such a $P$ rational. A direction requires degree at most two, and then a plane can be chosen over this field since the parameter line has only finitely many exclusions. Of the four flex lines through $P$ one has orbit size prime to three, necessarily 1, 2 or 4. Over its field $P$ is a rational member of the selected triple, so $b=0$.

This bounded-degree equivalence supplies no height bound on $(z,S)$ or its field. Conversely a generic Kummer solution over a generically finite cover of a rational parameter space of degree prime to three would already imply $X(k)\ne\varnothing$. Indeed spread out the point and specialize a finite flat fibre of that degree above a rational parameter in the good open. At least one residue degree is prime to three. The argument works also for successive covers of such degrees and in particular for the cover in §2. Changing to an auxiliary family over a curve of positive genus changes this argument if the base has no zero-cycle of degree prime to three.

## 5. A fixed plane pencil and the obstruction to flex packets

First take any field $K$ of characteristic zero. Assume $M$ is irreducible and $\alpha\ne0$. Then the affine Galois image on the nine flexes contains the full translation group $M$. Indeed its pure translations are a submodule. If zero, the cocycle factors through the linear image $G\subset\mathrm{GL}_2(\mathbf F_3)$. Now $H^1(G,M)=0$. This is averaging if $3\nmid |G|$. Otherwise $G$ contains a transvection and by irreducibility a conjugate with another fixed line. In a basis along these lines the two cyclic groups are the upper and lower elementary groups. Thus $G$ contains $\mathrm{SL}_2(\mathbf F_3)$ and its central $-1$, which forces vanishing of $H^1$ by comparing the cocycle at $(-1)g$ and $g(-1)$. This proves the assertion. Any subgroup of index prime to three contains all translations, since they form a normal 3-subgroup. In particular no nonempty proper subset of the flexes becomes stable on any such cover.

**A general pencil on every $X$.** Over the algebraic closure take a general line meeting $X$ transversely and blow up the three base points of the planes through it. A general pencil has twelve irreducible nodal singular members. Indeed tangent planes along the rank-drop locus of the quadratic tangent form or containing a line of $X$ lie in dimension at most one in the dual space. Away from those loci a singular section has just one ordinary node. The general dual line meets the dual surface transversely there. The Euler number of the blown-up surface is $9+3=12$ and each such fibre contributes one.

The resulting rational elliptic surface has three disjoint exceptional sections $O,P_1,P_2$. With $O$ the origin there is no nonzero geometric torsion, since all fibres are irreducible. The geometric linear monodromy on $M$ is generated by transvections at the nodal fibres. An invariant line would be fixed pointwise by all of them, giving torsion. Thus the image is $\mathrm{SL}_2(\mathbf F_3)$ by the preceding elementary matrix argument and the Weil pairing. The hyperplane divisor on the generic plane cubic is $O+P_1+P_2$. A rational flex over the geometric function field would require $P_1+P_2$ to be three times a section. The height pairing gives heights 2 for the two sections and cross pairing 1, so their sum has height 6. A third would have height $2/3$, impossible because every nonzero section has height $2+2P\cdot O$ here. See [Schütt–Shioda, §§7 and 11](https://arxiv.org/pdf/0907.0298#page=51). The affine image is therefore the entire affine special linear group. This transitivity on flex lines and flags persists over the full smooth-plane open, proving the assertions of §§2 and 4.

**Any input-dependent pencil.** Suppose $X(k)=\varnothing$ and the pencil is defined over a constant field $k'/k$ of degree prime to three. The base line meets $X$ in one reduced orbit of length three. Otherwise it is contained in $X$ or yields a point over degree prime to three. These are both excluded by descent. The generic cubic over $K=k'(s)$ has no point by specialization, so $\alpha\ne0$.

Here is a monodromy version of the geometric test in the project's continuation/C21/section-criterion.tex. All fibres after the three blowups are reduced strict transforms since the base line is transverse. The possibilities and their projective inertia on the four directions of $M$ are
\[
\begin{array}{c|c|c|c}
\text{type}&\text{plane section}&e&\text{permutation}\\ \hline
 I_1&\text{node}&1&(3)(1)\\
 I_2&\text{line and transverse conic}&2&(3)(1)\\
 I_3&\text{triangle}&3&1\\
 II&\text{cusp}&2&(3)(1)\\
 III&\text{line and tangent conic}&3&(2)(2)\\
 IV&\text{concurrent lines}&4&(3)(1)
\end{array}
\]
For the inertia calculation reduce the standard Kodaira matrices modulo 3. For $I_n$ use the upper unipotent matrix with entry $n$. For $II,III,IV$ use the matrices
$\left(\begin{smallmatrix}1&1\\-1&0\end{smallmatrix}\right)$,
$\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$,
$\left(\begin{smallmatrix}0&1\\-1&-1\end{smallmatrix}\right)$
up to conjugation or inversion. See [Kodaira monodromy, Table 1](https://arxiv.org/pdf/1508.01193#page=26). Every type except $I_3$ occurs in orbits of size divisible by three. For $I_1,II,III,IV$ use the unique singular point, and for $I_2$ the unique line component, over the field of the parameter.

If there is a geometrically invariant direction, its generator has at worst a sign character on the geometric base. Type $III$ is impossible because there is no eigenline, and only $II$ acts by a negative sign on the line. A nontrivial sign must ramify somewhere on $\mathbf P^1$, at an even number of places. The number of $II$ fibres must then be a positive multiple of six, hence exactly six by the Euler number. All fibres are then smooth or cuspidal and $j$ has no poles, so $j=0$.

If the sign is trivial there is a nonzero geometric section of order three. By the height formula its local corrections sum to at least two. The component groups of orders one or two give zero corrections for 3-torsion, and $I_3,IV$ each contribute at most $2/3$. Thus at least three fibres consist of three lines. In each such plane every base point lies on exactly one component by transversality, and a component cannot occur in two members. All three base points are therefore Eckardt points. Such an axis is called trihedral.

It follows that **unless the axis is trihedral or there are six cusps with $j=0$**, the geometric linear action is irreducible. The arithmetic affine argument above excludes even a single nonempty proper stable subset of flexes over an arbitrary degree-prime-to-three parameter cover. It applies to each pencil separately and imposes no genericity assumption on the input surface.

## 6. What choosing only a 3-isogeny leaves

In the irreducible case above, the geometric projective image lies in $A_4$ by the Weil pairing. It is transitive on the four directions. Indeed a nontransitive action without a fixed point would have two orbits of size two and image of order two in $A_4$. Then only $III$ and $I_3$ could occur. The Euler number requires four such fibres altogether, with the number of $III$ a positive multiple of three, hence three. The product of their three identical projective involutions cannot be the identity. This proves transitivity.

Let $B$ be the smooth projective normalization of the degree-four direction cover, and let $b_0$ count the geometric singular fibres other than $I_3$. Each contributes two to total ramification, so Riemann–Hurwitz gives
\[
 g(B)=b_0-3.
\]
For a general pencil $g(B)=9$. In the arbitrary irreducible case $b_0$ is a multiple of three. Thus $g(B)\ge3$ unless $b_0=3$. In the latter case the three fibres are of a single type. Three $I_1$ require three triangles as well, giving a trihedral axis. Three $IV$ also give such an axis. Three $I_2$ require two triangles, and their line components meet the three base points once each by Galois transitivity. This again gives a trihedral axis. A trihedral axis gives invariant 3-torsion since its three base points are flexes on the generic member by the tangent-plane sections. Therefore the only possible exceptions in the irreducible case are
\[
 3II+2I_3,\qquad 3III+I_3.
\]
Both give a tritangent plane over an extension of degree at most two of $k'$. Outside these configurations a curve of geometric genus at most one cannot dominate $B$, and hence cannot supply the generic isogeny by a parameter change. This obstruction concerns a **fixed** pencil. Section 2 varies the planes and their flex lines together.

For clarity, a direction $U$ over the field $K_U$ of one of the four directions does not itself lift $[C]$ to $H^1(K_U,U)$. Write $\phi_U:E\to E/U$. By exactness the necessary and sufficient condition for some such lift is
\[
 (\phi_U)_*[C]=0\quad\text{in }H^1(K_U,E/U).
 \tag{4}
\]
This is equivalent to a point on the quotient torsor $C/U$. Condition (4) survives as the exact test even if further extensions of degree prime to three are allowed, by restriction and corestriction on this 3-torsion class. There are at most four fields to check, omitting orbits of degree divisible by three. A lift of the particular flex class $\alpha$ to $H^1(K_U,U)$ is stronger. It asks for a fixed coset in the affine space of flexes modulo $U$, already excluded in the irreducible case. Any different lift of $[C]$ changes $\alpha$ by a full 3-Kummer class over $K_U$. Neither (4) nor this correction can be inferred from the existence of $U$ alone.

## Termination boundary

The degree-seven construction gives genuine first classes over bounded-degree fields and simultaneous local control at any prescribed finite set. It does not show that any of those classes is locally Kummer everywhere, much less globally Kummer. The tritangent calculation identifies additional local requirements. Even after obtaining a Selmer class, one must kill its actual image in the Tate–Shafarevich group or otherwise decide the global test. Finiteness or a decision procedure for each individual section does not bound how many centres need testing. The bounded-degree converse in §4 gives no bound on their heights and no finite certificate of failure for all centres. Thus these results give a uniform construction and precise obstructions, not a general decision procedure.
