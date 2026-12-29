> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Height descent for arbitrary smooth cubic surfaces

Let $X=(F=0)\subset\mathbf P^3_{\mathbf Q}$ be smooth with $F$ primitive integral. Put $H=-K_X=\mathcal O_X(1)$. Write $h$ for the absolute logarithmic projective height with sup norms, and $h_{\min}$ for its minimum on $X(\mathbf Q)$ when that set is nonempty. The height of a tuple of forms is the joint projective height of all coefficients.

**Status.** I do not obtain a general termination theorem. I get an equivalent bound involving birational maps on the rank-one part, a uniform obstruction to descent by families of rational maps, and the precise loss in a short-line descent to quadratic points. The obstruction concerns arbitrary high points. It does not say that a least rational point must be one of the obstructed points.

## 1. A height criterion using arbitrary-degree Cremona systems

A rational line gives a rational point. In its absence any rational point on a geometric line is an intersection of two distinct conjugate lines. This is a finite computable test. Set these cases aside.

Suppose $\operatorname{Pic}(X)$ has rank one. Its generator is $H$, since a geometric line pairs to one with $H$ and the geometric Picard group is torsion free. A birational self-map has, after removal of fixed divisors, a moving system in $|dH|$. One can represent it by a tuple of four rational degree-$d$ forms on $\mathbf P^3$ since restriction to $X$ is onto. For **any** such tuple defining a nonautomorphism, of joint log height $b$, one has
$$
 h_{\min}\ \le\ 12 b/d+2T_F+\log(6\|F\|_1),\qquad
 T_F=\log\|F\|_1+21\log 4.                                      \tag{1}
$$
Here $\|\cdot\|_1$ is the sum of absolute coefficients. In particular, the system itself guarantees the existence of a rational point.

**Proof.** Blow up the base points including infinitely near points, over an algebraic closure, and use total transforms of exceptional curves. The pullback of $H$ from the target is $dH-\sum_i m_i E_i$. Its square and its pairing with the canonical divisor give
$$
 \sum_i m_i^2=3d^2-3,\qquad \sum_i m_i=3d-3.
$$
Degree one gives an automorphism. For $d>1$ some $m_i>d$ by subtraction. The order of a strict transform at a point above an earlier point is at most the previous order, by restricting to the exceptional curve. Thus one can take a proper base point $Z$ of multiplicity $m>d$. Its orbit has size $e\le2$ since $em^2\le3d^2-3$.

Clear the tuple to jointly primitive integral forms. Pick one nonzero on $X$ as $G_1$ and pick $G_2$ as a linear combination with coefficients in $\{0,\dots,3d\}$ sharing no geometric curve component with $G_1$ on $X$. The first section has at most $3d$ components, each giving a proper linear condition to avoid. Their product does not vanish on the whole grid. At every conjugate of $Z$ the local intersection multiplicity of $G_1,G_2$ is at least $m^2$.

For completeness, form the homogeneous resultant $R(U)=\operatorname{Res}(F,G_1,G_2,\sum U_i X_i)$. It is nonzero and integral, and over a splitting field factors into the linear forms $U\cdot z$ for the intersection points with their local multiplicities $n_z$, times a scalar. Its logarithmic Mahler measure bounds $\sum_z n_z h(z)$ from above. Indeed, Jensen's formula applied in a variable of maximal coefficient bounds the Mahler measure of a linear form from below by its log sup norm. At finite places Gauss multiplicativity and integrality bound the sum of log norms by the negative log norm of the scalar. The product formula cancels that scalar. This step includes all nonarchimedean denominators.

The dense case of [Sombra, Lemma 1.3](https://arxiv.org/pdf/math/0211449#page=2), applied on $|U_i|=1$, now gives
$$
 em^2h(Z)
 \le d^2\log\|F\|_1+3d\log\|G_1\|_1+
     3d\log\|G_2\|_1+3d^2\log4
 \le 6db+d^2 T_F .
$$
For the last estimate, $4(3d+1)\binom{d+3}3\le4^{3d}$. If $e=1$, $Z$ already bounds $h_{\min}$. If $e=2$, its conjugate line has a rational third intersection. In vectors $z,\bar z$ the third point is
$$
 (\nabla F(\bar z)\cdot z)\,z-(\nabla F(z)\cdot\bar z)\,\bar z .
$$
The excluded rational-line case guarantees this vector is nonzero. It has bidegree $(2,2)$, with sum of absolute coefficients in each coordinate at most $6\|F\|_1$, so its height is at most $4h(Z)+\log(6\|F\|_1)$. This proves (1).

**Equivalence.** Let $b_*(X)$ be the infimum of $b/d$ over the systems above, empty infimum $+\infty$. Any rational point $P$ off the lines gives a Geiser involution by the same third-point formula with one argument fixed at $P$. The quadrics have no fixed curve since the only base point on $X$ is $P$. This yields
$$
 b_*(X)\le h_{\min}+\tfrac12\log(6\|F\|_1)
$$
when $X$ is soluble in the remaining case. Hence deciding solubility on this rank-one class is equivalent to computing a bound for $b_*(X)$ **only on soluble inputs**, with arbitrary finite output allowed in the negative case. A bound implies finite point search via (1), even without any bound on the degree of the system. Conversely, after a decision one can search for a point in the positive case. The quantities in (1) may be rounded upward throughout. In particular an algorithm cannot gain a small normalized coefficient height merely by writing a birational map as a longer word.

## 2. Simultaneous obstruction to moving rational maps

This result does not require Picard rank one. Suppose $X(\mathbf Q)\ne\varnothing$ and $X$ has no rational line. There is a Zariski-dense sequence of rational points $P$ with $h=h(P)\to\infty$ having the following property. For **every** nonconstant rational self-map $\psi$ defined at $P$, represented by forms of degree at most $h^{1/5}$ and joint log coefficient height at most $\sqrt h$, one has
$$
 h(\psi(P))\ \ge\
 \begin{cases}
 h & \text{for automorphisms},\\
 (4/3-o(1))h & \text{otherwise}.
 \end{cases}                                                       \tag{2}
$$
The error is uniform over the maps. In rank one the factor $4/3$ improves to $2$. In particular a finite list, or even an adaptive choice within these degree and height ranges, cannot shrink every sufficiently high rational point. Here and below maps are defined over $\mathbf Q$.

### A secant parametrization with finite fibers away from its base points

Use rational density from [Kollár, Theorem 1 and §6](https://arxiv.org/pdf/math/0005146). Take general rational $A,B$ off all lines. Their tangent planes $\Pi_A,\Pi_B$ avoid $B,A$ respectively. Their line has a distinct third point $Q_0$ off the 27 lines. These are open conditions on pairs and are nonempty by taking a general secant over the algebraic closure. The plane sections $C_A,C_B$ are irreducible rational cubics with respective unique singularities $A,B$. Indeed, a reducible tangent cubic would have a line through its singularity, since otherwise the remaining conic would be singular there. Projection from the singularity gives each normalization over $\mathbf Q$.

Take third intersection on these two normalizations,
$$
 \phi:\mathbf P^1\times\mathbf P^1\dashrightarrow X .
$$
Its displayed coordinates have bidegree $(6,6)$. Their common zeros occur only for coincident arguments or when the joined line lies on $X$. There are finitely many such pairs since the planes are distinct and neither cubic contains a line.

We check that no curve maps to a point $Q$ off the base locus of the parametrization. First consider pairs with one argument fixed. With that argument $U\ne Q$ the other belongs to the fixed line $UQ$, giving finitely many choices. If $U=Q$, the other argument lies in $\Pi_Q$. This cannot contain the other cubic. For instance $\Pi_Q=\Pi_B$ would force $Q=B$ by the unique singularity, contrary to $B\notin\Pi_A$.

If both arguments move, then $Q$ is outside both planes. Indeed, if $Q$ were in $\Pi_A$, the moving second argument would also have to lie there. Central projection from $Q$ is therefore a linear isomorphism between the two planes, carrying $C_A$ to $C_B$. It sends their singular points to each other, so $Q=Q_0$. Write $\Pi_B=(\beta=0)$. On $\Pi_A$ the quadratic
$$
 \beta(Q)\nabla F(U)\cdot Q-\beta(U)\nabla F(Q)\cdot U
$$
vanishes on $C_A$, hence identically. For any $U\in\Pi_A\cap\Pi_Q$ we obtain $\nabla F(U)\cdot Q=0$. All vectors of $\Pi_Q$ are combinations of such $U$ and $Q$, as $Q\notin\Pi_A$. The expansion $F(U+tQ)=F(U)$ on that plane now makes its cubic section a union of lines through $Q$ over the algebraic closure. This contradicts the choice of $Q_0$. Thus the parametrization is quasi-finite on its domain and consequently dominant.

For a generic fixed first argument $U$ the second cubic maps birationally to a curve in $|2H|$. Indeed the Geiser involution at $U$ gives the inverse at general points. The restriction has degree six, since its quadrics have no base point on $C_B$. Its image is contained in the quadric section given by $\beta$ applied to the Geiser coordinates. That quadric section has degree six, so the image is the entire section. The other ruling gives the same class.

### Pullback degrees and the graph

Let $D_\psi$ be the moving pullback of a hyperplane, after removing fixed components. Set $a=H\cdot D_\psi$. For a nonautomorphism, $a\ge4$. If $\psi$ is dominant, resolve it by $\pi:Y\to X$ and $f:Y\to X$. The ramification formula gives $D_\psi\sim H+\pi_* R_f$ since $K_X=-H$. Equality $a=3$ therefore gives $D_\psi\sim H$, and four independent hyperplane sections then give a projective automorphism. For curve image the degree of the image is at least two, since a line image would be rational. The moving fibers have degree at least two because the surface has only finitely many geometric lines. Their product gives $a\ge4$. In rank one $a$ is a multiple of three, giving $a\ge6$.

With degree-$d$ input forms, the raw composition $\psi\phi$ has bidegree $(6d,6d)$. After canceling its common divisor it has bidegree $(m,m)$ with $m=2a\le6d$. In fact a general ruling avoids the finitely many preimages of the indeterminacies of $\psi$, and its image has class $2H$ by the preceding argument.

Let $D$ tend to infinity through positive integers, set $n=100D$, and take the graph
$$
 \Gamma_n:\quad t\longmapsto(t,\tau_n(t^n)).
$$
The $\tau_n$ can be taken from a fixed finite collection in $\operatorname{PGL}_2(\mathbf Q)$ so the graph avoids every base point of $\phi$. For each base point one excludes a single linear equation in the four matrix entries, and one also excludes the determinant quadric. A grid of side greater than the sum of these degrees suffices for every $n$.

The restriction of $\phi$ to the graph has degree $6(n+1)$. For $d\le D$, the primitive biform system for $\psi\phi$ restricts to a binary system of degree $m(n+1)$ before removing base points. The common divisor on the graph has degree at most $2m^2$. To see this, take two general members of the biform system. They have no common component and intersection number $2m^2$. At each base point on the smooth graph their local intersection ring surjects onto its quotient on the graph, of length at least the common vanishing order. The graph cannot be a component of any nonzero member since $n>m$. Thus the reduced degree satisfies
$$
 k\ge m(n+1)-2m^2 .                                                 \tag{3}
$$
The right side increases for $m\le6D$. Its lower bound at $m=8$ is $8(n+1)-128$. In rank one for a nonautomorphism take $m=12$ instead.

### Heights and common factors

Take a positive integer $t_D$ with $\log t_D=D^4/1000+O(1)$. Put $P_D=\phi(\Gamma_n(t_D))$. The binary coordinates of $\phi\Gamma_n$ have bounded integer coefficient norms because substitution of $t^n$ only changes exponents and there are finitely many $\tau_n$. It follows that
$$
 h(P_D)=6(n+1)\log t_D+O_X(n\log(n+2))=(0.6+o(1))D^5 .
$$
The implied constants may depend on the fixed parametrization. These points eventually avoid any fixed proper closed subset of $X$. Pull back a fixed hypersurface equation not identically zero on $X$. Its bidegree on the parameter surface is bounded, so its restriction to the graph is nonzero for $n$ large. For $n$ larger than its first degree, the coefficients after substituting $t^n$ belong to a fixed finite set, including after the finitely many choices of $\tau_n$. The ordinary root bound excludes $t_D$.

Here is an explicit justification of the height estimate and its uniform version. If the defining tuple of $\psi$ has log height $b$, the raw binary coordinates on the graph have degree $M=6d(n+1)$ and joint integer log coefficient bound $b+O_X(d+\log(d+1))$. After removing a primitive common binary divisor, Gauss's lemma and the univariate factor bound give log coefficient bound
$$
 B\le b+O_X(M+1).
$$
Indeed a degree-$M$ factor has sup norm at most $2^M$ times its Mahler measure, and the complementary integral factor has Mahler measure at least one. One dehomogenizes after separating powers of the variable at infinity.

For base-point-free binary forms of degree $k\ge1$ and coefficient bound $e^B$, their value at any rational argument $t$ has height at least
$$
 k h(t)-O\big(k(B+\log(k+2))\big).                                  \tag{4}
$$
Choose two coprime integer combinations with coefficient multipliers bounded by $k+1$ by avoiding the at most $k$ roots of a first nonzero form. For a fixed number of coordinates the height of the two values is at most the height of the full tuple plus $O(\log(k+2))$. The adjugate of the binary Sylvester matrix expresses the nonzero resultant times either coordinate power of degree $2k-1$ as a combination of the two forms with degree-$k-1$ multipliers. The cofactors have log norm $O(k(B+\log(k+2)))$. At coprime integer coordinates of $t$, the gcd of the two values divides the resultant. Applying the archimedean bound to the larger coordinate and dividing by this gcd proves (4). This also proves the preceding estimate for $P_D$ by using $B=O_X(1)$ before any composition.

For $d\le D$ and $b=O_X(D^{5/2})$, (4) loses only $O_X(D^{9/2})=o(h(P_D))$. Combining (3) and (4) proves the nonautomorphism part of (2) at $P_D$, with room in the degree bound because $h(P_D)^{1/5}<D$ eventually. At points where the original map is defined one may always evaluate the reduced restriction by separatedness.

Finally choose $P$ of minimum height in the finite $\mathbf Q$-automorphism orbit of $P_D$. Finiteness follows from the action on the lines. An element fixing every line fixes their intersection points, hence every line pointwise, and three pairwise skew lines then force a scalar. All automorphisms are projective by anticanonicality. Thus this replacement changes log height by $O_X(1)$, and precomposition by the relevant automorphism adds only $O_X(d+\log(d+1))$ to $b$. The sequence remains Zariski dense and the automorphism case of (2) follows.

**Zero-cycle variant.** On rank-one $X$ the same proof for a nonconstant map to any fixed projective space gives $a\ge3$, hence output height at least $(1-o(1))h$. Applied to Chow coordinates of an effective cycle of fixed degree, this bounds its **total** absolute log height. For the Chow polynomial, finite-place Gauss norms multiply, and the archimedean comparison between the norm of a product of linear forms and the product of their norms costs a bounded factor in fixed degree. Thus replacing a single output point by a bounded algebraic cycle does not give uniform contraction of its total height under the same complexity restrictions.

## 3. A genuine half-height construction and its cost

Use the absolute multiplicative height $\mathcal H$ with Euclidean norms at infinity and sup norms at finite places. The two choices of log height differ by at most $\log 2$ in $\mathbf P^3$. Write $p=\mathcal H(P)$ for a rational point and $\ell=\mathcal H(L)$ for the Plücker height of a rational line through it. Let $g_L$ be the content of $F$ in a saturated integral basis of $L$.

For $L\not\subset X$ and its three intersections $P_i$ counted with multiplicity, there is an exact identity
$$
 \prod_{i=1}^3\mathcal H(P_i)= A_F(L)\ell^3/g_L,\qquad
 0<A_F(L)\le e^{3/2}\|F\|_1.                                     \tag{5}
$$
Here $A_F(L)$ is $e^{3/2}$ times the exponential of the mean of $\log|F|$ over the complex unit sphere in the two-dimensional vector space of $L$. To verify it, write the restricted cubic as a scalar times the three determinants against the root vectors in a basis of $L$. At finite places the saturated basis is isometric for sup norms and Gauss multiplicativity produces $g_L^{-1}$. At infinity converting each determinant to orthonormal coordinates divides it by $\ell$. The mean log absolute value of a unit linear form on the complex unit sphere in dimension two is $-1/2$, since its squared modulus is uniform on $[0,1]$. The scalar disappears by the product formula. Over a number field the same proof gives the upper bound in (5) with $g_L$ omitted, by choosing a local saturated basis at every finite place.

The projection of $\mathbf Z^4$ perpendicular to the primitive vector $P$ has rank three and covolume $1/p$. Minkowski gives a nonzero projected vector of length $\ll p^{-1/3}$, hence a line $L$ through $P$ with $\ell\ll p^{2/3}$. For $P$ of least Euclidean height and $p$ larger than an effective input constant, the residual pair cannot split over $\mathbf Q$, since that would imply $p^3\ll_F p^2$. This includes tangency and repeated roots. Consequently it is a conjugate pair $Q,\bar Q$ with
$$
 q=\mathcal H(Q)\ll_F p^{1/2}.
$$
A rational line on $X$ was already excluded.

Let $K=\mathbf Q(Q)$, $\delta=\sqrt{|\operatorname{disc}K|}$ and $\theta$ the Hermitian angle between the conjugate projective vectors at infinity. The primitive integral binary quadratic defining the pair in the saturated basis has absolute discriminant $f^2\delta^2$ for a positive integer $f$. Factoring it over $K$, the same determinant calculation in degree two gives
$$
 q^2\sin\theta=\ell f\delta,\qquad
 p=\frac{A_F(L)\ell^2\sin\theta}{g_L f\delta}.                       \tag{6}
$$
In detail, if the factorization is $c\det(r,\cdot)\det(\bar r,\cdot)$, the absolute square root of its discriminant is $|c\det(r,\bar r)|$. The finite Gauss norms are one and $\ell$ converts the coordinate wedge to the actual wedge. Thus the short line satisfies $g_L f\delta\ll_F p^{1/3}$. Conversely every rational line through a least point with nonsplit residual pair has $\ell\gg_F \sqrt{p g_L f\delta}$. Returning by the conjugate secant gives exactly $P$, so the gain in absolute height is not a gain in rational height.

Repeat the short-line construction over $K$. The rank-three quotient of the Hermitian lattice $\mathcal O_K^4$ by its saturated rank-one submodule on $Q$ has real covolume $\asymp\delta^3/q^2$. Indeed the ambient covolume is $\asymp\delta^4$ and the submodule has covolume $\asymp\delta q^2$ by the ideal norm formula, including the coordinate ideal of a nonprimitive representative. In the rank-six real quotient Minkowski gives a $K$-line through $Q$ of absolute height at most
$$
 \ell'\ll q^{2/3}\delta^{1/2}.
$$
The archimedean projected lengths bound the relative height $\ell'/q$, since the finite quotient norms of an integral vector are at most one. If this is a contained line, one can handle it separately by its field of definition. Otherwise (5) yields a residual point $R$ of degree at most two over $K$ with
$$
 \mathcal H(R)\ll_F q^{1/2}\delta^{3/4}
 \ll_F p^{1/2}.
$$
In the worst allowed range $\delta\asymp p^{1/3}$ the second step has spent the exponent it gained. Even if the second pair splits over $K$, descending a nonrational $R$ by (6) gives only $\mathcal H(P')\ll_F\mathcal H(R)^4/\delta^3\ll_F q^2\ll_F p$ from these inequalities. The constants do not force strict improvement. A nonsplit pair may have degree four over $\mathbf Q$. The [degree-four theorem of Alexeev and Schreieder](https://arxiv.org/pdf/2609.15930#page=1) gives existence of a rational point, with no height contraction in that statement.

## 4. Direct tangents and plane sections

For primitive $P$ let $\Lambda_P$ be the lattice in $\nabla F(P)^\perp$ orthogonally projected perpendicular to $P$. It has rank two and covolume
$$
 \frac{\|\nabla F(P)\|_2}{p\,\gcd(\nabla F(P))}\asymp_F p .
$$
Smoothness gives the archimedean bounds by compactness, and an integral Nullstellensatz identity placing a fixed multiple of each coordinate power in the gradient ideal bounds the gcd. The constants are effective. For a primitive direction in this quotient, with integral lift $v$ and orthogonal projection $v_0$, put $B=\nabla F(v)\cdot P$. The residual intersection is represented by
$$
 Bv-F(v)P=Bv_0-F(v_0)P .
$$
The equality follows by expanding along $P$. Although $v_0$ may have a denominator, the left side is integral. The gcd is exactly $\gcd(B,F(v))$ since $P,v$ span a saturated rank-two lattice, and its prime divisors are precisely those where the restricted binary cubic vanishes identically. For least $P$ it follows that
$$
 \gcd(B,F(v))\ll_F\|v_0\|^3 .
$$
Minkowski gives only $\|v_0\|\ll_F\sqrt p$. For a congruence sublattice of index $M$ it gives $O_F(\sqrt{pM})$. A forced content $M$ therefore leaves the factor $p^{3/2}M^{1/2}$ in the upper bound relative to $p$. If the selected vector is imprimitive, dividing it by $k$ divides the residual vector by $k^3$, so the same ratio remains. This calculation limits that particular lattice estimate, without ruling out special correlations.

On a smooth plane section with line class $L$ of degree three, every degree-one combination of $P$ and $L$ is $P+n(3P-L)$. Its image under $Q\mapsto 3Q-L$ in the Jacobian is $(1+3n)(3P-L)$, so canonical height there is multiplied by $(1+3n)^2$. This includes symmetric divisor combinations from a single conjugate residual pair $L-P$. It gives no canonical contraction. A comparison constant with projective height would in any event depend on the plane.

**Remaining gap.** A proof using rational minimality alone could still exploit a special relation limited to least points. Section 2 leaves that possibility open. To turn Section 1 into termination one would need a computable upper bound for the normalized coefficients of some nontrivial birational system on each soluble rank-one input. None of the secant, tangent, or plane-section estimates supplies it.
