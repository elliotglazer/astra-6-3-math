> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# The first kernel and the marked section torsors of a cyclic pencil

Working proof for audit, 28 December 2026. Both the smooth second cubic and the one-node second cubic are treated. All statements concern arbitrary input surfaces in characteristic zero. No Birch–Swinnerton-Dyer input is needed for the lattice calculation.

## 1. Statement

Let $k$ be a number field, $X=(F=0)\subset\mathbf P^3$ smooth cubic and $G$ a cubic surface, either smooth or with exactly one ordinary double point $p$ off $X$. Use $G$ also for its equation. Assume $C=X\cap G$ smooth and transverse. Let
$$
 Y=\operatorname{Bl}_C\mathbf P^3,\quad
 W_t=(F(x)=t z^3G(x)),\quad
                    \pi:W_t\longrightarrow Y,\qquad t\ne0 .
$$
Here $z$ is an affine coordinate on a projective line. This is base change of the morphism $Y\to\mathbf P^1$ given by $F/G$. Write $D=X\amalg G\subset Y$ for the branch fibres. In the nodal case take the blowup $\widetilde W_t$ of the unique singular point when forming the intermediate Jacobian. In the smooth case use $W_t$ itself. Write
$$
        J=J(\widetilde W_t),\qquad
        B=\operatorname{Jac} C,\qquad
        A=\ker(\pi_*:J\to B).
$$
The norm on the resolution uses the composite to $Y$. Choose $\zeta=\zeta_3$ and let $\sigma:z\mapsto\zeta z$ act by pushforward. Put $u=\sigma-1$ and $\lambda=\sigma-\sigma^2$ on $A$. Their kernels agree, $\lambda^2=-3$ and $\lambda^\dagger=-\lambda$ for the restricted polarization. The kernel is defined over $k$ even when the operators require $k(\zeta)$.

Use the geometric Picard groups $P_X,P_G$ with coefficients in $\Lambda=\mathbf Z_{(3)}$. For singular $G$ this is the Cartier Picard group, equivalently the orthogonal complement to the exceptional $(-2)$-curve in the Picard lattice of the minimal resolution after localization. Write $d_X(a)=H_X\cdot a$ and $d_G(b)=H_G\cdot b$. Put $r(a,b)=a|_C+b|_C$, of degree $3(d_X(a)+d_G(b))$, and use additive notation for line bundles on $C$. Then

* $A$ is connected, of dimension $n=32$ for smooth $G$ and $31$ for nodal $G$. The full dimensions are $42$ and $41$. The restricted polarization has kernel $\pi^*B[3]$ and type $(1^{n-10},3^{10})$.
* There is a canonical $G_k$-module description independent of the scalar $t$,
$$
 M=A[u]\simeq
 \frac{\{(a,b,c)\in P_X\oplus P_G\oplus(\operatorname{Pic}\bar C\otimes\Lambda):
          d_X(a)+d_G(b)\in3\Lambda,\ 3c=r(a,b)\}}
      {\langle(3a',3b',r(a',b')),\ (H_X,-H_G,0)\rangle}.             \tag{1}
$$
The subgroup on $c$ alone is $B[3]$, carried to $A$ by $-\pi^*$. Its quotient is
$$
 N=\frac{\{(a,b)\in P_X/3\oplus P_G/3:d_X(a)+d_G(b)=0\bmod3\}}
                {\langle(H_X,-H_G)\rangle}.                         \tag{2}
$$
The dimension of $N$ is twelve or eleven respectively. The first symmetric pairing induced by the restricted polarization has radical exactly $B[3]$, and on $N$ is, up to the common sign convention,
$$
                  b((a,b),(a',b'))=a\cdot a'-b\cdot b'.              \tag{3}
$$
* For the class of sections of $x$-degree $d$ choose a rational norm coordinate $D_0\in\operatorname{Pic}^{3d-3}_{C/k}(k)$. If $G$ contains a rational triple $B_0=X\cap L$ on an axis $L$, one can take $(d-1)B_0$. Choose a geometric line $\ell$ on $X$, and a geometric class $\gamma\in\operatorname{Pic}^2\bar C$ such that
$$
                      3\gamma=D_0-(d-3)\ell|_C .
$$
Then the marked residual cocycle for the fixed-norm torsor under $A$, up to the uniform torsor sign, is
$$
               g\longmapsto\big((d-3)(g\ell-\ell),0,
                                               -(g\gamma-\gamma)\big).       \tag{4}
$$
In particular for $d=3$ it lies entirely in the twenty-dimensional radical. For $d=2$ it projects to the negative line-difference cocycle in (2). The choice of a line on $X$ for this expression is geometric and does not require a seed over $k$.

It is important to distinguish the kernel $A$ from $J/\pi^*B$. For $d=3$ the torsor in the latter quotient **already has a rational origin** for every $t$, without a norm coordinate. The kernel torsor of (4) still sees the division of $D_0$. For $d=2$ the quotient sees the projected line-difference class. The map $A\to J/\pi^*B$ kills $\pi^*B[3]$, so replacing the polarization by the principal one on the full $J$ does not by itself give a perfect first pairing on $M$.

## 2. The topology, including the nodal modification

We compute after a complex embedding. The two hyperplane classes on $W_t$ give degrees $(d,e)$ on curves, for $x$ and $z$ respectively. On $Y$ use $(d,e_Y)$ with the second entry the degree over the original pencil. Then
$$
 \pi_*:(d,e)\mapsto(d,3e),\qquad
 \pi^!:(d,e_Y)\mapsto(3d,e_Y).                                    \tag{5}
$$
Here $\pi^!$ denotes transfer, agreeing with pullback of curves in the smooth open. These are integral coordinates on $H_2$ for smooth $W_t$ by the Lefschetz theorem for the ample hypersurface of bidegree $(3,3)$ and for $Y$ by the blowup formula.

For nodal $G$ the only singularity of $W_t$ has local analytic equation
$$
                         q(x_1,x_2,x_3)=w^3
$$
with $q$ nondegenerate. This follows by using $G/F$ at $p$ and the Morse lemma. Blow up its origin. The exceptional divisor $E$ is a quadric cone and the blowup is smooth, including in the $w$-chart where the equation becomes $q(x')=w$. The link of the singularity is an integral homology five-sphere. Indeed a small regular neighbourhood of $E$ retracts to $E$, whose integral homology in positive degrees consists of the ruling line in degree two and the fundamental class in degree four. This follows also from contracting the negative section of the ruled resolution. In the relative homology sequence of the neighbourhood and its boundary the two middle maps from absolute to relative homology are isomorphisms by Poincaré–Lefschetz duality and $E\cdot\text{ruling}=-1$. This gives the assertion on the link.

Consequently $H_3(\widetilde W_t)\to H_3(W_t)$ is an isomorphism preserving intersections. At degree two the blowup merely adds a ruling generator, with intersection $-1$ against $E$. Compared to a smoothing the singular model has unchanged $H_2$ and loses two generators in $H_3$. Indeed the smoothing replaces the cone on the link by the Milnor fibre with two middle spheres, since the Jacobian algebra of the displayed equation has dimension two. Use the link homology and Mayer–Vietoris. Thus (5) holds on the singular model too. On the resolution we use the lift of a curve class with exceptional intersection zero. Sections disjoint from the singularity have precisely that lift. In particular the coordinate calculations do not treat extra components on the exceptional cone as new intermediate-Jacobian summands.

The node of $G$ has link $\mathbf{RP}^3$. After inverting two, $H_2(G)$ is the orthogonal complement to the exceptional root of its resolution by the same local intersection argument with square $-2$. Geometric Cartier divisors give this lattice. One may also use Weil divisors after inverting two, since the local class group at the ordinary double point is killed by two. The resolution is rational, with Picard rank seven. For example projection from the node realizes the resolution by blowing up the plane at the six intersections of its tangent conic and residual cubic, distinct since there are no further singularities. We obtain rank six on $G$ and $H_1(G,\Lambda)=0$.

The complete intersection $C$ has genus ten. The blowup formula gives $H_3(Y)=H_1(C)$ up to the Tate convention and $\operatorname{eu}(Y)=4+\operatorname{eu}(C)=-14$. For smooth $G$ the degree-three cover has
$$
        \operatorname{eu}(W_t)=3\operatorname{eu}(Y)-2\operatorname{eu}(D)
                         =-42-36=-78 .
$$
Thus $H_3(W_t)$ has rank $84$, or $82$ in the nodal case. It is torsion-free by duality and the freeness of $H_2$, and its intersection pairing is unimodular.

The resolution is rationally connected since it is fibred over a projective line with general fibre a smooth cubic surface. We use the usual intermediate Jacobian and its principal polarization. For the identification of geometric homologically trivial codimension-two cycles with this Jacobian see [Voisin, Theorem 2.21](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/voisingargnanovrai.pdf#page=26), using rational connectedness. For the functorial distinguished model and Galois equivariance of the algebraic Abel–Jacobi map see [Achter–Casalaina-Martin–Vial](https://arxiv.org/abs/1611.07471). All identifications asserted over $k$ below are induced by operations on geometric cycles.

## 3. A chain proof of the integral lattice and the quotient

Work over $\Lambda$ on the original, possibly singular, $W=W_t$. Put
$$
    V=H_3(W),\quad V_Y=H_3(Y),\quad
    P=\pi^! V_Y,\quad L=\ker(\pi_*:V\to V_Y),\quad Q=V/P .
$$
Use an equivariant triangulation for the action of order three, subdivided so the quotient triangulates $Y$ and a stabilized simplex is fixed pointwise. This is the ordinary finite-group triangulation of a compact semialgebraic pair. One can use a simultaneous triangulation respecting additional cycles. In each degree $C_*(W)$ consists of free orbits of three simplices and fixed simplices in $D$. Here and below $C_*$ denotes the chain complex with the displayed coefficients, distinct from the base curve $C$.

Let $K_*=C_*(W)^\sigma$, $I_*=u C_*(W)$. There are three exact sequences of complexes
$$
\begin{split}
  0&\to I_*\longrightarrow C_*(W)\xrightarrow{\pi_*} C_*(Y)\to0,\\
  0&\to K_*\longrightarrow C_*(W)\xrightarrow{u} I_*\to0,\\
  0&\to C_*(Y)\xrightarrow{\pi^!}K_*
                                    \longrightarrow C_*(D;\mathbf F_3)\to0 .
\end{split}                                                        \tag{6}
$$
In the last line transfer sums all lifts of a free simplex and takes three times a fixed simplex. It commutes with the boundary also at a fixed face of a free orbit. The last arrow extracts the fixed coefficients modulo three. Transfer on $H_3$ is the adjoint of projection for the intersection forms. This follows by representing complementary cycles in general position with intersections away from the branch divisor and the isolated singularity. In particular it agrees with the pullback on the intermediate Jacobians. We have $\pi_*\pi^!=3$ and $\pi^!\pi_*=1+\sigma+\sigma^2$.

The last sequence gives $H_1(K_*)=0$. The natural $H_2(K_*)\to H_2(W)$ is surjective by (5) and a line on $X$. Consequently $H_2(I_*)=0$ by the middle sequence. The first sequence now gives the integral surjection $V\to V_Y$. Thus $P$ is primitive by adjunction. These saturation assertions also hold integrally without localization, since any defect was killed by three. In particular $\pi^*:B\to J$ is an embedding and the kernel $A$ of the dual map is connected.

The lattices $L$ and $Q$ are dual by the unimodular form and $L=P^\perp$. They are torsion-free over the local Eisenstein ring $\Lambda[\zeta]$, with $\zeta$ acting by $\sigma$, since the trace acts by zero on each and they are $\Lambda$-free. They therefore have rank $n$ over that ring. There are inclusions
$$
        uL\ \subset\ uQ=uV\ \subset\ L\ \subset\ Q,\qquad
        Q/L\simeq V_Y/3V_Y,\qquad
                       uQ/uL\simeq Q/L .                            \tag{7}
$$
Here $L\to Q$ is induced by $V\to Q$ and $uQ$ maps back into $V$ canonically. Indeed the surjection to $V_Y$ carries $P$ onto $3V_Y$, and multiplication by $u$ is injective on $Q$. In particular $L/uQ$ has dimension $n-20$ over $\mathbf F_3$. The restriction of the principal polarization of $J$ to $\pi^*B$ is three times the principal polarization there. The complementary kernel is $A\cap\pi^*B=\pi^*B[3]$, giving the stated type. Equivalently the discriminant of $L$ is $3^{20}$ by (7).

### The explicit map to $L/uQ$

There is a surjection
$$
                 \ker(H_2(K_*)\to H_2(W))\longrightarrow L/uQ.       \tag{8}
$$
Namely for a fixed cycle $Z$ representing a kernel class choose $\Gamma$ with $\partial\Gamma=Z$ and take $[u\Gamma]$ modulo $uV$. This is well defined, since changing $\Gamma$ by a cycle changes the answer by $uV$ and changing $Z$ by a fixed boundary has no effect. Surjectivity follows from the first two sequences of (6). A class in $L$ comes from $H_3(I_*)$, and its lift as a chain under $u$ has fixed boundary. This also proves the local support assertion used below.

In degree two the third sequence gives
$$
       0\longrightarrow H_2(Y)\longrightarrow H_2(K_*)
                \longrightarrow H_2(D;\mathbf F_3)\longrightarrow0 .
$$
The left injection follows also by composing transfer with projection. By (5) the kernel on the left of (8) thus identifies with the subspace $d_X(a)+d_G(b)=0\bmod3$ of $H_2(D;\mathbf F_3)$. Indeed the transfer is injective on $H_2(Y)$ with cokernel detected by the first degree modulo three. These branch groups are exactly $P_X/3$ and $P_G/3$. One may take the representative
$$
              Z=i_{X,*}a+i_{G,*}b-\pi^!z,\qquad
           [z]=\big((d_X(a)+d_G(b))/3,0\big)\ \text{on }Y .          \tag{9}
$$
The class $(H_X,-H_G)$ maps to zero in (8). Intersect the fibres at zero and infinity with the same general hyperplane. The difference bounds the family of hyperplane sections along a path between the two values in the $z$-line. Its difference with the rotated family bounds over the region between the two paths. Equivalently the difference of the two hyperplane sections is a difference of linearly equivalent divisors on the hyperplane surface, and the indicated chain can be taken on it using a bounding two-chain on the parameter sphere. Paths can be chosen avoiding the finitely many singular members on this surface, with endpoints smooth there. The preimage of the bounding region gives a chain even when singular members occur in its interior, by the fundamental class of the surface with boundary. In the nodal case the hyperplane misses $p$.

The source in (8) has dimension thirteen for smooth $G$ and twelve for nodal $G$. The relation just killed is nonzero since $H_X$ has intersection one against a line. Comparing with (7) proves that (8) induces an isomorphism from (2) to $L/uQ$.

### Local support and roots

If a class $x\in H_3(W)$ is represented over a small ball in $Y$ disjoint from $X$, then $x\in L$ and its class in (2) lies in
$$
                   \{(0,b):d_G(b)=0\bmod3\}.
$$
Indeed projection bounds a four-chain in the ball. Lift that four-chain simplex by simplex and subtract its boundary. The remaining cycle belongs to $I_*$ over the ball and in (8) the lifting chain can also be taken over the ball by (6). Its fixed boundary modulo three is supported on $G$ there and has zero hyperplane degree. This works with the resolved threefold after pushing to $W$. In particular it covers the additional local cycles of a degeneration at the original node off $X$. The symmetric assertion holds near $X$.

At an additional simple node of $G$ the usual $A_2$ threefold vanishing cycles project to the line generated by the vanishing root of $G$. Locally use $q(x)=\delta+w^3$ with $q$ a sum of three squares and $\delta>0$ small. The three balls over real $|x|^2\le\delta$, taking the three branches of $w$, have common boundary $R$ in the branch surface. The difference of adjacent balls has the form $u\Gamma$ with $\partial\Gamma=R$, hence has class $(0,R)$ by (8). Its pairing against its rotation is a unit at three by (3), proved next, since $R^2=-2$. The two adjacent differences thus span the local rank-two vanishing lattice at three. In a nodal family this calculation takes place off the old node. It identifies the projected direction with the ordinary surface vanishing root, without a choice of a lift in the radical.

## 4. The pairing and its normalization on branch classes

Write $\langle\, ,\,\rangle$ for middle intersection. On $L/uL$ the symmetric first form is
$$
                  b(\bar x,\bar y)=\langle x,u y\rangle\bmod3.        \tag{10}
$$
Replacing $u$ by $\lambda$ changes this at most by a sign. Indeed $u^\dagger=\sigma^2-1$, $u^\dagger u=3$ on $L$, $u^2=-3\sigma$ there and $u^\dagger+u=-3$. These show both well-definedness and symmetry. The radical consists of $y$ with $uy\in3Q$ by (7) and duality, equivalently $y\in uQ$. In the Jacobian, $A[u]$ is the kernel of the isogeny on the complex torus with lattice $L$, and is identified topologically with $L/uL$ by applying $u$ to a lift. Under this identification $uQ/uL$ is the kernel of $A\to J/\pi^*B$, exactly $\pi^*B[3]$. The Weil pairing interpretation of (10) uses the integral alternating form and division by $\lambda$ on $A[\lambda]$. If the cyclotomic sign is nontrivial, applying $u$ to a lift introduces that sign modulo $u$. Thus the Galois formulation on points is (1) below, and the alternating multiplier and the operator sign cancel in (10).

Here is an intersection proof of (3), including the relative sign. Use (9) for the cycles $Z,Z'$ defining the two arguments. The correcting transfers can be taken to be sums of lines in distinct smooth fibres away from the branch. In the branch fibres represent the two divisor classes transversely away from any node. Take bounding chains $\Gamma,\Gamma'$ with collars at the branch divisors along fixed radial rays normal to the fibres. The normal bundles there are trivialized by the base coordinates. At the other boundary components use ordinary collars. All interiors may be put in general position relative to one another, their finitely many translates, the branch locus and the other boundary curves. Specifically their transverse intersections with the branch away from the collars have dimension one and can avoid each other and the boundary curves in the four-real-dimensional branch. Interior intersections of translates off the branch are isolated. The nonfixed boundary curves avoid the other chain since the dimensions sum to five. One may first choose small product neighbourhoods at the finitely many boundary crossings with only the two prescribed collars present, and perform general position on the complements. All these chains can avoid the isolated singular point, using its homology-sphere link to remove a small neighbourhood if necessary.

We compute $\langle u\Gamma,u^2\Gamma'\rangle$. Away from the common fixed boundary crossings the contributions are multiples of three. Indeed the translated intersection counts pair by the group-ring identity
$$
                      u^\dagger u^2=3u
$$
even before restriction to the moving lattice. For this count use invariant neighbourhoods of the crossings, and take collar rays with distinct angles modulo $2\pi/3$ for the two chains. There are no intersections of these collars off the branch.

At a crossing in $X$, $u\Gamma$ has two radial segments with opposite orientations. Join them by the short circular arc after cutting them off at a small common radius. This is a homologous rounding along the boundary curve, by taking the product with the sector in the normal disk. Modulo three $u^2\Gamma'$ has the three rotated radial segments with the same coefficient, because $(\sigma-1)^2=1+\sigma+\sigma^2\bmod3$. Exactly one of them meets the arc. This contributes the ordinary signed intersection of the two branch curves up to one common orientation sign. At $G$ the same construction uses the inverse rotation in the normal coordinate $1/z$, so the sign is opposite. The rounding can be made at once along all boundary curves with the fixed angles, sufficiently close to the branch that no other intersections are introduced. This proves (3), including a unit coefficient on each summand. In particular the radical cannot be removed by rescaling this form.

## 5. The Galois module, including the extension between its two parts

Denote the exceptional divisor on $Y$ by $E_C$ and its projection to $C$ by $p_C$. The blowup identification for cycles on $Y$ is
$$
       \operatorname{CH}_1(\bar Y)\simeq
                       \mathbf Z\oplus\operatorname{Pic}\bar C,\qquad
       z\longmapsto\big(H\cdot z,\ p_{C,*}(E_C\cdot z)\big).
$$
In the second entry $E_C\cdot z$ denotes the refined intersection on $E_C$. Write $z(r,c)$ for the inverse. A line avoiding $C$ gives $(1,0)$, and an exceptional ruling over $q$ gives $(0,-[q])$. In these coordinates the pencil degree is $3r-\deg c$. Pushing a divisor $a$ from a branch surface down to $Y$ gives $(d_X(a),a|_C)$ or the analogous pair on $G$.

For a triple of (1) write $s=(d_X(a)+d_G(b))/3$. Use the geometric cycle
$$
            i_{X,*}a+i_{G,*}b-\pi^*z(s,c) .                         \tag{11}
$$
Its two degrees vanish by (5) and $\deg c=3s$. In the nodal case all cycles can be taken off the singular point, giving the zero exceptional intersection lift. More precisely use pullback on the resolution for $z$, and for $G$ pull back its Cartier divisors to the resolved branch. A Cartier divisor is a difference of ample systems movable off the node, and the representatives of $z$ can be chosen off the centre of the extra blowup. Its norm vanishes in the Chow group by $3c=r(a,b)$. The cycle is invariant under $\sigma$ as a class. Its Abel–Jacobi class therefore lies in $A[u]$.

The first set of relations in (1) is zero in (11) since pullback of a cycle on a branch fibre multiplies it by three. The second relation is zero by intersecting the two linearly equivalent fibres with a hyperplane, taken off the node. This gives a Galois-equivariant map from (1). All operations with $\Lambda$-coefficients are legitimate since the target is killed by three. Thus one can clear a denominator prime to three and divide again on the target.

The map on the subgroup of triples $(0,0,c)$ is $-\pi^*$ on $B[3]$, by the stated identification of the intermediate Jacobian of the blowup, with that sign convention for its second coordinate. It is injective by §3. The abstract quotient in (1) maps onto (2) by forgetting $c$, since multiplication by three on the geometric degree-zero Picard variety is surjective and the degrees permit a cube root. Its kernel is exactly the displayed $B[3]$ by the relations and the primitivity of the hyperplane on $X$.

To identify the induced map to $L/uQ$, represent the Abel–Jacobi integral of (11) by a chain $\Gamma$ bounding it, with fixed boundary as in (9). Its difference under the deck action gives the period $[u\Gamma]$. If the lift of the Abel–Jacobi point is changed to one in the moving vector space, the change is a period in $V$ and its deck difference is in $uQ$. Thus the projected class is exactly (8). For the resolution one pushes these chains to the singular model via the homology isomorphism of §2. This proves (1) by the isomorphism after (9) and by the injection on $B[3]$.

The extension in (1) can be computed by ordinary division on $B$. Choose geometric lifts of a basis of (2) and compatible roots $c$. To apply $g$, transport the divisors and roots, express the new divisors in the chosen basis modulo three and the hyperplane relation, then subtract the corresponding roots and the restrictions of the integral multiples used in the reduction. The difference is a point of $B[3]$. In particular the extension remembers the restriction maps of the actual surfaces, even when the separate Picard actions and $B[3]$ are already split.

## 6. Fixed-norm origins and the two marks

On $\widetilde W$ take the class with degrees $(d,1)$ and zero exceptional intersection in the nodal case. The geometric Abel–Jacobi torsor of this class under $J$ can be described using any geometric reference cycle $Z$ in the class, with descent translations $\operatorname{AJ}(gZ-Z)$. Pushing to $Y$ gives the norm coordinate in $\operatorname{Pic}^{3d-3} C$, since the pushed cycle has degrees $(d,3)$ and the exceptional degree in the blowup coordinates is $3d-3$. Thus fixing a rational point $D_0$ of that Picard torsor gives a torsor under the connected kernel $A$. The coordinate can be a rational divisor class. An actual rational divisor, available with the marked axis triple, is sufficient.

Choose $\ell,\gamma$ as in §1. Then
$$
                        Z=\pi^*z(1,\gamma)+(d-3)i_{X,*}\ell            \tag{12}
$$
is a reference cycle. Indeed $z(1,\gamma)$ has pencil degree one and the norm of (12) has coordinates $(d,3\gamma+(d-3)\ell|_C)=(d,D_0)$. Every summand is fixed by the deck action. The difference $gZ-Z$ has precisely the form (11) with triple (4). This proves the formula in the statement. Changing $\ell$ or the division $\gamma$ changes the cocycle by a coboundary in $M$ since both references are invariant under the deck action with the same norm. A change in $D_0$ itself can change the resulting kernel torsor.

With $B_0=X\cap L\subset C$ a rational divisor of degree three, the data are
$$
\begin{array}{c|c|c|c}
d & D_0 & 3\gamma & \eta_g\\ \hline
  2 & B_0 & B_0+\ell|_C & (-(g\ell-\ell),0,-(g\gamma-\gamma))\\
  3 & 2B_0 & 2B_0        & (0,0,-(g\gamma-\gamma)).
\end{array}
$$
The same reference with arbitrary $\gamma\in\operatorname{Pic}^2\bar C$ works before fixing a norm. For $d=3$ its conjugate differences then lie in $\pi^*B$, so a rational origin in the quotient by $\pi^*B$ is automatic. In fact a general secant of $C$ meeting it in two points has pencil degree one on $Y$. Its pullback to $W$ is a geometric section of degree three in $x$, accounting for the geometric secant family. Nothing here asserts the existence of a rational secant.

If $a(g)$ is the Kummer character of $t$ in the chosen $\zeta$ coordinates, the geometric identification $W_t\to W_1$ by $z'=t^{1/3}z$ transports the Galois action to $\sigma^{-a(g)}g$. The fixed cycles in (11) and (12) show directly why the residual module and mark do not change with $t$. Under the signed isogeny $\lambda$ the exact Kummer condition on this mark is equivalent to a rational origin of the fixed-norm torsor. Indeed the image of the cocycle in $H^1(k,A)$ is its descent class. If $\mu_3\not\subset k$ the target of the isogeny is the sign twist, since $g\lambda g^{-1}$ is the cyclotomic sign times $\lambda$.

### What this suffices for on a section family

Such an origin also supplies an origin in the full torsor under $J$. It is the full torsor that receives families of sections whose norms need not be constant. One can pull back twice the principal theta class after this translation, with no choice of a rational theta characteristic, using the Poincaré bundle and the principal polarization. If a proper smooth model of a one-dimensional family over $k$ has a map evaluating to $X$ and the theta pullback has degree prime to three, intersection gives a zero-cycle on $X$ of degree prime to three. The corresponding assertion on a surface uses the square. The evaluation at $z=0$ of actual sections always lands in $X$, and one may resolve rational maps in characteristic zero. A degree on an open family alone does not compute the required degree on a complete model.

This is a reduction. It supplies neither the numerical theta intersections nor a first Selmer lifting construction for the nonperfect pairing in (10). In particular the $d=3$ mark cannot be treated as nonzero on the nondegenerate quotient.

## 7. The plane times quadric variant

This is a supplement for [w-full.md, §§8–10](w-full.md). Use that note's notation
$$
 F s^3=h q,\qquad H=(h=0),\quad Q_0=(q=0),\quad
 E=X\cap H,\quad Z=X\cap Q_0,\quad R=H\cap Q_0,\quad T=E\cap Z ,
$$
assuming the smooth transverse case there. The genera of $E,Z$ are one and four, and $T$ consists of six points. Write $Y$ for the successive blowup at $Z$ and at the strict transform of $E$, and $H_6$ for the plane blown up at $T$. The normalized cyclic base change and resolution in that note have special fibre at $s=0$ with end components $H_6,Q_0$ and two inserted ruled components. There is one more useful blowup.

### A smooth cyclic quotient with four disjoint fixed surfaces

Blow up the intersection of the two inserted ruled components, a copy of $R$. The resulting special fibre is a chain
$$
        C_0=H_6,\quad C_1,\quad C_2=P,\quad C_3,\quad C_4=Q_0
$$
with multiplicities $(1,1,2,1,1)$. Here $P$ is the exceptional ruled surface. Write $\widehat W$ for this model. Its quotient $\widehat Y$ by the order-three rotation is smooth, and $\widehat W\to\widehat Y$ is now a finite cyclic cover with **disjoint** branch surfaces
$$
                       X,\ H_6,\ Q_0,\ P.
$$
Use $\sigma:s\mapsto \zeta^{-1}s$. Its normal rotation signs in this list are $+,-,-,+$. In fact in the central chart of (10) of the other note with $s=uv$, both $u$ and $v$ have weight $+1$, so the exceptional divisor is fixed and the normal weight there is $+1$. At the two ends the normal coordinate is $s$. On each inserted component away from its two boundary sections the action is free, as is also seen in the charts of (10).

Write $Y_i$ for the images of the $C_i$. Locally the old base at the crossing has equation $h v=s^3$ in suitable normal coordinates for the two components. The successive orders of these two normal coordinates on $Y_0,\ldots,Y_4$ are
$$
                       (1,0),\ (2,1),\ (1,1),\ (1,2),\ (0,1).
$$
These follow by substituting (10) and dividing the orders on fixed components by three. The quotient is the blowup of the old crossing followed by the blowups of its two resulting crossings. Indeed the monomial charts have the displayed adjacent order vectors, each consecutive determinant one, exactly the charts for inserting first $(1,1)$ and then $(2,1),(1,2)$ by blowup. All centres are rational curves geometrically. In particular $\widehat Y$ has the same third homology as $Y$. The extra blowup upstairs also preserves third homology. The two Jacobian factors in the invariant part are now $\operatorname{Jac}E$ and $\operatorname{Jac}Z$.

Over the algebraic closure, $R$ on $H_6$ is $R_H=2l-\sum e_i$ with square $-2$, and on $Q_0$ it is $R_Q=l_1+l_2$ with square $+2$, in the plane and ruling bases. The two sections of $P$ meeting $C_1$ and $C_3$ are denoted by $R_L,R_R$. Their squares on $P$ are $+4,-4$ respectively. Indeed consecutive normal lines are dual along each crossing of the original reduced semistable chain. The two disjoint sections of an intervening ruled surface have opposite self-intersections. Thus on the central crossing before the last blowup the normal lines inside the left and right components have degrees $-2,+2$. The sections of the projectivization of these two lines have normal lines the Hom from the corresponding summand to the other, giving the squares claimed. If $f$ is the geometric fibre of $P\to R$, then $R_L-R_R=4f$. The normal bundle of $P$ in $\widehat W$ has degree $-2$ on $R_L$ and $+2$ on $R_R$.

### The new first kernel

Complete at three or work over $\Lambda$ as above. The hyperplane $\mathcal H$ and the five individual components give bases of the divisor lattices on both threefolds. On $\widehat Y$ this follows from the two initial blowups with the plane and quadric transforms in place of their exceptional divisors and the three added blowups. Upstairs it follows by the calculation of [w-full.md, §9](w-full.md) and the extra blowup. In these bases pullback is diagonal with entries $(1,3,1,3,1,3)$, so transfer on the dual curve coordinates has diagonal $(3,1,3,1,3,1)$. The three obstructions to a curve being a transfer are therefore the intersections with $\mathcal H,C_1,C_3$ modulo three.

Write $D'=X\amalg H_6\amalg Q_0\amalg P$, and on its Picard group modulo three take the signed intersection form with signs $+,-,-,+$. Fixed curves generate the three-dimensional cokernel of transfer. A line on $X$ detects the hyperplane, and the two sections on $P$ give independent remaining degrees because of their squares. The proof of (6)–(9) applies unchanged. In the direct sum of the four Picard groups one takes the kernel of those three degrees and divides by the corresponding three signed restriction vectors. To see the relations directly, note that
$$
       X-C_0-C_4+P\ \sim\ C_1+3P+C_3
                          =\pi^*(Y_1+Y_2+Y_3).                       \tag{13}
$$
Intersect this with each of $\mathcal H,C_1,C_3$, all pullbacks. The homological differences bound chains whose deck differences vanish in the quotient, by the same Abel–Jacobi comparison as for (11). The relations are independent. The dimensions also agree, since $18-3-3=12$ and [w-full.md, §9](w-full.md) gives Eisenstein rank $22$ and invariant rank ten. The proof of (10) gives the signed intersection form.

The two relations obtained with $C_1,C_3$ have $P$ coordinates $R_L,R_R$, respectively, a basis modulo three. Kill the $P$ coordinate using these. For the hyperplane relation use $\mathcal H|_P=2 f=(R_L-R_R)/2$. Subtract half the first relation and add half the second. The $H_6,Q_0$ coordinates become $-l+R_H/2=-\sum e_i/2$ and $-R_Q-R_Q/2=0\bmod3$. Thus the nondegenerate quotient of the kernel has the form
$$
 N=\frac{\{(x,a,b)\in P_X/3\oplus R_H^\perp\oplus R_Q^\perp:
                    d_X(x)+l\cdot a+R_Q\cdot b=0\}}
              {\langle (H_X,-\sum e_i/2,0)\rangle},                  \tag{14}
$$
with the orthogonal complements taken in their surface lattices modulo three. The pairing is $x\cdot x'-a\cdot a'-b\cdot b'$ up to a common sign. In particular $a=m l+\sum n_i e_i$ satisfies $m=\sum n_i\bmod3$, and $b$ is a multiple of the ruling difference. The symplectic radical from the polarization kernel before any isogenous modification is $(\operatorname{Jac}E\oplus\operatorname{Jac}Z)[3]$, of dimension ten.

One can keep the entire Galois extension without a choice of splitting. In (1) replace the divisors by $a\in\operatorname{Pic}(\bar D')\otimes\Lambda$, and $c$ by $c\in\operatorname{CH}_1(\overline{\widehat Y})\otimes\Lambda$ with $3c=\pi_*i_*a$, where $i$ includes the fixed locus. The cycle is $i_*a-\pi^*c$, homologically zero by injectivity of projection on second homology. Divide by $(3a',\pi_*i_*a')$ and the three lifts of (13), namely the signed restrictions of $\pi^*H'$ paired with $(Y_1+Y_2+Y_3)H'$ for $H'=\mathcal H,Y_1,Y_3$. The same argument as in §5 gives the full kernel. Indeed divisibility by three of the projected homology class suffices to find $c$ by the blowup description and divisibility of the geometric Jacobians. The three relations reduce independently in the Picard groups, and the subgroup of triples with zero branch entry maps injectively by the pullback of the two Jacobian factors.

## 8. Marks for the plane times quadric pencil

A section meets precisely one of the multiplicity-one components of the special fibre. Write its index as $j=0,1,3,4$ in the notation of §7. Its norm coordinates in the two curve factors have degrees
$$
                 (d-\alpha_j,\,2d-\beta_j),\qquad
     (\alpha_j,\beta_j)=(3,0),(2,1),(1,2),(0,3)
                                     \quad (j=0,1,3,4).               \tag{15}
$$
Indeed in the first two blowups of $\mathbf P^3$ the strict plane and quadric have classes $\mathcal H-E_E$ and $2\mathcal H-E_Z$, using the exceptional divisors over the indicated curves. Their pullbacks through the added blowups and the cover have coefficients $\alpha_j,\beta_j$ on the four components by the normal orders of §7. The exceptional degrees are the two Picard degrees. All added blowups have centres of genus zero and contribute only numerical coordinates.

The following table uses integral multiples $m$ of the desired section class to avoid denominators. It gives a rational fixed branch cycle $A_0$ representing the class modulo transfer, rational target norm coordinates $(D_E,D_Z)$ for the multiple, and the two Picard coordinates of the required transfer $c$, expressed as equations for their triples. Set $H_E=\mathcal O_E(1)$ of degree three, $H_Z=\mathcal O_Z(1)$ of degree six. The central sections in $A_0$ are curves in $P$.
$$
\begin{array}{c|c|c|c|c|c|c}
 d&j&m&A_0&(D_E,D_Z)&3\gamma_E&3\gamma_Z\\ \hline
 1&3&4&2H_X-R_R&(0,0)&-2H_E&-H_Z\\
 2&1&4&2H_X+R_L&(0,2H_Z)&-2H_E&-H_Z\\
 3&0&1&H_X&(0,H_Z)&-H_E&0\\
 3&4&2&2H_X&(2H_E,H_Z)&0&-H_Z
\end{array}                                                         \tag{16}
$$
For the first two rows the branch contribution to $\mathcal H$ is $6-2=4$ or $6+2=8$ respectively, and to $(C_1,C_3)$ it is $(0,4)$ or $(4,0)$. The remaining entries in those three coordinates vanish as required for a transfer. The last two rows are immediate in those coordinates. This determines the remaining numerical correction by the inverse of the diagonal transfer on its image.

To check the norm equations, $H_X$ contributes $(H_E,H_Z)$ in the Picard coordinates on $\widehat Y$. Either $R_L$ or $R_R$ projects isomorphically to $R$ before the added blowups, contributing $(0,H_Z)$. Indeed the old crossing is disjoint from the second exceptional divisor over $E$, and on the strict quadric the first exceptional divisor cuts $Z$, so its intersection with the crossing gives $T=H_Z$ as a divisor class on $Z$. Subtracting these contributions from the prescribed norms gives (16).

Choose geometric solutions of (16). Take $c$ with the necessary numerical coordinates and those Picard coordinates. Existence follows from the blowup formula, since the two Picard degrees are fixed by (15) and the contribution of $A_0$. The class $A_0+\pi^*c$ is now a geometric reference for $m$ times the section class. The residual cocycle for this multiple with the indicated fixed norm is
$$
             \pi^*(g\gamma_E-\gamma_E,\ g\gamma_Z-\gamma_Z) .
$$
In particular all four marks lie entirely in the polarization kernel. The first two have identical residual cocycles with these conventions. These statements use the unmodified factor $A$ of dimension $22$, before passing to a principally polarized quotient. On such a quotient one must project the marks and check separately whether an origin there suffices for the chosen theta construction.

A rational origin for this multiple is enough for the full Abel–Jacobi torsor of the original section class if that torsor is killed by three. In fact three times the section class has rational cycle class after inverting two. Its three obstructing degrees in §7 vanish, so it is a transfer. The corresponding Picard degrees on $E,Z$ for its preimage can be read off from (15), since projection of a transfer multiplies by three. In the four rows these degrees are respectively $(0,0),(0,3),(0,6),(3,3)$, all represented by rational cycles after inverting two using $H_E,H_Z$. The conic centres of the additional blowups likewise admit degree-one cycles after inverting two. This gives a rational class for an additional power-of-two multiple of three times the original class, which alone would not rule out a two-primary obstruction. For the present prime-to-three application it suffices to pass to a quadratic or a compositum of quadratic extensions splitting the conic and quadric rulings. Then $Z$ has a degree-three ruling divisor, all the needed cycles exist integrally and the original full torsor is killed by three. Since $m$ is prime to three the asserted passage from an origin of the multiple follows over that extension.

The class computations alone do not prove that a particular section space has the required theta degree or that a nonzero residual mark survives passage to an isogenous quotient.
