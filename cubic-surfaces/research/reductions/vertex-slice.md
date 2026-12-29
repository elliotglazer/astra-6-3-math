> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# An ordered equianharmonic slice of a cubic surface

Research note, 21 December 2026. The construction below gives a reduction to simultaneous cubic twists. The last arithmetic implication remains open. In particular, local solubility of the two marked twists is insufficient on its own.

## 1. Hypotheses and notation

Let $X=\{F=0\}\subset\mathbf P^3_{\mathbf Q}$ be a smooth cubic surface, $T$ its symmetric trilinear polarization and $q_v=T(v,-,-)$. I use two geometric hypotheses.

* There is no geometric Eckardt point.
* No geometric smooth equianharmonic plane section, after choosing its diagonal Fermat coordinates, has its transverse quadratic derivative diagonal in those coordinates.

The second condition excludes only a proper closed locus after closure. Indeed such a cubic can have the mixed terms of the shape $z x_i^2$ eliminated by translating the three coordinates by multiples of the normal variable $z$. It then has the form $\sum x_i^3+z^2\sum b_i x_i+c z^3$, with at most three moduli after rescaling $z$. The conditions are tests over the algebraic closure. A full $W(E_6)$ action on the lines alone is not used to infer the second condition. When the Hessian is invoked as a K3 below, I also assume it is a quartic with ordinary nodes as its only singularities. For instance this holds for the general Sylvester cubic. The construction of the slices does not need this extra hypothesis.

Write $S$ for the Aronhold quartic in dual space, the planes on which the ternary cubic has vanishing degree-four Aronhold invariant. On the smooth-section locus this is exactly $j=0$. The invariant has determinant weight four on changes of the three plane coordinates, hence is a section of $\mathcal O(4)$ on the dual projective space. Here are references for the [Fermat orbit characterization](https://link.springer.com/article/10.1007/s11565-024-00528-2) and [transfer to hyperplanes](https://www.math.uzh.ch/sepp/magma-2.25.2-ds/html/text1410.htm). A general tangent plane is nodal, so the invariant is nonzero as a polynomial. In a Fermat section, the three coordinate points $v_i$ are characterized by the ternary polar having rank one. They are the vertices of its Hessian triangle. Write $\pi:B\to S$ for the normalization ordering these vertices.

The following are geometric arguments in characteristic zero. All the incidence maps, quotient surfaces and line classes specified by labels descend to $\mathbf Q$.

## 2. Boundary and local geometry

The parabolic curve $\Gamma=X\cap\{\det q_p=0\}$ is smooth, connected, of degree 12 and genus 19. Indeed on $X$ the rank of $q_p$ is two plus the rank of the second fundamental form. Rank zero for the latter would be Eckardt. At rank one write a local graph as $z=x^2+\text{higher terms}$. The parabolic determinant would have zero differential only if both the $xy^2$ and $y^3$ coefficients in degree three vanished. This would force the tangent plane cubic to contain a doubled line. Such a section of a smooth cubic surface is impossible, since the normal derivative, a binary quadratic along that line, has a zero. Connectedness follows by ampleness, and adjunction gives the genus.

The singular sections in $S$ are the irreducible cusps and the tangent line-conic sections. A nodal section, including a transverse line-conic or triangle, has nonzero degree-four invariant. An Eckardt triple is excluded. The tangent line-conic sections are finite. For each of the 27 lines the tangent planes along it vary by a base-point-free pencil of quadratics, giving two distinct ramification points. At each, the conic is smooth and tangent. Degeneration into lines there would be Eckardt. This accounts for 54 tacnodes. The map $p\mapsto T_pX$ identifies $\Gamma$ with the normalization of the boundary in $S$.

At a smooth Fermat section the derivative of the invariant detects the coefficient of $x_1x_2x_3$. This follows also from the codimension-one Fermat orbit and its tangent space spanned by the other monomials. Displacing the plane adds a linear form times the transverse quadratic derivative, so the second hypothesis is precisely what is needed for smoothness of $S$ here.

The next local models verify smoothness at the boundary and the behavior of the vertices. A transverse slice to the coordinate-change orbit suffices, by the implicit function theorem. In each model the displayed deformation monomials span the quotient by the infinitesimal coordinate changes, as one checks by multiplying the three partial derivatives by the variables. Infinitesimal displacement of the plane spans this quotient because its linear form is arbitrary and the transverse derivative at the singular point is nonzero. Equivalently, at a cusp the local deformation algebra has basis $1,x$ and at a tacnode it has basis $1,y,y^2$ with $x=-y^2/2$.

* At a cusp take $G=x^3+y^2z+p xz^2+q z^3$. The Aronhold equation is $p=0$ by the Weierstrass formula. The surviving nonsingular vertex is $[1:0:0]$, the other two are $[0:\pm\sqrt{3q}:1]$, with values $4q$ on $G$. Thus the ordering has a simple transposition around the boundary. The plane parameter not used in this slice is smooth and free.
* At a tacnode take $G=x^2z+xy^2+p y^2z+q yz^2+r z^3$. A polar at $[u:v:1]$ has matrix, up to scalar,
  $$
  \begin{pmatrix}
   1&v&u\\
   v&u+p&pv+q\\
   u&pv+q&qv+3r
  \end{pmatrix}.
  $$
  Rank one gives $u=v^2-p$, $v^3-2pv-q=0$ and $3r=p^2$. For distinct roots on this last surface the three vectors are independent by the Vandermonde determinant. They give diagonal coordinates, since a mixed polar would lie in the two distinct rank-one images and so vanishes. The section has nonzero invariant when $p=q=0$, $r\ne0$, since the model is then birational to an elliptic curve with $j=1728$. On that line the weight of the invariant gives a nonzero linear multiple of $r$. Consequently $3r=p^2$ defines $S$ locally with multiplicity one. The ordered surface near this point is the splitting space of the displayed cubic in $v$, namely the smooth plane $v_1+v_2+v_3=0$. The value at its $i$-th vertex is $(3v_i^2-2p)^2/3$. The three ramification curves are the three distinct lines $v_j=v_k$ through the origin.

It follows that $S$ is a smooth quartic and $B$ is smooth, connected and geometrically integral. For connectedness, the local monodromy at one tacnode already contains $S_3$ on the three roots. The three maps $v_i:B\to\mathbf P^3$ are regular by the local formulas. Denote the three boundary curves in $B$ by $\Gamma_i$, where $i$ is the label of the surviving vertex. Each maps birationally to the boundary, is smooth and isomorphic to $\Gamma$. They meet pairwise, transversely, exactly at the same 54 points. Put $H=\pi^*\mathcal O_S(1)$. Riemann–Hurwitz and the weight-six second invariant (vanishing simply on the reduced boundary in $S$) give
$$
K_B=\sum\Gamma_i\ \equiv_{\mathbf Q}\ 3H,\qquad
H^2=24,\quad H\Gamma_i=24,\quad\Gamma_i^2=-36,\quad\Gamma_i\Gamma_j=54\ (i\ne j).
$$
The self-intersection also follows by adjunction. Rational equivalence up to torsion suffices for these computations.

## 3. A slice of incidence degree prime to three

Let $L_i=v_i^*\mathcal O(1)$. The map $v_1$ has image in the Hessian quartic $\{\det q_v=0\}$. In fact the restriction of $q_v$ to a hyperplane has rank one, so the ambient rank is at most three. The Hessian is integral. Its rank-three points are smooth on it because the derivative there is a nonzero multiple of $T(r,r,-)$ for the radical $r$, which cannot vanish by smoothness of $X$. Any positive-dimensional rank-at-most-two locus would meet $X$ and give an Eckardt point.

For general $v$ on the Hessian, $F(v)\ne0$ and $q_v$ has rank three. There are two planes through $v$ where the restriction has rank one. They are given by the two null directions in the nondegenerate binary orthogonal complement of $v$ modulo the radical of $q_v$. Generically their sections are smooth. An ordinary cusp and a tacnode each have only finitely many possible vertices, so cannot account for a surface of such $v$. More directly, a plane on which $q_v$ has rank one and $F(v)\ne0$ produces a sum of a cube and a binary cubic, hence lies on $S$. Each of the two planes has two orderings of the other vertices. Thus $v_1$ has generic degree four and $L_1^2=16$.

For a general point $x\in\mathbf P^3$ the condition that one of these planes contain $x$ is
$$
F(v)T(v,x,x)-T(v,v,x)^2=0.
$$
Intersect this degree-four condition with a general plane curve section of the Hessian. Rank-at-most-two points are avoided. At $F(v)=0$ the condition would require $T(v,v,x)=0$, avoided at the finitely many such points by generality. The other exceptional points on the curve are avoided in the same way. The two planes are distinct and only one contains a general $x$ at an intersection. The equation factors locally as their two equations, and the surviving plane has two orderings. This proves $H L_1=32$.

Choose a smooth geometrically integral curve $C$ on $B$ in $|L_1+3m H|$ with $m$ sufficiently large. Take it transverse to the boundary and disjoint from the 54 tacnodes. This is possible by ampleness of $H$, global generation of $L_1$ and Bertini. Then
$$
e=H C=32+72m\quad\text{is prime to three}.
$$
For a general $x\in\mathbf P^3$, the section of $H$ by planes containing $x$ cuts $C$ in degree $e$. On this curve all plane cubics are geometrically integral. For a smooth member, write its equation in the ordered coordinates as
$$
\alpha X_1^3+X_2^3+\beta X_3^3=0,\quad
\alpha=F(v_1)/F(v_2),\quad\beta=F(v_3)/F(v_2).
$$
These are rational functions up to cubes, and choices of local lifts of $v_i$ permit evaluation at any smooth-section point.

## 4. Arithmetic specialization with a marked point

Assume $X(\mathbf A_{\mathbf Q})\ne\varnothing$. For all but finitely many primes every member indexed by the integral model of $C$ remains geometrically integral after reduction. Indeed the bad locus is closed and its image is proper under the map to the arithmetic base. A geometrically integral cubic over a sufficiently large finite field has a smooth rational point, by the genus-one Hasse bound or the normalization in the singular case. This works over all finite extensions of that residue field. Hensel lifting therefore gives local points for all such specializations. Add the finitely many exceptions to a set $\Sigma$ including infinity.

For each $v\in\Sigma$ choose a general $x_v\in X(\mathbf Q_v)$. Its degree-$e$ divisor of planes through $x_v$ on $C$ is reduced and consists of smooth sections. Indeed the incidence of points in the sections over $C$ is integral, generically finite and separable over $X$, and the exceptional sections account for only finitely many curves in $X$. Smoothness and existence of a local point imply local Zariski density. For $x$ sufficiently near $x_v$ in the **ambient** $\mathbf P^3(\mathbf Q_v)$, the residue algebras of this divisor remain the same and each plane cubic remains soluble over the respective residue field. This is the local implicit function theorem at smooth points.

Apply Hilbert irreducibility with these approximations in $\mathbf P^3$. The incidence above the ambient space is generically finite of degree $e$ and geometrically integral (it is a plane bundle over $C$). Its further cover obtained by adjoining $\sqrt[3]{\beta}$ is geometrically integral too, since $\beta$ has nonmultiple-of-three valuation at the transverse intersections with $\Gamma_2$ or $\Gamma_3$. One can impose disjointness from any fixed number field on the specialization of the first cover. For example apply Hilbert irreducibility to its product with the prescribed finite field, in addition to the two covers above. The standard form with weak approximation over number fields is discussed in [Serre, Topics in Galois Theory, Chapter 3](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=45). This argument chooses $x$ in projective space, without requiring $x\in X(\mathbf Q)$.

This supplies a number field $k$ of degree exactly $e$ over $\mathbf Q$, disjoint from $\mathbf Q(\zeta_3)$, and a point $P\in C(k)$ such that
$$
c=\beta(P)\notin k^{\times3},\qquad t_0=\alpha(P),\qquad
E_{t_0,c}\colon t_0 X_1^3+X_2^3+cX_3^3=0
$$
is everywhere locally soluble over $k$. Choose the vertex lifts to make both functions units at $P$. In particular $K=k(\sqrt[3]c)$ has degree three and Galois closure with group $S_3$. The further specialization can also be required irreducible over any fixed extension of $\mathbf Q$ by using the geometric integrality of the second cover in the same argument.

## 5. One varying cubic twist and a large branch permutation group

Let $B'$ be the blow-up of $B$ at the 54 triple points and write $\Gamma_i'$ for the strict transforms. Let $S_c$ be the smooth normalization of $B'$ in
$$
s^3=\beta/c.
$$
Below, $S_c^0$ denotes the corresponding normal finite cover of $B$ prior to the blow-up. The ordinary cusp formulas show that, in the order $1,2,3$, the valuations of $\alpha,\beta$ modulo multiples of three are represented by $(-2,2,0)$ and $(0,2,-2)$ respectively. The signs follow by taking the coalescing vertex values to vanish to order two. The tacnode formula shows that both functions have zero valuation modulo three on each exceptional divisor. Thus $S_c\to B'$ is a degree-three cover branched just along the disjoint smooth curves $\Gamma'_2,\Gamma'_3$. It is smooth by the local cyclic model. Locally on $B$ at a triple point its equation, up to cubes and inversion of the generator, is $s^3=u/v$ in transversal coordinates. On the blow-up the exceptional curve lifts to a rational curve of self-intersection $-3$. This contracts over the singular point of $S_c^0$.

Over $\Gamma'_1$ the residue of $\beta$ is a cube, since the other two vertices coalesce with equal leading cubic values in the cusp model. This assertion holds over the residue field itself. One can choose the two lifts to have the same leading vector. The ordering transposition interchanges them on the normalization and reverses the local parameter, while their vanishing order is two. Their leading values therefore agree. Changing these lifts changes the ratio only by a cube. Hence over $\bar k$ the preimage of $\Gamma'_1$ splits as three disjoint lifts $R_1,R_2,R_3$, each mapping isomorphically to it and each with square $-90$. The lifts are permuted as the three embeddings of $K/k$. Each exceptional $-3$ curve meets each lift once at a distinct point.

There is a marked point $P'=(P,1)\in S_c(k)$. On this surface $\alpha$ has valuation one modulo three on each $R_i$ and zero modulo three at all other prime divisors. Consequently
$$
[R_1]+[R_2]+[R_3]=0\qquad\text{in }\operatorname{Pic}(S_{c,\bar k})/3.
$$
Write $H_c$ for the pullback of $H$. For $l$ sufficiently large take $D$ in $|lH_c|$ through $P'$ by working on $S_c^0$ and avoiding the singular points. This is a smooth geometrically integral curve on $S_c$, avoiding the exceptional curves, transverse to the $R_i$. There is a marked point on the normalization $T_{t_0}$ of the cyclic cover below, given by $P'$ and $u=1$. For $t\in k^\times$ put
$$
T_t\colon u^3=\alpha/t\quad\text{over }D,\qquad E_{t,c}\colon tX_1^3+X_2^3+cX_3^3=0.
$$
Every $T_t$ is geometrically integral and branched exactly at the $3n$ points of the three blocks $D\cap R_i$, with $n=24l$. Since $H_c^2=72$ and $H_c K_{S_c}=3(72)+2(24+24)=312$, adjunction gives
$$
g(D)=1+36l^2+156l,\qquad g(T_t)=3g(D)-2+3n.
$$

The geometric monodromy of the branch-point blocks over the slicing linear system is $S_n^3$. Here is a proof that does not assume that the three entire linear systems can be interpolated independently at their common singular images. Away from the finite bad set, sufficiently high powers of an ample class on $S_c^0$ through $P'$ separate any bounded number of jets simultaneously, by Serre vanishing on the bounded-length Hilbert schemes. In each block the incidences of one and two ordered distinct points are irreducible projective bundles over the open smooth part of the corresponding curve and its ordered configuration space. This gives double transitivity in that block. A general divisor with simple tangency at one chosen smooth point in that block is transverse to all other intersections in all blocks, avoids the singularities and is smooth. This follows by imposing one tangency and separating the additional jets used to test any other tangency or singularity. A transversal deformation supplies a transposition supported on that block alone. Conjugating by the doubly transitive projection gives all such transpositions in that block. Doing this in all three gives the direct product. Arithmetic monodromy also permutes the three blocks by the full group $S_3$ on the cube roots of $c$, hence is $S_n^3\rtimes S_3$. Hilbert irreducibility permits this group for an individual $D/k$.

If for any such choice there is a $t$ with $E_{t,c}(k)\ne\varnothing$ and $\operatorname{ind}(T_t)$ prime to three, then $X(\mathbf Q)\ne\varnothing$. Indeed over a degree-prime-to-three point of $T_t$ in the open locus, the transformations $X_1\mapsto X_1/u$, $X_3\mapsto X_3/s$ yield a point of the original section. In using an index, points can be moved off any finite excluded set by Riemann–Roch. Descend by [Alexeev–Schreieder](https://arxiv.org/abs/2609.15930). One can replace the requirement on $E_{t,c}$ by index prime to three, since a plane genus-one cubic of that index has a point. This is a sufficient condition. No converse for one specified $D$ has been established.

## 6. Irregularity and intersection constraints

In the generic nodal Hessian case one has $q(B)=q(S_c)=0$. Here are details. Write $Y$ for the resolved Hessian K3. The quotient of $B$ by the transposition preserving $v_1$ is birational to the double cover of $Y$ parametrizing the two null directions from Section 3. On the rank-three locus this is the quadratic discriminant of the nondegenerate ternary form modulo its radical, times $-F(v)$. Its odd branch locus away from nodes is precisely the parabolic curve, of class $3h$ where $h$ is the quartic hyperplane class. At a node $r$ the rank-two polar has a nonsingular binary block. The remaining symmetric $2$ by $2$ Schur complement has three independent linear coordinates at an ordinary node and determinant zero on the Hessian. On a generic chart of the exceptional conic it has rank one with its nonzero entry of order one in the exceptional parameter. The determinant of the ternary quotient thus has odd valuation. Also $F(r)\ne0$ by the no-Eckardt hypothesis. The branch on $Y$ is consequently the disjoint union of the parabolic curve and the exceptional curves. If $2L$ is this branch divisor, then $L$ is rationally equivalent to a nef big class $3h/2$ plus half the exceptional curves. Kawamata–Viehweg vanishing with this simple normal crossings boundary, followed by Serre duality, gives $H^1(Y,\mathcal O(-L))=0$. The double-cover decomposition gives irregularity zero.

The quotient $B/A_3$ is the discriminant double cover of $S$, branched along the sextic boundary with only ordinary cusps. Its singularities are rational $A_2$ singularities by the local cubic-root model. The eigensheaf is $\mathcal O_S(-3)$ since the K3 Picard group is torsion-free. Its first cohomology vanishes. Thus in $H^1(B,\mathcal O_B)$ both the transposition-invariants and $A_3$-invariants vanish, which excludes every irreducible characteristic-zero representation of $S_3$.

For $S_c$, the two nontrivial eigensheaves on $B'$ are numerically negatives of $(\Gamma'_2+2\Gamma'_3)/3$ and $(2\Gamma'_2+\Gamma'_3)/3$. **Caution:** on $B'$ the curves are disjoint and negative. Apply vanishing on $B$ instead. The pushforwards of these eigensheaves there are negatives of the corresponding integral line classes with numerical representatives $(\Gamma_2+2\Gamma_3)/3$ and $(2\Gamma_2+\Gamma_3)/3$. The pullbacks differ from the eigensheaves upstairs by adding the reduced exceptional divisor on $B'$ to those negative classes. Adding it does not change cohomology, by $\mathcal O_{\mathbf P^1}(-1)$ on each exceptional curve. On $B$ the class $\Gamma_2+\Gamma_3$ is nef and big by its intersections above and by nonnegativity against every other irreducible curve. Each positive representative is a small positive multiple of this class plus simple normal crossings boundary with coefficients below one. The same vanishing argument therefore applies and proves $q(S_c)=0$.

This last calculation excludes a fixed abelian part in the characteristic-zero Lefschetz theory arising from the ambient surface. It does **not** by itself exclude $3$-torsion in the geometric Picard group, or establish full symplectic monodromy on $J_D[3]$.

Natural multiples of $H_c$ give $3\mid n$. More generally, a $k$-rational divisor meeting each $R_i$ in degree $n$ prime to three requires that $\Gamma_K$ have index prime to three, since it induces such a divisor on a component defined over $K$. If the latter index is divisible by three, no change of linear system on this surface can give such an $n$. The natural intersection numbers do not themselves rule out divisibility of the classes $R_i-R_j$ by three. This is distinct from independence of the symmetric permutation groups.


## 7. Block differences and the fixed mod-three part

These additional geometric arguments are proposed proofs for independent audit.

**Block differences.** Over the algebraic closure absorb a cube root of $c$ into $s$, so $s^3=\beta$. Fix a geometric line $L\subset X$. It gives the plane point $H\cap L$ with diagonal coordinates $(x_1,x_2,x_3)$. Put $g_i=x_2+\zeta_3^i s x_3$ for $i=0,1,2$. Then
$$
\prod_i g_i=-\alpha x_1^3.
$$
Changing vertex lifts scales all factors together after adjusting $s$. Over the smooth-section locus take primitive integral coordinates at any divisor. There $\alpha,\beta$ can be chosen units and at most one factor vanishes, so all ratios have order zero modulo three.

At a generic cusp the section point avoids the cusp and its smooth flex. Indeed the cusp traces $\Gamma$ and the smooth flex is intrinsic to the cuspidal section. The latter cannot trace a line: in the tacnode model of Section 2, at a double root $v$ the singular point is $[v^2-p:v:1]$ and the remaining vertex corresponds to $-2v$. The coordinate change $x=v^2 X,y=v Y,z=Z$ identifies the cuspidal curves along that punctured discriminant with a fixed one. Its smooth flex has $Z\ne0$, since the only points on $Z=0$ have $xy^2=0$ and, for the model with $p=3/2,q=-2,r=3/4$, both are smooth with ordinary tangent contact. Thus its limits include all 54 tacnode points, not collinear.

In the cusp model at $\Gamma_1$, $x_1$ is a unit while $x_2,x_3$ have simple poles. Exactly one factor $g_i$ cancels its pole and the product identity forces it to be a unit. The cancelling index distinguishes the three sheets. At the other two boundary curves permute the orders and multiply by the ramification index three. Over $\Gamma_2$ the orders of $x_2,sx_3$ are $0,-1$, and over $\Gamma_3$ they are $-3,-2$. Thus all factors have equal order in each case.

Over each exceptional curve the three $x_i$ have the same order: the $S_3$ action preserves the exceptional valuation on $B'$, the plane point section is invariant, and the normalized vertex lifts in the local splitting chart are permuted. Both $s$ and $\alpha$ are units there, so the product identity forces equal orders of the three factors too. Up to reindexing,
$$
\operatorname{div}(g_i/g_j)=R_i-R_j\pmod{3\operatorname{Div}(S_{c,\bar k})}.
$$
Consequently every block difference vanishes in the geometric Picard group modulo three. Arithmetic descent of a division is a distinct issue, since the construction uses the line $L$.

**Mod-three cohomology.** Write $H^1$ for geometric cohomology with constant coefficients $\mathbf F_3$, computed by complex topology via comparison. The claim in the generic nodal Hessian case is
$$
H^1(B)\ \xrightarrow{\ \sim\ }\ H^1(S_c),\qquad
H^1(B)\simeq
(H_X^\perp\otimes\mathbf F_3)/\operatorname{rad},\qquad \dim=5,
$$
where $H_X^\perp\subset\operatorname{Pic}X$ is the $E_6$ lattice. For geometric Picard 3-torsion tensor by $\mu_3$.

First $H^1(B/\langle(23)\rangle)=0$. Use the double cover of the resolved Hessian in Section 6. The ramified inverse images of the nodal exceptional curves are disjoint $(-1)$-curves. Blow them down. The smooth surface now maps finitely to the nodal Hessian, since the proper map has finite fibres. Its complement of the inverse image of the parabolic curve is smooth affine. On a smooth affine complex surface $U$, $H_c^1(U)=0$ by the affine CW dimension bound and Poincaré duality. Hence first cohomology injects into first cohomology of the ramification curve. The involution fixes that curve pointwise, so these classes come from the nodal Hessian, whose first cohomology vanishes by the K3 resolution. Apply birational invariance between smooth projective surfaces. The quotient by the transposition is smooth by the local models. Since 2 is invertible, every transposition acts by $-1$ on $H^1(B)$ and $\rho=(123)$ acts trivially.

Set $Y=B/\langle\rho\rangle$. One likewise has $H^1(Y)=0$: its complement of the branch in the double cover of $S$ is smooth affine, the branch is fixed by the involution, and $H^1(S)=0$. The surface $Y$ has 54 singularities of type $A_2$. At each fixed point of $\rho$ the tangent eigenvalues are $\zeta_3,\zeta_3^2$.

An invariant class $a\in H^1(B)$ is a constant-$\mathbf F_3$ torsor with an equivariant structure for $\rho$. Indeed lift $\rho$ to the torsor and fix a chosen point above one fixed point by composing with a translation. Its cube is a translation fixing a point and hence is the identity. At the 54 fixed points the resulting shifts on the fibres give a vector determined up to adding a constant vector. If all shifts agree we can set them to zero, and the torsor descends to an unramified torsor over $Y$, as seen on small invariant balls. Thus including the choice of translation gives a linear code $\mathcal C$ with $\dim\mathcal C=1+\dim H^1(B)$.

This code is self-orthogonal. Delete small invariant balls at the 54 fixed points and pass to the quotient. On this compact oriented four-manifold with boundary the quotient torsors give $H^1$ classes. The boundary components are lens spaces of the same oriented type from the representation $(\zeta_3,\zeta_3^2)$. Restricting the classes gives the shifts as coordinates relative to the covering character, up to sign. On each lens space the mod-three Bockstein is an isomorphism $H^1\to H^2$ (use $H_1=\mathbf Z/3$). Evaluation of $x\cup\operatorname{Bock}(y)$ therefore gives a fixed nonzero multiple of the product of the coordinates. Changing a character generator rescales both by the same sign. Summing over the oriented boundary gives zero, as the classes extend over the four-manifold.

### Upper bound from monodromy

The code is invariant under geometric monodromy of the connected open family above, by the equivariant torsor construction. Use full $W(E_6)$ monodromy of the 27 lines, as in [Shimada, Theorem 2.2, citing Harris](https://home.hiroshima-u.ac.jp/ichiro-shimada/preprints/WE6/WE6Paper/WE6.pdf#page=6). Removing further proper closed loci does not reduce monodromy of finite covers étale over the smooth-cubic locus.

On each line the two ramification points of the degree-two tangent-plane map vary étale over the full smooth-cubic locus with that line marked, even when some points on different lines coincide. Let $N$ be the permutation subgroup fixing all 27 lines, acting by switches on these pairs. There is a switch pattern other than switching none or all. Use a family with line $y=z=0$ in coordinates $[u:v:y:z]$,
$$
F_t=yuv+z(v^2+t u^2)+\text{a general cubic in }(y,z)^2.
$$
At $t=0$ there is only an ordinary node at $[1:0:0:0]$, by Bertini away from the line and quadratic part $vy+a y^2+b yz+c z^2$ with $c\ne0$. Its smoothing parameter has order two: solving the critical equations gives $y=O(t^2)$, $z=-t/(2c)+O(t^2)$ with critical value $-t^2/(4c)+O(t^3)$. The Picard–Lefschetz reflection therefore acts twice on a loop in $t$, so every line returns. On the marked line the critical points $v=\pm\sqrt t\,u$ exchange. A line of the central surface away from the node persists with two distinct critical points. Such lines exist by the usual model from projection from an ordinary node, blowing up six points on the tangent conic and contracting its strict transform.

The characters of $N$ on the 27 pair-difference lines are consequently distinct and nontrivial. Equality of characters defines a $W(E_6)$-invariant equivalence relation. The action is primitive since a line stabilizer has the other two orbits of sizes 10 and 16, and neither 11 nor 17 divides 27. As $N$ is a 2-group, a nonzero pair-difference projection of the code would put that individual difference in the code. Its norm is $2\ne0$, a contradiction. All words are thus constant on the two points of each line.

Now regard a word as a function $b$ of the lines. Under any root reflection $s$, six pairs of lines exchange. In the blow-up model with exceptional curves $E_i$ the reflection in $2h-\sum E_i$ exchanges $E_i$ with $Q_i=2h-\sum_{j\ne i}E_j$ and fixes the other 15 lines. Coordinate permutations give $S_6$ preserving these pair orientations. If the six differences in $b-sb$ are not constant, subtracting the translate by a transposition gives a vector on two pairs with opposite nonzero values. Its norm is nonzero, contrary to self-orthogonality. Thus differences are constant for every reflection with pairs oriented by the same root.

Put $a_i=b(E_i)$, $b_{ij}=b(h-E_i-E_j)$ and $d_i=b(Q_i)$. The coordinate transpositions imply
$$
b_{ij}=b_0-a_i-a_j,\qquad d_i=d_0+a_i.
$$
Indeed the reflection exchanging $E_i,E_j$ sends $h-E_j-E_l$ to $h-E_i-E_l$ with the same difference, and sends $Q_i$ to $Q_j$. The reflection in $h-E_1-E_2-E_3$ sends $E_1$ to $h-E_2-E_3$ and $h-E_4-E_5$ to $Q_6$ with the same difference. It gives $d_0=2b_0-\sum a_i$. Thus $b(L)=D\cdot L$ for $D=b_0 h-\sum a_i E_i$ modulo three. Summing over the 27 lines gives
$$
\sum_L(D\cdot L)^2=-6D^2+5(D\cdot H_X)^2 .
$$
Self-orthogonality forces $D\cdot H_X=0\bmod3$. This space has dimension six, with constants arising from $H_X$. Hence $\dim H^1(B)\le5$. Any nonzero invariant subspace of this five-dimensional quotient is the whole quotient. Given any nonradical vector, subtract its translate by a reflection in a root with nonzero pairing. This gives a nonzero root multiple, and the roots form one orbit spanning $H_X^\perp$. The radical is the line of $H_X$ modulo three by unimodularity of the blow-up lattice.

### Nonzero classes and absence of additional Jordan blocks

Let $E$ be the Jacobian of the generic section over $K_0=\mathbf C(S)$, and let $\lambda=1-\zeta_3$ on this $j=0$ elliptic curve. The kernel becomes constant over $\mathbf C(B)$: in diagonal coordinates $\operatorname{diag}(1,\zeta_3,\zeta_3^2)$ is a fixed-point-free automorphism, hence a translation, and it commutes with a nontranslation scalar of order three on a single coordinate. The latter acts on the Jacobian as one of the two primitive CM automorphisms. Thus the translation generates $E[\lambda]$.

Every $D\in H_X^\perp$ gives a point $P_D$ of this Jacobian by restriction of the divisor. The kernel of the Kummer map from $H_X^\perp/3$ over $K_0$ is totally isotropic for the intersection form modulo three. Indeed restrict to a general plane section of $S$ and the elliptic surface of its incidence with $X$. Singular fibres are integral cusps with smooth total space by the transverse local model. A geometric line supplies a section. For a fibre-degree-zero divisor the negative square of its class gives the elliptic height. Orthogonalizing against the zero section changes it by a multiple of a fibre only, with no component corrections. This is the [elliptic surface height pairing](https://arxiv.org/abs/0907.0298). The map to $X$ has generic degree four, so the height of $P_D$ is $-4D^2$. All section heights are integral. If $P_D=\lambda R$ over $K_0$, the equality restricts to the general curve and multiplication by this isogeny multiplies heights by three. Thus $D^2=0\bmod3$, and polarization gives the assertion. A six-dimensional symmetric space with one-dimensional radical has totally isotropic subspaces of dimension at most three. The Kummer image has dimension at least three.

Restriction to $\mathbf C(B)$ kills at most one dimension by inflation-restriction, since $H^1(S_3,E[\lambda])$ injects into $H^1(A_3,E[\lambda])$ of dimension at most one. The restricted classes are unramified. At good reduction the isogeny is étale on the abelian scheme. At the generic cusp over $S$ there is a type II fibre, from the transverse cusp model. Every section specializes into the connected component of the Néron model and $\lambda$ is surjective étale there over a strict henselization: on the additive special fibre its composite with its conjugate is multiplication by three, an automorphism. Hensel lifting gives divisibility locally. The finite ordering map sends divisors to divisors, and purity now gives nonzero classes in $H^1(B)$. The invariant-subspace argument above gives dimension five and the full asserted identification. In particular the geometric classes are obtained from line differences after using geometric monodromy, since the Kummer construction is functorial in the family.

Let $\tau$ be the deck transformation of $S_c\to B'$ over the algebraic closure. Invariant constant-coefficient torsors descend to $B'$. Indeed lift $\tau$ fixing a point over one of the two ramified curves, so the shift along that connected curve is zero. Each exceptional rational bridge has trivial restricted torsor, hence the same shift at both endpoints. Thus the shift is zero along the other ramified curve as well, and descent is unramified. Pullback is injective, since a nontrivial unramified cubic cover cannot be the ramified function-field extension. This identifies the invariant subspace with $H^1(B)$.

If there were a larger space, the nilpotence of $\tau-1$ in characteristic three would give $u$ with $(\tau-1)u=f^*a\ne0$. Take any two tacnodes and a path $\gamma$ between them along $\Gamma_2$, so $\rho\gamma$ is a path along $\Gamma_3$. On $S_c$ form a loop by their strict transforms on the ramified curves, one traversed backwards, joined by paths on the two exceptional rational bridges. Its homology class is $\tau$-fixed, since the ramified curves are pointwise fixed and the bridge paths change by cycles on rational curves. Thus $a$ vanishes on $\gamma-\rho\gamma$. In the $\rho$-equivariant torsor representing $a$ this evaluation is exactly the difference, up to sign, of the two fixed-point shifts: compare parallel transport and its translate. All shifts coincide, so $a=0$, a contradiction. This proves the claimed isomorphism. In particular restriction of $H^1(S_c)$ to each $R_i$ is zero since the transposition fixing $\Gamma_1$ pointwise acts by $-1$ on $H^1(B)$.

## 8. Variant with a general binary cubic and independent discriminant

There is no need to constrain the residual binary discriminant to the cyclotomic square class. This version uses the surface $V=B/\langle(23)\rangle$ remembering a single vertex $v_1$. Its plane and vertex hyperplane classes $H_V,L_V$ pull back to $H,L_1$. Thus $H_V L_V=16$ and $H_V^2=12$. A general smooth curve $C_V\in |L_V+3mH_V|$ as in Section 3 has incidence degree $16+36m$ prime to three. It can avoid the tacnodes and meet both boundary images transversely.

On the smooth locus the section now has the form $a x^3+g_H(y,z)$, the binary plane being the kernel of the restricted polar of $v_1$. The three zeros of the binary cubic constitute an unordered triple. Geometrically, ordering this triple gives a connected $S_3$-cover of $C_V$. Indeed the orientation double cover ordering the two remaining vertices is connected by the simple branching at the image of $\Gamma_1$. Over it, choosing a root of $y^3+\beta z^3$ gives a connected cubic extension by the nonmultiple-of-three valuations at $\Gamma_2,\Gamma_3$. The discriminant character of the binary triple is the product of the cyclotomic character $\chi$ with the sign interchanging these two vertices, because in diagonal coordinates the discriminant is $-27$ times a square. In particular the geometric cover just described is the complete ordering cover. Over the ground field the ordering cover is a form of the same geometric degree-six cover.

Repeat Section 4 with this curve and its ordered-root cover of degree six pulled up to the plane bundle. Require that this composed incidence remain irreducible over a prescribed finite Galois extension $M/\mathbf Q$ containing $\zeta_3$ and, if desired, the line field of $X$. This condition is available by geometric integrality and Hilbert irreducibility, with the same simultaneous local approximations. It gives $k$ of degree $16+36m$ disjoint from $M$ and a marked smooth section over $k$ with equation
$$
t_0 x^3+g(y,z)=0
$$
everywhere locally soluble. Here $g$ is the **actual binary cubic of the section** in any chosen $k$-basis. Its ordered-root algebra is a field of degree six even after adjoining $M$ to $k$. Thus the splitting group is $S_3$ independent of the prescribed finite data. Write $\epsilon$ for the sign of its action.

Over the open of $V_k$ take the surface of isomorphisms of triples from the projective roots of $g$ to those of $g_H$. A bijection is induced by a unique projective linear map $\phi_H$ over the corresponding field of definition, by sharp triple transitivity on $\mathbf P^1$. This works without ordering either triple. The smooth model $S_g$ is the twist of $S_1$: over an algebraic closure first identify $g$ with $y^3+z^3$ projectively. On the normalization over $V$ the deck transformations of the ordered triple permute the three roots. They preserve the tacnode resolution, which is canonical in the local cyclic model. The identification descends with the permutation cocycle comparing the two reference triples. In the chart over $B$ the cyclic part acts by multiplication of $s$ by cube roots of unity. An odd permutation acts on $B$ by $(23)$ and on the cyclic coordinate by inversion up to a cube root of unity. The relative sign is $\epsilon\chi$. This also follows directly from the two binary discriminants. The three components above $\Gamma_1$ are permuted as the roots of $g$: each label records which reference root cancels in the two coalescing vertex coordinates, equivalently which of the three marked flexes survives as a smooth point. Since the deck action over $B$ is trivial on geometric $H^1$, while $(23)$ acts by $-1$, the constant-coefficient fixed module of Section 7 is twisted by $\epsilon\chi$, and its geometric Picard 3-torsion version by $\epsilon$.

Choose a linear lift of $\phi_H$ at the generic point. Then $g_H\circ\phi_H=d_Hg$ for some scalar $d_H$, and the diagonal coefficient becomes $\alpha_g=a/d_H$ after dividing the equation by $d_H$. This defines a rational function modulo cubes. Over the algebraic closure the chart $(y,z)\mapsto(y,z/s)$ identifies it up to a constant and cubes with $\alpha$. Thus the three branch blocks, their multiplicities and their geometric divisor relations above apply verbatim. At the marked point the identity on the triples gives a $k$-point $P'$ and lifts may be chosen with $\alpha_g(P')=t_0$. On a slice $D$ through that point use
$$
T_t: u^3=\alpha_g/t,\qquad E_{t,g}: t x^3+g(y,z)=0.
$$
There is a marked $k$-point on $T_{t_0}$, and the previous sufficient condition for a rational point on $X$ applies by the same substitution in the first coordinate and use of $\phi_H$. The root étale algebra here is the one with sign $\epsilon$, independent of the cyclotomic quadratic extension. No change of the local selection argument requires adjoining $\zeta_3$.


## 9. Lefschetz slices and the translation kernel

The following is an additional proposed refinement. Work over the algebraic closure in this section. Let $A$ denote the smooth surface $S_c$ or its twist $S_g$, blown up once at the marked point. Write $E_0$ for the new exceptional curve and $Z$ for the sum of the 54 exceptional rational bridges. Replace the previous slice by a general member of
$$
\mathcal L=mH_c-Z-E_0,\qquad m\gg0 .
$$
This system is very ample. Indeed the map to the normal finite cover before resolving the 54 points is locally, at each bridge, the blow-up of the vertex of the cone over a rational normal cubic. This follows also from the local invariant coordinates $U^3,U^2V,UV^2,V^3$ for the quotient of the plane by scalar $\mu_3$. Its exceptional negative line bundle is relatively very ample, as is that for the disjoint marked-point blow-up. Tensor with a high power of the ample class from the normal surface. Each smooth member in the open under consideration meets $E_0$ in one point and blows down to a curve through the marked point. Allow the slice to meet the bridges away from all the $R_i$. Nothing ramifies there. Now
$$
n=24m-54,\qquad g(D)=36m^2+156m-107.
$$
Indeed the square before the final blow-up is $72m^2-162$ and the canonical intersection is $312m-54$. Jet conditions on bounded sets away from the exceptional curves are still available for all large $m$. General slices are smooth also along the exceptional curves, as their restrictions are the complete systems of degrees three or one there. The same branch monodromy proof applies.

Put $V=H_1(D,\mathbf F_3)$ with its symplectic pairing. Identify the image of $H^1(A)$ with a subspace $T\subset V$ by Poincaré duality, and let $U=T^\perp$. Lefschetz injectivity gives $\dim T=5$. This space is isotropic. Indeed the first cohomology comes from $B'$ and the slice class before the marked-point blow-up is the pullback of $mH$ minus the exceptional divisor on $B'$. Its cup pairing therefore has a factor three by the degree of the cyclic cover. The marked-point correction does not affect the pairing.

**Linear geometric monodromy.** It is the pointwise stabilizer $G$ of $T$ in $\operatorname{Sp}(V)$. Here are details over $\mathbf F_3$. By the Lefschetz pencil construction the vanishing cycles span the kernel of $H_1(D)\to H_1(A)$, namely $U$. This form works with integral and finite coefficients: blow up the base points of the pencil and apply van Kampen over the complement of the singular values using an exceptional section. Filling each singular fibre kills the corresponding vanishing loop and the loop around that value. The monodromy relations are already consequences of killing the vanishing loops by the Dehn twist formula. Abelianizing gives the assertion. A general singular section is irreducible with one ordinary node, by the tangent incidence and Bertini for a large system. Indeed a general tangent point is away from the exceptional set, and after imposing a double point there one still has arbitrary bounded jets away from it and full restriction to the exceptional curves. On blowing up that point the strict system is free and gives a map of surface image. The discriminant is irreducible as the image of the projectivized conormal bundle. Meridians give transvections and are conjugate, as in the [Picard–Lefschetz discussion of Illusie](https://www.imo.universite-paris-saclay.fr/~luc.illusie/vanishing1b.pdf#page=13). They normally generate the fundamental group of the smooth locus since the parameter projective space is simply connected. Thus the collection of vanishing vectors with both signs is a single orbit up to sign. Its graph of nonorthogonal pairs is connected: all the generating transvections preserve each component, and the span is not totally isotropic.

This collection contains every vector of $U\setminus T$. To see this, express such a vector as a shortest sum of members $a_i$. Any two must be orthogonal, or their sum is again a member by transvection. For any member $b$, two equal nonzero pairings $(a_i,b)=(a_j,b)$ are impossible: $a_i+b$ and $a_j-b$ would be nonorthogonal and could be combined. Thus $b$ meets at most two summands, with opposite pairings if two. Since the sum is not in the radical, some $b$ meets exactly one, say $a_1$. If there is another summand, a shortest graph path from $a_1$ to it yields a vector $c$ meeting both by summing the interior of the path. If $b,c$ are orthogonal replace $b$ by $b+a_1$. One of $c\pm b$ now meets these two summands with equal nonzero pairings, a contradiction. The shortest sum has length one.

For $x\in T$ and $y\in U\setminus T$, the product of transvections along $x+y$ and $x-y$ times the inverse square of that along $y$ is the square of that along $x$. This supplies all transvections with direction in $U$. They generate $G$: choose a symplectic complement $W$ to $T$ in $U$, write $V=T\oplus W\oplus T^*$, and first generate $\operatorname{Sp}(W)$. Products in directions $y+t$ and $y$ for $y\in W,t\in T$ give all elementary shears $W\to T$ modulo the center, and the transvections in $T$ give the central symmetric maps $T^*\to T$. The action on $T$ is pointwise trivial since its classes come from the ambient surface. The branch ordering action $S_n^3$ is independent: a generic tangency in one block takes place on a smooth curve, and a generic nodal member is transverse to the branch away from its node. Thus the two types of meridians each act trivially on the other's data.

**Relative monodromy.** Let $R$ be all marked branch points on $D$, $M=\mathbf F_3[R]^0$ the degree-zero subspace, and $d_i$ the sum of the points of the $i$-th block as a vector in $M$ (recall $3\mid n$). Put $K=\langle d_1-d_2,d_1-d_3\rangle$. The kernel of the linear and permutation actions on the sequence
$$
0\longrightarrow V\longrightarrow H_1(D,R;\mathbf F_3)\longrightarrow M\longrightarrow0
$$
acts by translations. The proposed exact translation group is
$$
\operatorname{Hom}_{\mathbf F_3}(M/K,U).
$$
These are also the translations on the simultaneous third-root torsors for degree-zero sums of marked points. To see the identification, join an integral degree-zero divisor by paths in $D$ and take one third of their Abel–Jacobi integrals. Changing paths by closed cycles changes this lift by the homology class modulo three. For a block sum use the integral divisor $R_i|_D-nP'$, with $P'$ the marked section. Its subtracted term vanishes modulo three.

The upper inclusion follows first from the map to $H_1(A,\bigcup R_i)$. The map from $H_1(A)$ to this fixed relative group is injective because the first cohomology of $A$ restricts trivially to every $R_i$. Thus any translation takes values in $U$. Next the divisions of $R_i-R_j$ from Section 7 restrict to global third roots on the moving curves, so all translations annihilate $K$.

For the lower inclusion, first degenerate to a general node on one of the $R_i$, with both tangent directions transverse to that curve. The ordinary incidence and tangency jet conditions are independent in the high linear system. In local smoothing coordinates one has the model $uv=t$ with the marked curve $u+v=w$, up to changes that preserve the local topology. For example one can take a real positive $w$ and very small positive $t$, where the two marked points have positive real $u$ on opposite sides of the annular core $|u|=\sqrt t$. The arc joining them from the tangency $w^2=4t$ crosses this core once. These features persist under small higher-order terms by choosing the parameters at the same scales near the transverse node. The node meridian acts as a Dehn twist along the core $\delta$ disjoint from the marked points. The tangency meridian is a half-twist exchanging $a,b$ along the arc $\gamma$. On relative homology the latter adds to a class of boundary $m$ the arc times $\pm(m_a-m_b)$, as follows by moving its endpoints in a disk. The Dehn twist changes $\gamma$ by $\pm\delta$ and fixes the boundary. Their commutator gives the translation
$$
m\longmapsto\pm(m_a-m_b)\delta .
$$
Conjugating by the independent linear and permutation groups fills $U$ times all within-block coordinate differences. This gives every homomorphism annihilating $\langle d_1,d_2,d_3\rangle$. This is one dimension of the source short of $M/K$.

For the missing direction, consider translations evaluated at $d_1$. Their image is a $G$-invariant subspace of $U$. Any such subspace not contained in $T$ is all of $U$ by the symplectic action on $U/T$ and the shears. Suppose the image were contained in $T$. The cocycle of one lift of $d_1$ would then factor, modulo $T$, through $G\times S_n^3$ with coefficients $V/T$. We have
$$
H^1(G\times S_n^3,V/T)=0 .
$$
In fact the symmetric factors have no quotient of order three. For $G$ use its Levi subgroup $\operatorname{Sp}(W)$ and unipotent radical $N$. The first cohomology of the Levi with $V/T=W\oplus T^*$ vanishes since $-1$ acts by $-1$ on $W$ and the Levi is perfect in the dimensions here. Normalize a cocycle to vanish on the Levi. Its projection on $N$ to $T^*$ is a Levi-equivariant additive map from $N^{\rm ab}=W\otimes T$, hence zero. The abelianization follows from the usual block matrices: commutators of elementary shears with $W$-directions of pairing one span all central symmetric maps, since two is invertible. The remaining cocycle on $N$ is an equivariant additive map $W\otimes T\to W$, therefore evaluation on an element of $T^*$. It is the coboundary of that element in $V/T$. This proves vanishing.

We can therefore change the lift so all its monodromy differences lie in $T$. They now form a homomorphism. Tangency meridians fix the total of a block, including its lift, by the half-twist formula. Node meridians change the lift by multiples of a vanishing vector outside $T$, so change it by zero. These and meridians for meeting one of the finitely many excluded boundary points suffice, by simple connectivity of the ambient projective parameter space. The latter meridians act trivially because both the curve and its reduced marked divisors extend smoothly there generically. This would give an invariant third root of $\mathcal O_D(R_1-nP')$ on the geometric generic curve of the linear system.

Such a root is impossible. An invariant point of the finite root scheme gives a rational point of the root scheme over the parameter function field, and the marked section ensures that this is an actual line bundle. Extend it by taking a divisor closure on the smooth universal incidence variety. This variety is a projective bundle over $A$. Its Picard group is the sum of the group of $A$ and the parameter hyperplane class. A divisor trivial on the generic fibre is, modulo a principal divisor, vertical. Every divisorial vertical component is a pullback from the parameter space: fibres have pure dimension one and the generic fibre over any prime divisor of the parameter space is reduced and irreducible, by the discriminant description above. Consequently $R_1-nE_0$ would be divisible by three in $\operatorname{Pic}(A)$. Its intersection with any one of the exceptional rational bridges is one, a contradiction. This proves the missing direction and the translation formula.

This computation addresses geometric monodromy. Arithmetic shifts on the divided block differences, and the effect of the five-dimensional arithmetic module on simultaneous Selmer conditions, require separate arguments.


## 10. Arithmetic effect of the block divisions

Use the general binary variant of Section 8 and the notation of Section 9. Put $\mathcal R=H_X^\perp/3\big/\operatorname{rad}$. To pass from cohomology to $V=H_1(D,\mathbf F_3)=J_D[3]$ one tensors the restricted cohomology classes by the cyclotomic character. Hence $T=\epsilon\mathcal R$. The block subspace $K$ has diagonal line $\Delta=\langle d_1+d_2+d_3\rangle$, and $K/\Delta$ is the sign character $\epsilon$ of the three roots.

Each line $L$ gives a compatible division of block differences on the surface, hence a lift $s_L$ of $K$ into the relative space on the curve. Use
$$
3D_{ij,L}=R_i-R_j-\operatorname{div}\left((g_i/g_j)(P_L)\right),
$$
where $P_L$ is the plane section point of $L$. Here the forms $g_i$ can be taken to be fixed linear forms cutting out the three roots of $g$ in the binary coordinates transported by $\phi_H^{-1}$. Scaling those forms has no effect on the divisors. In particular $D_{ij,L}+D_{jk,L}=D_{ik,L}$, and the entire system is Galois-equivariant with its three labels and $L$ both transported.

For two lines $L,M$, the difference between their divisions lies in $\operatorname{Pic}(S_{g,\bar k})[3]$. The Kummer class in the surface function field is represented, up to sign, by
$$
\frac{(g_i/g_j)(P_L)}{(g_i/g_j)(P_M)} .
$$
Indeed on the generic diagonal cubic the function $g_i/g_j$ has divisor $3(Q_i-Q_j)$, with $Q_i$ and $Q_j$ the respective flexes in the binary line. Evaluation on the divisor $P_L-P_M$ is the usual Kummer pairing at the 3-torsion class $Q_i-Q_j$. One way to see this is to choose a divisor $Z$ with $3Z\sim P_L-P_M$ over a separable closure and a function $h$ with divisor $3Z-(P_L-P_M)$. Evaluating Weil reciprocity on $h$ and $g_i/g_j$ gives the cube root $(g_i/g_j)(Z)/h(Q_i-Q_j)$ of the displayed ratio. Its Galois discrepancy is the Weil pairing on the Kummer cocycle, up to the convention for inverses. As usual the divisors can be moved to avoid coincident support.

The three flexes are collinear, so cyclically ordered differences are the same nonzero point of $E[\lambda]$. Pairing with this point on $E[3]$ kills exactly $E[\lambda]$ and identifies its quotient with $\mu_3$. Thus the differences of the divisions are the restrictions of the $\lambda$-Kummer classes in Section 7 up to a common nonzero scalar and sign according to the order of the indices. In particular they annihilate $\Delta$. The map from line differences modulo three to the fixed part is the identification $\mathcal R\to\mathcal R$ up to one scalar: the map is nonzero by Section 7, the radical is killed by geometric monodromy and dimension, and every endomorphism commuting with the reflections is scalar. For the last assertion, a commuting map preserves the negative eigenline of each reflection, and these lines are one orbit spanning the module. This description can be made over the geometric family before arithmetic specialization. Equivalently on a full-$W(E_6)$ example it follows from arithmetic equivariance and independence of the root data.

Consequently the discrepancy of the chosen lift on $K$, valued in $\operatorname{Hom}(K/\Delta,T)=\mathcal R$, is, up to scalar, the cocycle
$$
\sigma\longmapsto [\sigma L-L] .
$$
At full $W(E_6)$ this generates $H^1(W(E_6),\mathcal R)\simeq\mathbf F_3$. Indeed a cocycle on the six simple reflections takes values in their one-dimensional negative eigenspaces. All six constants can be realized by $s\mapsto[(s-1)D]$ for $D\in\operatorname{Pic}(X)/3$, since pairing against the six simple roots is surjective by unimodularity and primitivity of $H_X^\perp$. The kernel in the seven-dimensional domain is the line of $H_X$. The degree-zero subspace produces the five-dimensional space of coboundaries. Thus the image of a line, of degree one, generates the quotient.

Finally there is a retraction over the ground field from the ambient relative group to ambient homology. Use the map of pairs
$$
(A,\bigcup R_i)\longrightarrow (B^{\rm tw},\Gamma_1),
$$
where $B^{\rm tw}$ is $B$ with the $(23)$-twist by $\epsilon\chi$. The target relative first homology is the absolute first homology of $B^{\rm tw}$ since $\Gamma_1$ is connected and its first homology maps to zero. The absolute first homology of $A$ maps isomorphically there. This accounts for the ambient quotient of relative monodromy without an extra extension. At full Weyl image independent of the binary data, the lift on $K$ given above also has zero projection to this quotient, since changing $L$ changes it by an element of $T\subset U$ and there is no nonzero equivariant map from $K$ to the ambient quotient. These constraints leave an arithmetic Selmer problem. They do not prove simultaneous solubility.
