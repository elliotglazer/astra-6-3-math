> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A bounded-degree reduction for all smooth cubic surfaces

This argument has no genericity assumption on the geometric type or the Galois action on the lines. It gives an exact equivalence to an arithmetic search in simultaneous twists of curves. The field degree is bounded, but neither its discriminant nor the twist heights are bounded. This is not a decision algorithm.

Let $X\subset\mathbf P^3_k$ be a smooth cubic surface over a number field. The following construction either establishes $X(k)\ne\varnothing$ directly, or gives finitely many smooth projective parameter curves $C$ over extensions $k_0/k$ of degree prime to three with functions $f,g\in k_0(C)^\times$. Retain a nonempty open on each where both are units and the coordinates used below are defined.

**Equivalence.** The surface has a $k$-point if and only if for one of these curves there is a field $L\supset k_0$ of degree over $k$ prime to three and at most $32$, and a parameter $s\in C(L)$ in the indicated open, such that
\[
 X_0^3+f(s)X_1^3+g(s)X_2^3=0
\]
has a projective $L$-point. These are diagonal, equianharmonic genus-one curves. Each parameter curve maps with degree at most four to a curve of genus at most three, or arises from the rank-one case below.

Equivalently there are $L$ as above and $a,b\in L^\times/L^{\times3}$ for which the two curves
\[
 E_{a,b}:\ X_0^3+aX_1^3+bX_2^3=0,\qquad
 T_{a,b}:\ u^3=f/a,\quad w^3=g/b\quad\text{over }C_L
\]
both have zero-cycles of degree prime to three. Take the smooth compactification of the open finite étale cover defining $T_{a,b}$, with all its components. In this criterion one can require $E_{a,b}(L)\ne\varnothing$.

## 1. The Hessian parameter curve

Write $F(v)=T(v,v,v)$ for the cubic and its symmetric polarization. Set $Q_v=T(v,-,-)$ and $A_v=T(v,v,-)$. Smoothness ensures that $A_v$ never vanishes as a linear form for a projective point $v$. The Hessian determinant $\det Q_v$ is a nonzero quartic. Indeed the gradient map is a morphism $\mathbf P^3\to\mathbf P^3$ pulling back $\mathcal O(1)$ to $\mathcal O(2)$. It is therefore finite surjective and is generically étale in characteristic zero. Its differential, given by the Hessian matrix, has full projective rank generically, and the radial vector has nonzero image by Euler's identity.

Intersect the quartic with a $k$-plane on which its equation does not vanish identically. In the resulting effective degree-four cycle some geometric component has degree $d$ and Galois orbit size $e$ both prime to three. Otherwise the total degree would be divisible by three. We have $ed\le4$. Let $k_1$ be its field of definition and $R$ its normalization. Thus $[k_1:k]=e$ and the pullback of the plane hyperplane bundle has degree $d$ on $R$. In particular $g(R)\le3$. The points of any fixed finite excluded subset can be avoided when taking a hyperplane divisor.

If $F$ vanishes on $R$, a moving hyperplane divisor provides a zero-cycle on $X$ of degree $ed$ over $k$. Apply [Alexeev–Schreieder](https://arxiv.org/pdf/2609.15930) to obtain $X(k)\ne\varnothing$. Hence assume $F$ generically nonzero on $R$.

## 2. The rank-one case

If a point $v$ with $\operatorname{rank}Q_v=1$ is available over an extension of $k_1$ of degree prime to three and at most $2d$, it already gives a suitable family. This includes the case of generic rank one by a hyperplane section, and the case of any isolated such point of $R$ of degree prime to three, since it lies on the zero divisor of a nonidentically zero two-by-two minor of degree two.

Indeed a rank-one $Q_v$ has $F(v)\ne0$ because $A_v\ne0$. With $W=\ker A_v$, polarization gives
\[
 F(tv+w)=F(v)t^3+F(w),\qquad w\in W.
\]
The ternary cubic on $W$ is smooth by smoothness of $X$. Take a pencil of two-dimensional subspaces $U\subset W$ through one fixed vector line. A general such choice gives separable binary restrictions, and every general point in $\mathbf P^3$ lies on one of the planes $\mathbf P(kv\oplus U)$. In characteristic zero a separable binary cubic diagonalizes over an extension of degree at most two, as recalled below. Thus the pencil and the possible degree-two base change suffice. Including the initial extension the bound for parameter degrees in this case is $4ed\le16$.

From now on the generic rank on $R$ is two or three and every rank-one parameter on $R$ has degree divisible by three over $k_1$.

## 3. The planes and their binary cubics

For a general parameter $v\in R$ put $W_v=\ker A_v$. The rank of $Q_v|_{W_v}$ is one or two since $v$ is nonisotropic and orthogonal to $W_v$. Its null quadric in $\mathbf P(W_v)$ is a double line or two distinct lines. Each reduced line gives a two-dimensional totally isotropic subspace $U$ over an extension of degree at most two. On the corresponding plane,
\[
 F(tv+u)=F(v)t^3+F(u),\qquad u\in U,
\]
by the two vanishings $T(v,v,u)=T(v,u,u)=0$. Use all components of the finite cover of $R$ parametrizing these choices over the generic point, normalized and compactified. Each has degree one or two, counting a possible constant extension.

If the binary cubic $F|_U$ is inseparable at the generic point of any component, it has a repeated root defined over that function field, since a nonzero binary cubic cannot have two different repeated roots. The zero polynomial would give the same conclusion by taking any vector line. This yields a rational map from that component to $X$. A pullback of a moving degree-$d$ hyperplane divisor gives a zero-cycle of degree prime to three over $k$. Again the degree theorem proves $X(k)\ne\varnothing$.

Otherwise the binary cubic diagonalizes after extending by at most a square root. For clarity, its binary Hessian quadratic has two distinct roots over the algebraic closure. This can be checked after carrying its three distinct projective roots by a projective transformation to those of $y^3+z^3$. In these coordinates the two Hessian roots are the coordinate points. Thus after splitting the quadratic, the basis of the two rational Hessian directions diagonalizes the original cubic, by uniqueness of those directions up to exchange and rescaling. After this last cover, divide the plane equation by $F(v)$ and obtain $f,g$ as stated. If a cover is not geometrically integral, use its components over their separate constant fields. The total generic degree of successive covers over $R$ is at most four, with all component degrees powers of two.

## 4. The bound on the degree of the field of a parameter

Assume $X(k)\ne\varnothing$. By [Segre's theorem, or Kollár](https://arxiv.org/abs/math/0005146), $X(k)$ is Zariski dense. Take a general $P\in X(k)$ and consider the condition
\[
 D(v,P)=F(v)Q_v(P,P)-A_v(P)^2=0 .
\]
It has degree four in $v$ and degree two in $P$. For any nonexcluded $v$ it is the condition that
\[
 u=P-\frac{A_v(P)}{F(v)}v
\]
lie in one of the allowed subspaces $U$. At a parameter with $F(v)=0$ the quadratic in $P$ is nonzero since $A_v\ne0$. With $F(v)\ne0$ it vanishes identically in $P$ precisely at rank one. No nonzero quadratic vanishes identically on the integral cubic surface. Thus for a general $P$ its degree-$4d$ zero divisor on $R$ is defined, and every member of any prescribed finite exceptional set other than the rank-one parameters is avoided. Contributions at the rank-one parameters are all multiples of three over $k_1$ by the previous case split.

There is consequently a nonexceptional closed point $v$ in the divisor with degree prime to three and at most $4d$ over $k_1$. The choice of $U$ containing $u$ costs no field extension for a general $P$. In the double-line case the subspace is unique. In the two-line case it is unique unless $u$ belongs to the radical of $Q_v|_{W_v}$. The exceptional $P$ would then lie in the projective line spanned by $v$ and this radical. As $v$ varies these lines form an incidence of dimension at most two, and their intersections with $X$ have dimension zero since $v\notin X$. The union of such intersections has dimension at most one. Excluding its closure proves uniqueness. Thus $U$ descends to the residue field of $v$.

Only the binary diagonalization may cost one further factor two. The total degree over $k$ is at most $e(4d)2\le32$, prime to three. All exceptional sets for the successive finite covers and coordinates may be removed at the start, by taking their images in $R$. This proves the claimed forward implication. Conversely, a soluble diagonal section over an extension of degree prime to three gives a point of $X$ over that extension and hence a $k$-point by the cubic surface degree theorem.

## 5. Simultaneous twisting

Given a soluble section, take $a=f(s), b=g(s)$ modulo cubes. The common twist cover has the point $u=w=1$ with these representatives, while the diagonal curve is the original section.

Conversely, zero-cycles of degree prime to three on the two curves can be moved off the omitted finite sets. This follows by Riemann–Roch on the smooth proper curves, or componentwise after passing to the constant fields. A genus-one plane cubic of index prime to three has a rational point because a hyperplane gives degree three, and a divisor of degree one is linearly equivalent to an effective divisor by Riemann–Roch. Take the product of the cycles and use the plane coordinates, replacing $X_1,X_2$ by $X_1/u,X_2/w$. This gives a zero-cycle of degree prime to three on $X$ and proves the equivalence.

The result isolates a simultaneous-twist problem. Even with decision procedures for every fixed pair, the list of $L$, $a$ and $b$ in this criterion is infinite. No step bounds the first successful input or certifies that no such input exists.
