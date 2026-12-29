> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Fixed-input circle methods after descent on a smooth cubic surface

26 December 2026. Let $X/\mathbb Q$ be any smooth projective cubic surface. For a universal torsor $T$ over $X$, the geometric arguments apply to every twist after base change to $k=\overline{\mathbb Q}$. They make no assumption that $X(\mathbb Q)$ is nonempty.

**Conclusion.** I do not obtain a terminating algorithm or a proof of existence from adelic admissibility. I obtain an obstruction to replacing the full torsor by a high-rank system, including the mixed-degree version, and two estimates showing where standard Fourier main terms fail. A rational map from a complete intersection of degree prime to three would already certify solubility without analytic estimates. Constructing such a map from adelic data remains a separate problem.

## 1. The ring of functions on the full torsor

Over $k$ write $H=-K_X$, so $H^2=3$ and $\operatorname{Pic}X$ has rank seven. The universal torsor is the product over $X$ of the punctured dual line bundles of a basis of $\operatorname{Pic}X$. Consequently
$$
S=\Gamma(T,\mathcal O_T)=\bigoplus_{D\in\operatorname{Pic}X} H^0(X,\mathcal O_X(D)).
$$
The morphism $T\to C=\operatorname{Spec}S$ is an open immersion. Indeed, on the nonvanishing open of an anticanonical section the base is affine and so is the torsor. The corresponding localization of $S$ gives precisely its functions, and these opens cover $T$.

Grade by $H\cdot D$. By [Batyrev–Popov, Theorem 3.2](https://arxiv.org/pdf/math/0309111#page=6), the 27 line sections $x_L$ of degree one generate $S$. The cone $C$ has dimension nine in $\mathbb A^{27}$ and codimension 18. There are no linear relations since the Picard degrees are distinct. For each line $L$, the residual pencil $|H-L|$ has five reducible fibres, with distinct pairs of lines giving five monomials $x_i x_j$. Their images span a two-dimensional space of sections, any two being linearly independent. Thus we have three independent quadrics for each $L$. The supports for different $L$ are disjoint since an intersecting pair determines its plane and the third line. These 81 quadrics generate the ideal by [Laface–Velasco, Theorem 9.1](https://arxiv.org/pdf/0707.3251#page=20), with the explicit count in [Derenthal](https://arxiv.org/pdf/math/0603111#page=7). For the lower bound below only independence is needed.

At the cone vertex all 81 survive modulo the maximal ideal times the defining ideal, by degree. This is a minimal embedding since there are no linear relations. Hence the local ring at the vertex is **not a complete intersection**, including after adjoining polynomial and Laurent variables and localizing at any closed point above the vertex. In the completed minimal regular presentation the kernel still needs at least 81 generators in codimension 18.

The homogeneous-space presentation does not turn the 81 quadrics into three scalar equations. [Serganova–Skorobogatov, Theorem 2.5](https://arxiv.org/pdf/0806.0089#page=10) uses three translated cones for degree three. Their [Theorem 4.4](https://arxiv.org/pdf/0806.0089#page=16) assumes a rational point in the descent to the ground field.

## 2. An obstruction independent of the choice of coordinates

Put $V=T\times\mathbb A^a\times\mathbb G_m^b$ over $k$, allowing removal of a further closed subset of codimension at least two. As the product is smooth, this removal does not change its global functions. Their ring is $S[u_1,\ldots,u_a,t_1^{\pm1},\ldots,t_b^{\pm1}]$.

**Claim.** $V$ is never isomorphic to an open subset of an affine locally factorial complete intersection. More generally, suppose $Y\subset\mathbb A^n$ is cut out by $R$ polynomials $F_i$ and $V$ is isomorphic to an open subset of $Y$. Then
$$
\operatorname{codim}_{\mathbb A^n}\{x\in Y:\operatorname{rank}J_F(x)<R\}\ \le R+3. \tag{1}
$$

For the first assertion one may work on the integral component meeting the open subset, since locally factorial components are disjoint. The codimension-one components of the complement form the support of an effective Cartier divisor. Its complement $Y'$ is affine, since its inclusion into the affine base is affine locally on the base, being locally a principal open. The remaining complement has codimension at least two in the normal scheme $Y'$, hence $\Gamma(V,\mathcal O)=\Gamma(Y',\mathcal O)$. The latter ring is locally a complete intersection, contrary to §1. The argument even works if the codimension-one boundary is only set-theoretically Cartier locally.

If (1) failed, every component of $Y$ would have codimension $R$. Indeed every component has codimension at most $R$ by the height theorem and a smaller-codimension component would be entirely deficient. Thus $Y$ is locally a complete intersection and is regular through codimension three by the Jacobian criterion. It is locally factorial by [Grothendieck, SGA 2, XI, Corollary 3.14](https://grothendiecksga.com/read/sga2/en/XI-3.html). This contradicts the first assertion.

In particular the ambient Birch rank $B=\operatorname{codim}_{\mathbb A^n}\{x:\operatorname{rank}J_F(x)<R\}$ is at most $R+3$. The same upper bound holds for the joint Jacobian of the leading forms, even if degrees vary. Each nonzero maximal minor of the leading Jacobian is the top part of the corresponding minor, so the defining ideal of the leading rank locus lies in the highest-degree initial ideal of the actual minors. Passage to the initial ideal preserves dimension.

### Equal degrees and pencils

Let $F_i$ now denote the leading forms, all of degree $d\ge2$, and let $c(G)$ denote the geometric codimension of $\nabla G=0$. In the incidence variety of $(x,[\lambda])$ with $\nabla(\lambda\cdot F)(x)=0$, the projection to $x$ has image the deficient locus. The parameter dimension is $R-1$, so some algebraic $[\lambda]$ gives
$$
c(\lambda\cdot F)\le B_{\rm top}+R-1\le 2R+2.
$$
For a sum of homogeneous forms of the same degree, the gradient zero set contains the intersection of the individual gradient zero cones. These meet at the origin, so the codimension is at most the sum of the codimensions. When the system is over $\mathbb Q$, the Galois span of the coefficient vector has a nonzero rational vector by descent, expressible in a basis of at most $R$ conjugates. Taking a real or imaginary part uses at most two conjugates. We obtain
$$
\min_{\lambda\in\mathbb Q^R\setminus\{0\}} c(\lambda\cdot F)\le 2R(R+1),\qquad
\min_{\lambda\in\mathbb R^R\setminus\{0\}} c(\lambda\cdot F)\le 4R+4.
$$
This excludes [Schindler, Theorem 1.1](https://arxiv.org/pdf/1403.7156#page=2), which needs the rational minimum strictly greater than $(d-1)2^{d-1}R(R+1)$. It excludes the real quadratic rank criterion strictly above $8R$ in [Rydin Myerson, Theorem 1.2](https://arxiv.org/pdf/1512.06003#page=2). The Hessian criterion of [Yamagishi, Theorem 1.2](https://arxiv.org/pdf/2304.02620#page=2) also fails. For $d>2$ the Hessian kills the tangent space at a general smooth point of a largest component of the reduced gradient zero locus, so its rank there is at most $c(G)$. Thus $n-\mathcal H_G\le 2c(G)$ in his notation. For quadrics the corresponding quantity is $c(G)$. Even the smaller threshold $(d-1)2^{d-1}R(R+1)$ is out of reach.
