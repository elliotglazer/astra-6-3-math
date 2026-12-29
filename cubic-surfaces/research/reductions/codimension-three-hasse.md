> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Lifting linear divisors and the codimension-three Hasse principle

Research argument for independent review, 21 December 2026.

Let \(F\) be a cubic in \(n\ge6\) variables over \(\mathbf Q\), and let \(X\subset\mathbf P^{n-1}\) be its projective hypersurface. Suppose the geometric singular locus has dimension \(n-5\), hence codimension three in \(X\). **If \(X\) is everywhere locally soluble, then \(X(\mathbf Q)\ne\varnothing\).** This argument is unconditional. The case \(n=8\) is a three-dimensional singular locus, and \(n=7\) gives a singular surface.

The issue in slicing to a cubic threefold is the possible nine-node case, where the cited theorem for the section only promises a Brauer–Manin criterion. The lifting lemma below excludes this case as a general section of a nonconical cubic in at least seven variables. In six variables the same lemma gives a pair of cubic norms over at most a quadratic extension.

## 1. A linear divisor in a general section lifts

Work geometrically in characteristic zero. Write \(F(v)=B(v,v,v)\) on the \(n\)-dimensional vector space \(V\). Suppose \(\dim\operatorname{Sing}X=n-5\). Let \(H\subset V\) be a general vector five-space. By Bertini the cubic \(X_H\) has only finitely many singular points. Every projective plane \(\mathbf P P\subset X_H\) is the section of a linear divisor on \(X\), namely \(\mathbf P W\) for a vector \((n-2)\)-space \(W\) with \(W\cap H=P\).

To prove this, choose \(H=P\oplus\langle e_1,e_2\rangle\) and put \(q_z(x)=3B(x,x,z)\) on \(P\). Then \(q_1=q_{e_1}\) and \(q_2=q_{e_2}\) form a regular sequence. Their common zeros on the plane are singular on \(X_H\), hence finite. Choose a linear form \(\alpha\) avoiding these finitely many points. Multiplication by \(\alpha\) is injective on the graded ring \(k[P]/(q_1,q_2)\), since the complete intersection is Cohen–Macaulay of dimension one and has no embedded prime at the origin. Also \(q_1,q_2\) have no nonzero linear syzygy.

For a general \(H\), each such plane deforms over every formal variation of \(H\). Indeed, use the reduced incidence of pairs \((P,H)\) in the flag variety satisfying \(F|_P=0\). Its projection onto the Grassmannian of five-spaces is proper. Remove images of nondominating components. The fibres above the open where \(X_H\) has isolated singularities are finite, since their tangent vectors are linear syzygies between \(q_1,q_2\). Generic smoothness in characteristic zero, shrinking the base once more, makes the projection étale at every remaining point. Thus any formal arc in the base lifts starting from the chosen plane.

For \(z\notin H\), vary the five-space by replacing \(x\in P\) with \(x+\tau\alpha(x)z\) and leaving \(e_1,e_2\) fixed. The moving plane is parametrized by
\[
 x+\tau\alpha(x)z + L_1(\tau,x)e_1+L_2(\tau,x)e_2,
 \qquad L_i=\sum_{j\ge1}\tau^j L_{ij}(x)
\]
with \(L_{ij}\) linear. The coefficient of \(\tau\) gives
\[
                    \alpha q_z+L_{11}q_1+L_{21}q_2=0 .
\]
Hence \(q_z\in(q_1,q_2)\), so \(q_z\) belongs to their constant span. This holds also for \(z\in H\). Set \(W=\{z:q_z=0\}\), of dimension \(n-2\), with \(W\cap H=P\).

For \(z\in W\setminus H\) the first equation implies \(L_{11}=L_{21}=0\). The coefficient of \(\tau^2\) gives
\[
              3\alpha^2 B(x,z,z)+L_{12}q_1+L_{22}q_2=0 .
\]
Cancel \(\alpha^2\) modulo the quadrics. The ideal contains no linear form except zero, so \(B(x,z,z)=0\) identically on \(P\), and \(L_{12}=L_{22}=0\). The coefficient of \(\tau^3\) is now
\[
               \alpha^3 F(z)+L_{13}q_1+L_{23}q_2=0 .
\]
It implies \(F(z)=0\). This proves \(F|_W=0\).

There are only finitely many such \(W\) on \(X\). For any linear divisor \(\mathbf P W\) the two normal quadrics have common projective zeros in \(\operatorname{Sing}X\), of dimension at most \(n-5\), hence codimension at least two in \(\mathbf P W\). They therefore have no linear syzygies. The tangent space of the parameter scheme of linear divisors at \(W\) is zero, as follows by differentiating \(F\) on graphs of maps \(W\to V/W\). This proves finiteness.

## 2. A nine-node section forces a cone or a Perazzo fourfold

Suppose the general five-space section has the geometric configuration of nine planes \(\mathbf P P_{ij}\) from [Shepherd-Barron, Lemma 3.1 and the proof of Proposition 3.2](https://arxiv.org/pdf/1210.5178#page=4). In that configuration each row and each column is a hyperplane section of the cubic threefold, with all six hyperplanes distinct. The nine plane intersections have the prescribed row and column incidence. The statement of Lemma 3.1 assumes that no singular point is rational over the ground field, which is automatic in the arithmetic application below.

The lifted nine linear divisors \(\mathbf P W_{ij}\) have the same row and column hyperplane containments. To see this precisely, there are only finitely many linear divisors on the original \(X\), independently of \(H\). The general five-space meets each and each of their pairwise intersections in the expected dimension. Two planes in the same row meet in a projective line, so their lifts meet in vector dimension \(n-3\) and span an ambient hyperplane. The third lift in that row belongs to this hyperplane. Otherwise its intersection with that fixed hyperplane would cut the general five-space in vector dimension two, whereas all three dimensions of its plane are in the hyperplane. The same reasoning applies to columns. These general-position requirements concern only finitely many fixed subspaces. Write the six distinct ambient hyperplanes as \(x_i=0\) and \(y_j=0\), where \(W_{ij}=\ker x_i\cap\ker y_j\).

On \(\ker x_i\) the cubic vanishes on the three distinct hyperplanes defined by the \(y_j\), and thus equals \(c_i\prod_jy_j\) there. The restriction of \(\prod_jy_j\) to \(\ker x_i\cap\ker x_k\) is nonzero for \(i\ne k\), since otherwise some \(W_{ij}=W_{kj}\). The constants \(c_i\) therefore coincide. Subtracting their common multiple of \(\prod_j y_j\) yields
\[
                    F=c\prod_j y_j+d\prod_i x_i .
\]
If the six forms fail to span the dual of the ambient vector space, their common kernel contains a nonzero vector, necessarily a vertex. This always applies in dimension at least seven. Existence of a geometric vertex is a rational linear condition \(B(z,V,V)=0\) on \(z\) for a rational cubic, and gives a rational point.

It remains to consider \(n=6\) and six independent forms. By integrality \(c,d\ne0\), so geometrically \(X\) is the Perazzo fourfold. Its singular locus is the union of the nine lines joining each of the three \(x\)-coordinate points to each of the three \(y\)-coordinate points. The six points are exactly the intersections among these lines. Thus the two triples are intrinsic, as the two sides of a connected bipartite graph. They are Galois stable individually after passing to a field \(K\) of degree at most two over \(\mathbf Q\).

The corresponding dual coordinate hyperplanes are stable in triples too, since each is spanned by the five complementary coordinate points. Choose equations for the hyperplanes equivariantly over \(K\), by choosing one nonzero coefficient to normalize to one in a fixed \(K\)-basis for each Galois orbit. The equation for \(X_K\) thus becomes
\[
                       N_{E/K}(u)=a N_{L/K}(v)
\]
with \(a\in K^\times\), and \(E,L\) the cubic étale algebras of the two triples. The six independent equations identify the ambient six-space over \(K\) with \(E\oplus L\), as can be checked after base change to the algebraic closure.

If either algebra is not a field, a nonzero vector of norm zero in that summand gives a point. Otherwise local solubility over \(K\) puts \(a\) in the product of the two local norm groups at every place. Indeed if both local algebras are fields then a projective point has both entries nonzero, and otherwise a split factor of degree one already gives all norms. These local choices give idèles, since units are norms of units at unramified places and \(a\) is a unit almost everywhere. By [Pollio–Rapinchuk, Proposition 13](https://arxiv.org/pdf/1203.0359#page=9) the product of the norm groups of any two prime-degree field extensions of the same degree satisfies the multinorm principle, including when the fields coincide. Hence \(a\) is a quotient of global norms and \(X(K)\ne\varnothing\). Quadratic descent gives a rational point. For a genuinely quadratic point take its line with the conjugate point. The line is rational, and is either on the cubic or cuts out a residual rational point.

## 3. Arithmetic application

Assume \(X(\mathbf Q)=\varnothing\). The cubic is nonconical. It is geometrically integral, since two distinct components meet in a singular locus too large for the hypothesis and a repeated component is also excluded. The general section in a vector five-space has a nonempty finite singular locus by Bertini and complementary dimension.

We recall why \(H\) may be chosen rational, in any prescribed nonempty open, with \(X_H\) everywhere locally soluble. This is the local slicing argument in higher-dimensional-slicing.md. At each stage the current cubic \(Z\subset\mathbf P^m\) has singular locus of dimension \(m-4\), with \(m\ge5\). A nonintegral geometric hyperplane section has singular locus of dimension at least \(m-3\). It therefore makes the hyperplane tangent along at least an \((m-3)\)-dimensional subset of the smooth locus of \(Z\). By the fibre dimension bound for the Gauss map, the closure of these exceptional hyperplanes has dimension at most two. A general rational pencil avoids it. The generic member is nonconical, since by Bertini any vertex of a general section lies in \(\operatorname{Sing}Z\), and the nonzero polar quadric of each such point has at most two hyperplane factors. The pencil may also be chosen so its generic member lies in any desired nonempty open.

All its geometric members remain integral modulo all sufficiently large primes. The condition of a zero form or a linear factor is closed on the base of the pencil, using the proper multiplication map for forms in local charts. Projecting that closed set to the prime spectrum gives a closed set missing the generic point. Then uniform Lang–Weil in fixed dimension and degree, removing the smaller singular locus, gives smooth finite-field points on every member for all sufficiently large primes. Hensel lifts them. At the remaining finitely many places, including infinity, a local point implies Zariski density of local points by [Kollár, Theorem 2](https://arxiv.org/pdf/math/0005146) applied to the nonconical integral cubic. Choose a smooth local point outside the axis where the pencil map is submersive. This gives an open set of locally soluble parameters at each place. Weak approximation supplies a rational simultaneous choice in the desired Zariski open. The dimension of the singular locus falls by one under general slicing. At each stage absence of rational points also excludes a cone, since its geometric vertex space is the kernel of a rational linear map. Iterating down to \(\mathbf P^4\) proves the assertion, since a prescribed dense open of final sections gives a dense open of admissible flags and each successive projection of the flag bundle is open.

Now take such an \(H\) meeting the geometric general-position conditions above. The everywhere locally soluble threefold \(X_H\) has no rational point. By [Browning, Lemma 4 and the paragraph following it](https://arxiv.org/pdf/0808.0125#page=8), the nonempty isolated singular locus has 3, 6 or 9 points, and the first two cases satisfy the Hasse principle. In the remaining case none of the nine singular points can be rational. Thus [Shepherd-Barron, Lemma 3.1 and Proposition 3.2](https://arxiv.org/pdf/1210.5178#page=4) apply over \(\mathbf Q\) to this section. Sections 1 and 2 give a rational point in either case, a contradiction.

This avoids inferring a Hasse principle from a Brauer–Manin criterion. It makes no claim about the unresolved smooth low-dimensional cubics.
