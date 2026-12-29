> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Short solutions of the four Cartan cubics

Research note, 21 December 2026. This gives a one-way height inequality. The inverse inequality with the necessary strict gain is open.

## Result

Use the notation from [E6-index.md](E6-index.md). Suppose \(k\) is a number field and \(X\) a smooth cubic surface with \(\operatorname{Pic}(\bar X)^{G_k}\) of rank one. Write \(h\) for absolute logarithmic projective height, using the anticanonical embedding on \(X\). For every \(P\in X^\times(k)\), one of a finite list of four-cubic systems from that note contains a \(k\)-linear vector subspace \(W_P\) of dimension 12 with
\[
 h_{\rm Pl}(W_P)\ \leq\ 4h(P)+O_X(1).
\]
Consequently there is a nonzero solution \(w\in W_P(k)\) of
\[
 h(w)\ \leq\ \tfrac13 h(P)+O_X(1).
\]
The constants can depend on the field and all the fixed choices, including the starting universal torsor and bases. The rank-one condition on the invariant Picard lattice is needed only for the height estimate, not the 12-plane construction. We do not require the systems to be smooth.

## The plane from the second derivatives

Fix a universal torsor and translate it among finitely many constant twists so the fibre over \(P\) has an integral point \(u\) outside a fixed finite set of places. Indeed, use properness and the finite set of integral torsor classes as in [E6-index.md](E6-index.md), twisting by the inverse of the fibre class over the ring of integers with those places inverted. Work separately on each of the resulting finite list of torsors. Over a splitting field, take generators \(s_i\) of the 27 line sections, compatible with Galois in the sense of descent in the weight coordinates. These can be taken as the components of a single \(k\)-section with each component geometrically nonzero. Fix the origin of the diagonal torus to be a \(k\)-vector, as in the companion note. Thus its lifted section values transform by the Galois permutation of the weights.

Take the triple-product multiplier \(a\) for this choice of torsor and section. Fix a lift \(b=(b_i)\) to the diagonal torus over the splitting field, enlarging the field if necessary. In a local torus frame, the tuple
\[
 (b_i s_i(x)s_i(y)s_i(z))_i
\]
lies in the minuscule cone whenever \(x,y,z\) avoid the exceptional lines. The hypothesis is independent of the local frames. The four cubics on a tuple \(w\) say exactly that
\[
 N((w_i s_i(z))_i)=0 \quad\text{identically in }z.
\]
Here and below the target coefficient space is the constant twist given by the discrepancy of \(b\), as in the finite-twist argument of the companion note. In particular it has a fixed \(k\)-basis, independent of \(P\). Equivalently one may put \(w_i=b_i w_i'\), keep \(w_i'\) in the Galois permutation coordinates, and rescale the four cubic equations accordingly. The two descriptions have heights differing by \(O_X(1)\).

Choose étale parameters \(x_1,x_2\) at \(P\) and local torus frames inducing \(u\) at \(P\). Use the following \(27\)-by-\(12\) matrix, given here by its \(i\)-th row. The first seven columns are indexed by a basis of the Lie algebra of \(T\), paired with \(D_i\). The final three columns are indexed by \(1\leq j\leq l\leq2\).
\[
 b_i s_i(P)^2
 \left(D_i,\quad
   (\partial_j\log s_i(P))_{j=1,2},\quad
   (\partial_j\partial_l\log s_i(P))_{j\leq l}
 \right).
\]
Logarithmic derivatives are just rational expressions in derivatives. No logarithm is taken. A change of local frame fixing \(u\) adds combinations of the first seven columns to the others. A change of parameters acts by the Jacobian and its symmetric square on the last two blocks and adds first derivatives to second derivatives. Hence the column space is intrinsic given \(u,b\), and descends to \(k\) in the coefficient space just specified.

For fixed \(z\) away from the lines, multiply the rows by \(s_i(z)\). All columns then lie in the tangent space to the minuscule cone at \((b_i s_i(P)^2s_i(z))\). The first seven come from the torus action and the next two from varying \(x\) alone. For the last three, use the arcs with local parameters \(P+tA\) and \(P-tA\) for \(x,y\). Their product has zero linear term and coefficient of \(t^2\) given by the second logarithmic derivative in direction \(A\) times the original value. The first nonconstant coefficient of an arc belongs to the tangent space when all lower coefficients vanish. Polarization in \(A\) gives the three columns. This is valid algebraically in the completed local ring.

The full tangent space there is contained in \(N=0\). Indeed, for the symmetric trilinear polarization \(n\) of \(N\), tangent vectors \(v\) at a nonzero cone point \(p\) satisfy \(n(p,v,-)=0\), by differentiating the gradient equations. Taking the coefficient of \(t^2\) in the gradient equations along a smooth cone arc \(p+tv+t^2v_2+\cdots\) gives \(n(v,v,-)+2n(p,v_2,-)=0\). Evaluate this at \(v\). Such an arc exists since the cone is smooth away from the vertex. Thus \(N(v)=0\). Varying \(z\) proves the entire column space satisfies the four cubics.

## Independence of the columns

Suppose a linear relation has coefficients \(u_0,A,M\), with \(M\) a symmetric two-tensor, using symmetric coefficients in the contraction convention. Divide the \(i\)-th row by its nonzero scalar and sum over the three weights of a tritangent \(I\). Their sum is \(H\) and the product of their sections is the tritangent plane form \(Q_I\), up to constant and in the induced local \(H\)-frame. Write \(F\) for the local four-vector giving the projective embedding in that frame. After clearing the square of the denominator we obtain a quadratic polynomial in a variable linear form \(Q\), vanishing at all 45 tritangents:
\[
 \langle u_0,H\rangle Q(F)^2+
 Q(F)Q(dF(A))+
 \sum_{j,l} M_{jl}
 \big(Q(F)Q(\partial_{jl}F)-Q(\partial_jF)Q(\partial_lF)\big).
\]
There is no nonzero such quadric. Each of the 27 dual lines of planes through a line of \(X\) contains five of these forms. A quadric vanishing at those points contains all 27 lines. A smooth quadric contains at most two lines through any point, whereas three of our lines pass through every tritangent point. An irreducible singular quadric can have such concurrency only at its vertex. Finally a plane in the dual space can contain at most three of our lines, since the corresponding primal lines all pass through a single point and lie in the tangent plane there. This also excludes a reducible or doubled plane.

The vectors \(F,\partial_1F,\partial_2F\) at \(P\) are independent by immersion. Restricting the polynomial identity to \(Q(F)=0\) forces \(M=0\). The remaining identity forces \(A=0\) and \(\langle u_0,H\rangle=0\). Returning to the individual rows gives \(\langle u_0,D_i\rangle=0\) for every line, hence \(u_0=0\). This proves dimension 12.

## The determinant and the height

Over a splitting field \(L\), a 12-by-12 minor from a set \(I\) of rows is obtained, up to fixed constants, by evaluating at \(u\) a regular section of weight
\[
 A_I=2\sum_{i\in I} D_i-4H,\qquad H\cdot A_I=24-12=12.
\]
Indeed, allow the local frame value to vary. The factors \(s_i^2\) transform in weight \(2D_i\). Derivatives of the frame change only add earlier columns. The derivative blocks contribute the determinant of \(T_X\oplus\operatorname{Sym}^2T_X\), namely \((\det T_X)^4\), in the **source** of the determinant map. This gives the negative sign. Regularity across zeros of a section follows directly from
\[
 s_i^2\partial_{jl}\log s_i
  =s_i\partial_{jl}s_i-(\partial_js_i)(\partial_ls_i).
\]
A local frame of the torus gives compatible frames for every weight, including \(H\), and one fixes an identification of its \(H\)-bundle with \(\det T_X\). This describes the common nonzero scalar needed to identify the vector of minors computed in arbitrary parameters with the vector of evaluated weight sections. The common scalar has no effect on projective height.

Here is a balancing argument with explicit normalizations. Fix an enlarged finite Galois field \(L/k\) splitting the torus and all chosen components, with a finite Galois-stable set of places \(S\) over the places already inverted, including the archimedean places. Give each character line bundle adelic metrics, multiplicative in the characters and equivariant under \(\operatorname{Gal}(L/k)\). For example, start with model metrics outside \(S\), choose projective metrics on generators using differences of very ample bundles, extend multiplicatively, and average their logarithms over the finite group. At \(w\) write \(n_w=[L_w:\mathbb Q_{v(w)}]/[L:\mathbb Q]\) with the usual absolute value extending that of \(\mathbb Q_{v(w)}\).

Evaluation using \(u\) sends the fibre of a bundle of weight \(D\) to \(L\). Write \(\lambda_w(D)\) for the logarithm of the operator norm of that one-dimensional evaluation. It is additive in \(D\), equivariant, and zero outside \(S\) by integrality. The sum
\[
 \Lambda=\sum_{w\in S} n_w\lambda_w
\]
is an invariant linear functional, with \(\Lambda(H)=h(P)+O_X(1)\). For the latter equality evaluate four basepoint-free hyperplane sections and use their uniformly comparable maximum norm on the compact local spaces, with the good model equality outside \(S\). The invariant line is generated by intersection with \(H\), so
\[
 \Lambda(D)=\frac{H\cdot D}{3}\big(h(P)+O_X(1)\big).
\]

Multiplying \(u\) by an integral outside-\(S\) point of the torus permits us to arrange
\[
 \lambda_w = c_w\Lambda+O_X(1)\quad(w\in S),
 \qquad \sum_{w\in S}n_wc_w=1,
\]
with fixed nonnegative invariant \(c_w\), for instance constant on \(S\). To see this, tensor the logarithmic \(S\)-unit lattice over \(L\) with the cocharacter lattice. By Dirichlet's theorem this is a full lattice in the vector space of arrays of linear functionals with weighted sum zero. Its Galois-invariant part is a full lattice in the invariant real subspace, as follows by summing translates of lattice elements. These invariant logarithms are realized by \(k\)-rational torus points, at least after multiplying the lattice by the order of the finite group, by taking products of conjugates of the corresponding points. Apply bounded reduction modulo this lattice to \((\lambda_w-c_w\Lambda)_w\). The sign of the torus action is irrelevant to the lattice. This adjustment changes the chosen \(u\) and hence the plane. It preserves the equations and the field of definition.

All the determinant sections are fixed regular sections with uniformly bounded local norms, with bound one outside an enlarged \(S\). At \(w\) their logarithmic absolute values upon evaluation are at most \(4c_w h(P)+O_X(1)\) on \(S\), at most zero elsewhere. Their maximum gives the asserted Plücker height after summing. Fixed basis changes introduce only bounded height errors.

Finally take the saturated lattice \(W_P\cap\mathcal O_k^{27}\) in its archimedean real span. Its covolume is comparable, up to a constant depending on the field and dimensions, with \(\exp([k:\mathbb Q]h_{\rm Pl}(W_P))\). For a quick verification, use a \(k\)-basis with wedge \(p\). The lattice of integral combinations of this basis has covolume equal to the fixed covolume of \(\mathcal O_k^{12}\) times the product of the archimedean wedge norms with their local multiplicities. Passing to the saturated lattice multiplies this by the inverse norm of the fractional ideal generated by the coordinates of \(p\), by local Smith normal form. This gives precisely the finite-place factors. Minkowski's theorem in real dimension \(12[k:\mathbb Q]\) gives a nonzero integral vector of archimedean norm at most a constant times \(\exp(h_{\rm Pl}(W_P)/12)\), proving the height bound.

## What is missing

The degree argument of the companion note turns every nonzero solution back into index one. It supplies no favorable height control on a recovered rational point. For instance, an inverse estimate \(h(P')\le (3-\delta)h(w)+O_X(1)\) for some effective \(\delta>0\), with a suitable treatment of points on the 27 lines, would yield a descent. We have not proved such an estimate. Nor does the four-cubic construction imply a Hasse principle for these systems.
