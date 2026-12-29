# The polar double cover and independent secants on a cubic surface

**Independent verification of §§3.1–3.5.** Section and equation numbers refer to the 29 December 2026 draft of *A candidate termination argument for rational points on smooth cubic surfaces*, SHA-256 `5672e13c59fd780bc06238e4318f7569722b5dd6b033812744301e53720dfa54`. The fibre estimates below also check the geometric input from §3 used in §5.1.

## 1. Findings and hypotheses

For a smooth cubic surface in characteristic zero the indicated lifted secant gives a geometrically integral generic fibre once both inputs dominate the torsor and their variables are independent. The extra quadratic field over the first torsor is necessary. Its smooth model uses a quartic surface, and the Chern classes defining the pulled-back torsor span a **primitive integral** lattice. Sections 5–7 below give the field and lattice calculations, including the checks at divisors outside the ordinary pair locus.

The following distinctions matter in applying the result.

* A frozen tangent formula can omit a divisor. The codimension-two extension for a varying start must be made before specialization.
* A product of generic fibre components of dimension $j$ can still have dimension $j$. One needs the variation of its cosets with the base points. The norm of the finite multisection in §4 below gives the required contradiction.
* Distinct branch divisors on an open in the pair model do not by themselves prove linear disjointness. One must control the generic point of the exceptional locus and exclude an unramified common extension on the smooth model.
* The final two independent secants serve different purposes. The last input already has small exceptional fibres, which controls collisions on the last secant. The same estimate is not available from dominance alone.

I find no unresolved geometric obstruction in §§3.1–3.5 under the hypotheses below. This conclusion is local to these sections. It presupposes a torsor of type the identity, the line-evaluation and label assertions (1) and (3) when using arithmetic lifts, and the freedom to take the labels in the indicated general open. It does not establish the subsequent boundary descent, arithmetic specialization or point theorem.

Let $X$ be a smooth cubic in $\mathbf P^3$, $H$ its hyperplane class and $\Lambda=\operatorname{Pic}(\bar X)$. Let $\mathcal T$ be the torsor under the torus $\mathbb T$ with character lattice $\Lambda$ and type the identity. The character $D$ returns the dual-frame torsor of a line bundle of class $D$. In particular the $H$-coordinate of an element is a nonzero vector of the affine cubic cone. Geometric calculations use an algebraically closed field of characteristic zero. Topological calculations can be made over $\mathbf C$. The cubic, the maps and any proposed finite cover or decomposition descend to a finitely generated characteristic-zero subfield. Embedding it in $\mathbf C$ and preserving geometric integrality after extension of algebraically closed fields suffices for these tests.

The background facts used include the six-point blowup description of a smooth cubic surface, the homotopy Lefschetz hyperplane theorem, Hurewicz, the classification of complex line bundles by their first Chern classes, comparison for finite coefficients, purity of the branch locus on a regular scheme, constructibility of geometric integrality for morphisms of finite presentation, and the uniform Lang–Weil estimate for bounded presentations. The applications are specified below. This is a mathematical check of the applications, separate from the bibliographic verification of general theorems.

## 2. Ordinary domains and divisor classes

Write $F=0$ for the cubic. Define an ordinary tangent operation at $P$ using
$$
 d=\ell_P(v)w-\ell_P(w)v,\qquad \ell_P=\nabla F(P),
$$
where $v,w$ are independent variable four-vectors. Require $d$ nonzero modulo $P$ and the resulting line not contained in $X$. For fixed $P$, simultaneous vanishing of the two evaluations of $\ell_P$ costs two conditions. Where the first is nonzero, varying $w$ surjects onto the two-dimensional space $\ker\ell_P/\langle P\rangle$. Interchanging $v,w$ covers the other case. Hence zero direction costs at least two conditions. A prescribed projective direction costs one. Containment additionally requires $P$ on one of the finitely many surface lines. Thus the complement in the **total** space $X\times\mathbf A^8$ has codimension at least two.

For a prescribed residual point $Q\ne P$, the possible starts satisfy $\nabla F(P)\cdot Q=0$, and the direction is then prescribed. This polar is a proper section on $X$. A nonzero quadric cannot contain $X$, and an identically zero directional derivative would make the cubic a cone in characteristic zero. Taking $P=Q$ already costs two conditions. Every fibre on the ordinary domain has dimension at most eight, and every nonempty component has dimension at least eight by the two local parameters on the target. In particular a further tangent indeterminacy still costs at least two conditions after pulling back by earlier operations. One can iterate the fibre-dimension bound with the new eight variables at each step.

No plane section contains a double line. Such a plane would be tangent along that line, whereas the Gauss map is finite since its pullback of the hyperplane class is ample. Thus the tangent plane section at a point off all lines is an integral singular cubic, at a point on exactly one line it has a smooth residual conic through the point, and at a point on precisely two lines it has a third line missing the point. In each case the tangent construction covers a dense open of the residual curve. After at most two steps the image contains a curve with general point off all lines or is dense. The integral tangent cubics through such moving points cannot all coincide, since each spans its plane and the Gauss map is finite. This proves dominance after three tangent operations for every non-Eckardt start.

The ordinary secant domain in $X^2$ omits the diagonal and the 27 products $L\times L$ of a surface line with itself. With two independent blocks dominant onto $X$ for a fixed start, each common-line condition costs at least one condition in each block. In the inverse diagonal, a component over a proper closed subset of $X$ likewise costs at least one in each. A component dominating the diagonal costs two by the generic dimensions of the fibres. Over a divisor of starting points the two blocks are still generically dominant, so the generic point of its full inverse image is ordinary. Higher-codimension starting strata cannot give a divisor. These arguments apply at each successive independent secant.

For the divisor calculation, the norm of a character line bundle along the degree-three incidence of a line with $X$ has Plücker degree $D\cdot H$. For an effective representative take the divisor of the norm section and test it on a general pencil of lines in a plane. Each intersection with the divisor contributes its multiplicity. Extend by differences of effective divisors. On the secant pair domain the Plücker degree in each point is one. On the tangent domain the Plücker vector $P\wedge d$ has degree three in $P$. Removing the two input sections or the doubled tangent section from the norm gives respectively
$$
 S(D)=(D\cdot H)H-D,\qquad J(D)=3(D\cdot H)H-2D .
$$
The multiplicity rule also holds at a repeated intersection by the filtration of the relative intersection by the indicated input and residual divisors. For the secant this gives the class $\operatorname{pr}_1^*S(D)+\operatorname{pr}_2^*S(D)$. All these line bundle identities extend in the geometric Picard group across the omitted sets by regularity and codimension two. Choosing the identities on a basis gives actual identifications on all characters. Any two choices on the ordinary pair space differ by a constant torus translation, since the geometric units there are constant.

Let $[S]$ be the torus map dual to $S$. With frames chosen, the torus part of the lifted secant is multiplication of the two inputs followed by $[S]$, up to translation. On the rational decomposition into $\mathbf Q H$ and its perpendicular space, $S$ acts by $2,-1$ and $J$ by $7,-2$. In particular $S(S-1)=2$, and $[S]$ is a separable isogeny of degree two.

## 3. Specialization of vector lifts

For a point lying on a single surface line, taking the tangent direction of that line gives a divisorial failure in the frozen vector variables. Thus an argument that compared arbitrary lifts by constant units on every frozen ordinary domain would have a genuine gap.

Instead extend the pulled-back torus torsor of the ordinary variable recipe across the codimension-two complement on $X\times\mathbf A^n$. After splitting the torus this uses extension of line bundles on a regular variety, with unique extension of the isomorphisms. Descent follows from this uniqueness. Restriction to the zero section gives a torus torsor $\mathcal P$ on $X$. The extension is isomorphic to the pullback of $\mathcal P$ by affine-space invariance of the Picard group after splitting. Normalize the isomorphism at zero. It is then unique since every unit on a polynomial extension of an integral ring comes from that ring, and therefore descends. The type, up to passing to dual frames throughout, is
$$
                         J^3(2S)^r
$$
for $r$ independent secant levels. Both inputs use the same starting point, which explains $2S$.

Choose local sections of all the starting frame torsors over a common open around a given geometric start. Comparing the lift of one stage with the lifted secant of its two preceding stages gives a torus-valued function on the total ordinary open. Its coordinates and their inverses extend by normality, and the polynomial unit calculation makes it a function of the starting point only. The identity of the lifts specializes on the ordinary domain at that start. In particular the dimension argument below applies at a general point of each starting divisor even if the frozen vector formula has factors there.

For a general label the frozen vector complement also has codimension at least two by the total dimension estimate. Projectivizing the homogeneous recipe preserves this property. The projective pullback has character lines that are powers of the hyperplane bundle with exponents defining a Galois-invariant cocharacter. After removing the corresponding frame torsor the remaining twist is constant by the constant-unit calculation. At a rational ordinary vector over the label field every successive output has trivial torsor evaluation by the line-section identity and the zero evaluation of the starting label. This trivializes the constant twist. Such vectors exist over the infinite label field by density. Equivalently the affine lift comes from a rational frame of the appropriate starting fibre. In the affine construction, comparison after scaling all vector variables gives a unit depending only on the scalar and multiplicative in it, hence the cocharacter in (6). These statements require no choice of a regular arithmetic frame on the whole of $X$.

## 4. Why dimension cannot stabilize prematurely

Suppose $Z\subset\mathcal T$ is the irreducible closure of one lifted image and dominates $X$. Write $j$ for its fibre dimension over the generic base point. Let $Z'$ be the closure of the lifted secant of two independent copies. Over a geometric generic pair $(y,z)$ with residual point $x$, the product of any two irreducible fibre components after $[S]$ has closure of dimension at least $j$ in the fibre over $x$. The components are equidimensional since the generic fibre is integral and the geometric components are conjugate. The map on the bases is dominant.

Assume equality of the old and new dimensions. In a split torus let $A,B$ be the closed irreducible images of two components after the isogeny. Every translate $bA$ for $b\in B$ equals the irreducible closure of $AB$ by equality of dimensions. Hence $B^{-1}B$ stabilizes that closure, and the stabilizer has dimension at least $j$. It has dimension at most $j$ by its orbits. Its identity component is a subtorus of dimension $j$, and the product closure is a coset. This includes dimension zero. In the geometric generic output fibre, conjugacy of its components forces this same subtorus for all of them. Indeed the torus is split and a subtorus is specified by an integral character sublattice. The coset just found is a whole component by dimension. One can extend to the geometric generic pair to make this calculation, since the geometric components remain integral over any further algebraically closed extension.

If $j<7$, take a nonzero $D$ killing this subtorus. In the punctured character line for $D$ the output gives a finite multisection over the generic base point. The inputs in character $S(D)$ do likewise, as is seen by holding the other entry fixed. Each distinct-value multisection is irreducible over its base function field, since it is the closure of an image of an integral variety.

Write $a$ for the number of distinct geometric input values and $b$ for the corresponding output count. The product multiset of $a^2$ elements maps into the $b$ output values under the fixed frame identity. The extension from the output base field to the pair base field is regular. On the open of transverse triples the pair is recovered from $(x,y)$ by the involution about $x$. Thus the finite output action stays transitive over the pair field. The product multiset is invariant there, so each output value has multiplicity $a^2/b$. The norm section given by the product of the $b$ values, raised to this positive multiplicity, pulls back to the product of the two input norm sections each raised to $a$, up to a constant. In particular its pullback divisor on the ordinary pair locus is supported on vertical and horizontal components.

This cannot happen. For any prime curve $C$ on $X$, choose $x$ general on $C$ and $y$ general on $X$. The line through them is transverse. For a fixed $x$ the tangency exceptions in $y$ lie in its tangent plane section and its proper polar, so this works also for a curve consisting of points on a surface line. The residual point $z$ varies dominantly as $y$ varies, by the third-point involution. The resulting pairs $(y,z)$ sweep a divisor over $C$ dominating both factors. On the transverse open the change from $(x,y)$ to $(y,z)$ is invertible, so this divisor detects the coefficient of $C$ without cancellation by another curve. The output norm section has zero divisor, which would trivialize a positive multiple of $D$. The geometric Picard group is free. This contradiction proves strict growth until $j=7$. Seven independent levels therefore suffice.

## 5. The quadratic field of an output fibre

Fix a geometric generic output $\widehat x$ in $\mathcal T$ and denote its base point by $x$. Work over an algebraic closure of its field. Over a general first input $\widehat y$ the second base point is forced. The remaining equation is an isogeny equation of degree two. The character $H$ detects its kernel since $S^{-1}H=H/2$ is nonintegral, as follows by pairing with a surface line.

Use $x,y$ also for the nonzero cone vectors supplied by the two $H$-frames, and put
$$
   F(sx+ty)=st(As+Bt),\qquad
   A=\nabla F(x)\cdot y,\qquad B=\nabla F(y)\cdot x.
$$
The third vector in this convention is $Bx-Ay$. It has bidegree $(2,2)$ and gives the lifted $H$-coordinate up to a constant by the pair identity in §2 of this audit. If $z=\alpha(Bx-Ay)$, direct substitution gives
$$
 F(uy+vz)=\alpha B^2uv(u-\alpha Av),\qquad
 (-\alpha^2 AB^2)y-(\alpha B^2)z=-\alpha^2B^3x .
$$
Consequently the two possible frames are distinguished by a square root of $B$. The scalar and sign do not affect its square class over the geometric output field. Rescaling the representative of $y$ changes $B$ by a square.

Here is a direct verification of the smooth model and its branch. Place $x$ at $[1:0:0:0]$ and write
$$
 F(z_0,u)=z_0^2L(u)+z_0Q(u)+C(u),\qquad
 B=2z_0L+Q,\qquad B^2=Q^2-4LC=:G_4
$$
on $X$. The three forms $L,Q,C$ have no common projective zero because $x$ is on no surface line. In the blowup $X_x$ the residual quadratic along a line of direction $u$ has coefficients $L,Q,C$. In a neighborhood of any direction choose a point of the line outside its degree-two divisor as the point at infinity. The equation is then a monic separable-generic quadratic and completion of the square identifies the local cover of the plane with the discriminant double cover. Its discriminant changes by a unit square under the coordinate choices. This proves finiteness and flatness, and smoothness of $X_x$ implies that the quartic discriminant has no singular point. The plane quartic is connected and irreducible, since intersecting distinct components would give singularities.

The section $B$ vanishes to order exactly two at $x$. In the chart $z_0=1$ its restriction is $-Q-2C$ on $X$. Vanishing of the quadratic part on the tangent plane would give a plane section consisting of lines through $x$. Thus, on the blowup, removing the exceptional square gives the simple ramification divisor of the plane projection. The surface
$$
                  S_x^{(4)}=\{w^4=G_4(u)\}\subset\mathbf P^3
$$
is smooth. Its quotient by $\iota:w\mapsto-w$ is $X_x$, by the common discriminant field and normality of both finite models over the plane. The fixed locus is exactly the connected plane quartic $w=0$. The extension by $\sqrt B$ ramifies at the generic point of the strict polar. Pullback by the torsor preserves this simple zero. This proves that the quadratic equation has a field of solutions of degree two and that the pair field has smooth model
$$
                      R_x=S_x^{(4)}\times_X\mathcal T .
$$
Here the torsor coordinate of $R_x$ is the first input. A change of cone trivialization in the displayed quartic only changes the field generator by a nonzero factor.

## 6. Primitivity and simple connectedness

A rational transfer argument alone would leave open a finite index in the invariant lattice. Such an index could leave finite étale covers of the torus bundle. The following integral argument works with topological line bundles and avoids any need to know the Picard number of this special quartic.

Write $S=S_x^{(4)}$ and $p:S\to X_x$ for the quotient. The homotopy Lefschetz hyperplane theorem applied via the fourth Veronese embedding gives $\pi_1(S)=0$. Every class of $H^2(S,\mathbf Z)$ is the Chern class of a unique isomorphism class of topological complex line bundles. This classification also follows from the exponential sequence of continuous functions by partitions of unity. For an invariant class choose an isomorphism $\iota^*L\to L$. Its composite with its transform is an invariant function $f:S\to\mathbf C^\times$. It has a continuous logarithm by simple connectedness. The logarithm is invariant because the difference of its two transforms is constant in $2\pi i\mathbf Z$ and applying the involution twice gives twice that difference zero. Rescaling the chosen isomorphism by $\exp(-\log(f)/2)$ gives an involution on $L$.

The fibre sign on the fixed locus is constant by connectedness. Choose the overall sign to make it positive. The equivariant line descends to the quotient. At a branch point average a local frame with its transform and shrink to an invariant neighborhood on which the average is nonzero. Its invariant transition functions descend. On a free orbit one chooses a frame on one sheet and transports it to the other. This proves
$$
                H^2(S,\mathbf Z)^\iota=p^*H^2(X_x,\mathbf Z).
$$
The pullback is injective by degree two, the intersection pairing and torsion-freeness downstairs. The invariant lattice is primitive as the kernel of $1-\iota^*$ on a free abelian group. Freeness here follows from simple connectedness and the universal coefficient theorem. The blowup description gives $H^2(X_x,\mathbf Z)=\Lambda\oplus\mathbf ZE$ with $E$ the exceptional class. Therefore the old $\Lambda$ is primitive in $H^2(S,\mathbf Z)$.

The Hurewicz map $\pi_2(S)\to H_2(S,\mathbf Z)$ is an isomorphism. In the homotopy sequence for $R_x$ the map from $\pi_2(S)$ to $\pi_1(\mathbb T)=\operatorname{Hom}(\Lambda,\mathbf Z)$ pairs a sphere with the pulled-back character classes, up to the common dual-frame sign. This can be computed by trivializing each character bundle on the two hemispheres and taking the winding number of its transition function. Primitivity gives surjectivity by integral duality. It follows that $\pi_1(R_x)=0$. In particular a connected finite étale cover of this smooth model has degree one.

## 7. Removing the finite parts of the two input fields

Let $K_i$ be the function fields of two independent geometrically integral parameter spaces dominant over $\mathcal T$. In the application these are ordinary vector blocks with a fixed starting lift. For each $i$ take the Galois closure $E_i$ of the relative algebraic closure of the corresponding torsor field in $K_i$. These are finite extensions fixed **before choosing the generic output**. Denote their branch divisors on the two copies of $\mathcal T$ by $D_i$, interpreted as reduced unions. We may use finite normalizations since the varieties have finite type over a field.

First, both $E_i$ stay fields over the pair field. In the first projection the quadratic extension just computed ramifies over the polar of the varying $x$. This cannot be a fixed component of $D_1$. For the general point of any fixed divisor, its base point $y$ is fixed before taking the independent $x$, and $x\in T_yX$ is a proper condition. Conversely a prime divisor contained in the fixed union would be a component of that union. Thus the quadratic extension is not contained in $E_1$ and their intersection is trivial. Use the symmetry of the secant relation for $E_2$. Extension to the algebraically closed output constants preserves the fixed geometric fields and their Galois degrees.

Next, consider a prime divisor on $R_x$ where the first pulled-back extension ramifies. It must lie over $D_1$ since pulling back an étale map preserves étaleness. This statement uses purity on the smooth first torsor, or one can take the full closed non-étale locus of the normalization. The projection is finite away from the preimage of $x$. Every component over the exceptional curve at $x$ maps onto the entire torus fibre there, because it is the product of a curve over $x$ with that torus fibre. A fixed proper branch locus cannot contain the entire fibre over the generic $x$. Thus the exceptional locus contributes no such divisor. Off it, the divisor in question must dominate a component of $D_1$ by finiteness and dimension.

At the general point of this component the line through $x,y$ is transverse with distinct intersection points. This follows from the two proper polar exclusions for the independent $x$ even when $y$ is confined to a surface line. Over this open the second projection is regular on the model. Indeed the base $z$ is a regular residual point, and solving for its frame is a finite étale isogeny equation. This equation and the restriction of $R_x$ give the same normalization of the first open by the field calculation. There is no additional divisorial pole of a second torus coordinate on this open.

In the total family of ordinary pairs the locus with both inputs in $D_1,D_2$ has dimension at most $8+8=16$. Its image in the space of the output and the first branch component cannot contain a generic pair there, since the latter space has dimension $9+8=17$. This counts the output before fixing it. It applies to every component of $D_1$, and to finite choices of frames. It excludes a common ramification divisor on $R_x$.

Any common subextension of the two resulting Galois fields is therefore unramified at the generic points of all divisors of the smooth $R_x$. Purity makes its normalization étale. Section 6 excludes any nontrivial such field. The two extensions are thus linearly disjoint. In particular the two finite parts themselves have tensor product a field over the pair field. The remaining extensions in $K_i$ are regular in characteristic zero, so the product of their generic fibres over that composite field is integral, by geometric integrality and base change.

For clarity, the use of function fields has not discarded components at special pairs of inputs. Before extension to algebraically closed output constants the generic fibre of the composite is integral, since its source is integral and it dominates the output. Under a field extension every generic point of the new fibre lies above the generic point of that integral fibre, by flatness and going down. Thus every component is tested by the generic pair computation. The generic fibre is geometrically reduced in characteristic zero. This proves geometric integrality as claimed.

## 8. Smooth evaluation and small exceptional fibres

A secant with one fixed centre $y$ has a regular inverse in the other variable on the ordinary open where the line is not tangent at $y$. Indeed the residual point differs from $y$, so the same third-point construction with centre $y$ recovers the other entry. At two distinct inputs of a proper line the line cannot be tangent at both, by degree three. Thus the lifted secant is submersive when both input maps are submersive. Its derivative in the remaining torus direction is invertible because $[S]$ is a separable isogeny.

For a fixed admissible start, let the final inputs be independent blocks already dominant over $\mathcal T$. Each has a dense smooth evaluation open. A differential failure of both costs at least two conditions, one in each block. With the first input in its failure set and the other general, the latter still has full differential and the line is not tangent at the first centre. Indeed for every fixed first centre the tangent plane section is proper. Consequently on the ordinary domain the differential failure of the composite has codimension at least two. This remains true on the total vector space over varying lifts. Over a starting divisor the specialized inputs are still dominant by §§2–4 of this audit, so the composite is generically submersive there. The total omitted nonordinary set already has codimension at least two.

The smooth vector image for such a fixed start contains **every** geometric torsor point. Fix any desired $\widehat x$, without the generality required to use the quartic model. Choose $y$ in the open of transverse pairs with $x$ and set $z=s(x,y)$. On this open the involution interchanges $y,z$. The incidence of lifted pairs giving $\widehat x$ projects finite étale of degree two onto each of the two torsor opens. This follows from the same isogeny equation with $x$ fixed. Each nonempty connected component maps onto both opens, since a finite étale map is open and closed and those targets are integral. Hence the two preceding smooth image opens can be met simultaneously. This proof works even if that incidence happens to split for the chosen output.

Here are the dimension estimates used later at the last collision. Take as the preceding block itself one secant of dominant blocks and write $d$ for its source dimension at a general fixed start. On its ordinary source let $b$ be the output projected to $X$. At every point where the block is submersive to $\mathcal T$, the base map $b$ is smooth of relative dimension $d-2$. Its exceptional differential locus has dimension at most $d-2$ by the argument just given. Thus
$$
       \dim b^{-1}(x)\le d-2\quad\text{for every geometric }x\in X.
$$
This controls large special fibres without requiring smoothness above a specified point. For independent such blocks of dimensions $d_1,d_2$, with $d_*=d_1+d_2$, it gives the following upper bounds on the ordinary product.

| Condition on the two base outputs | Upper bound on dimension |
| --- | ---: |
| Equal, anywhere in $X$ | $d_*-2$ |
| Equal, in a prescribed curve | $d_*-3$ |
| Equal to one prescribed point | $d_*-4$ |
| Both on one specified surface line | $d_*-2$ |
| Both on that line with one block critical | $d_*-3$ |

For the equality rows add the dimension of the allowed common image to the two fibre bounds. In the last row the critical block costs at least two conditions and the independent line constraint on the other costs one. For unrestricted equality a critical first block also costs at least two conditions, and the second must then lie over its prescribed value, costing two more. In the common-line case a proper closed restriction on the pair of values inside the product of the two lines costs at least one more condition by the fibre bound. Consequently the codimension-two diagonal has a general common value in $X$, and at a codimension-two common-line component the points are general distinct points of the line. The two input differentials have full rank generically in both cases. This explains the extra independent level before the last secant. A merely dominant map can contract a divisor to a point, as happens for a blowup, and would not justify the table.

## 9. Joint targets and first cohomology

For $j$ independent blocks with one shared starting lift the map to $\mathcal P\times\mathcal T^j$ recording the lift and all targets is smooth on the indicated vector open by the separate differentials. Its geometric generic fibre is integral by the product of the calculations in §7 over the generic starting lift. Projection to $\mathcal T^j$ is smooth, has geometrically integral generic fibre, and is surjective by §8. The resulting extension of function fields is regular by transitivity. This proves the geometric generic fibre claim in (8) without requiring all its special fibres to be connected.

The geometric surface $X$ is simply connected, and $\pi_2(X)$ is its integral second homology with unimodular pairing. For $\mathcal T$ the boundary map to the torus lattice is an isomorphism by the type, as in §6. The torus has zero second homotopy. Hence $\pi_1(\mathcal T)=\pi_2(\mathcal T)=0$, also for finite products. Hurewicz, universal coefficients and comparison give $H^1(\mathcal T^j,M)=H^2(\mathcal T^j,M)=0$ for each constant finite abelian 3-group $M$. For $\mathcal P$ the boundary has determinant prime to three by the eigenvalues in §2, so its cokernel has order prime to three and $H^1(\mathcal P,M)=0$. Removing finitely many starting fibres, or the ordinary and differential failure loci from the vector bundle, preserves $H^1$ by purity in codimension at least two. The vector bundle itself preserves $H^1$. This proves the vanishing for $V_j$ prior to the deletion of any further polynomial base-point divisors.

## 10. The uniform local assertion and the arithmetic translation

Use a finite presentation of the ordinary vector construction, the torsor frames and the open rank-nine differential condition, spread over a localization of the integers. Take the starting space of §3 of this audit with the inadmissible finite set removed. There are two distinct quantifiers in the reduction argument. All admissible geometric starts must work, and for each start it is enough to have a dense open of good targets.

For the map recording start and target let $D$ be the locus of empty or geometrically nonintegral fibres of the smooth open. It is constructible by constructibility of the image and of geometric integrality for finite presentation. In the starting space the locus where $D$ has target dimension at least nine is constructible, by stratifying $D$ into locally closed sets and applying the fibre-dimension theorem. The target torsor is geometrically integral of dimension nine. Sections 3–8 exclude that locus on every admissible characteristic-zero start. Its image on the localized integer base is constructible and misses the generic point, hence consists of finitely many primes. The argument would fail with only a theorem at one generic starting point.

Outside these primes the exceptional target sets for each start have dimension at most eight. On a fixed finite system of affine charts their closures have uniformly bounded degrees. Indeed each stratum has a bounded equality and inequality presentation, and closure of a locally closed fibre takes a union of components of its equality locus that meet its open conditions. Successive hypersurface intersection bounds the sum of their degrees. The estimate $O(q^8)$ for the rational grid holds also when that locus is defined over a residue extension. For an irreducible affine variety of positive dimension over the algebraic closure take a nonconstant coordinate. Intersect with each of its $q$ possible rational values. Every section has smaller dimension and total degree at most the original degree. Induction, starting with the degree bound on points, gives the estimate, then one sums over components.

The torsor itself has $q^9+O(q^{17/2})$ points by uniform Lang–Weil on a dense affine chart and the smaller boundary estimate. At most three exceptional sets are used. The resulting common target has a nonempty smooth geometrically integral vector fibre over each indicated residue field. The same bounded-presentation estimate on a nonempty affine chart gives a residue point for large $q$, also in the case of a zero-dimensional integral smooth fibre, which is a single rational point if geometrically integral. The dimensions and presentations here depend only on the fixed recipe. One lifts the common target first, then the vectors by smoothness over the respective local fields. This requires integral local recipes and works after arbitrary unit translations.

Finally, unit translations cannot be substituted for unrestricted local translations without a global argument. Let $L/K$ be the cubic label field and use a Galois splitting field of the torus over $L$. At a good place $w$ a starting lift exists in the integral model by Lang's theorem and smooth lifting. Comparing with the chosen arithmetic lift gives a correction cocharacter $n_w$ by valuation in an unramified splitting. A different integral frame changes the ratio by a unit. Only finitely many $n_w$ are nonzero by spreading the specified lift. It suffices to correct those above places of $K$ with no label of local degree one.

Fix a prime $W$ above $w$ in the splitting field. The decomposition group fixes $n_w$, so $n_w$ is defined over its fixed field $E$. The prime $\mathfrak q$ of $E$ below $W$ has local degree one over $w$. Choose a prime $\mathfrak q'$ in the same ideal class, unramified of relative degree one over $K$ and away from all specified primes. Such primes exist by the ideal-class prime theorem, since primes of relative degree greater than one have density zero by the norm bound. For a generator $u$ of $\mathfrak q/\mathfrak q'$ the torus point
$$
                           N_{E/L}\big(n_w(u)\big)
$$
has the desired valuation at $w$. In the local norm product the one contributing place there has local degree one and the other factors are units. The only introduced valuation lies over a place with a degree-one label, by the tower of local fields. Taking the finite product makes the actual recipes integral up to units simultaneously at all possible failures. A compensating place has the label point at infinity for the monic cover of degree divisible by three. Local degree-one factors and integral comparisons persist upon further field extension.

This last calculation checks the use of the prescribed arithmetic lifts in §3.5. Neither the residue argument nor the topological argument constructs the arithmetic label lift assumed in §2 of the manuscript.
