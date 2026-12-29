> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Two-torsion monodromy of the eight-sheeted pencil

Root, working proof for audit, 28 December 2026. Geometric input for the auxiliary quadratic-extension argument in [opposite_selmer.md](opposite_selmer.md). This calculation neither makes the marked class genuine nor proves termination. See [e8-monodromy.md](e8-monodromy.md) for the separate three-adic calculation.

## Claim

For every smooth complex cubic surface the moving ordinary axes give the full geometric group
\[
                     {\rm U}_8(2)
\]
on the two-torsion of the associated Prym. Here this means the whole isometry group over the four-element field. A general one-dimensional pencil of axes (lines in a fixed plane through a fixed point) already suffices. For surfaces over number fields containing the cube roots of unity this gives the same group on specialization by Hilbert irreducibility with weak approximation on the rational parameter space. One may include other prescribed finite images in the same Hilbert test. This retains the actual joint image without any independence assertion.

Let the genus-one pencil have Jacobian E over the parameter line B. Its nonzero three-torsion cover D has involution negation and the quotient is denoted by D⁺. The cover D→D⁺ is étale of degree two. Over a nodal fibre the permutation of the eight labels has two fixed points and two 3-cycles, interchanged in pairs by negation. On odd label functions write U for the sum over the three partners with Weil pairing equal to a chosen primitive cube root. Then U²=−3, U is skew adjoint and h=(U−1)/2 has order three, by the identities on the label basis. 
The polarization of the Prym gives a symplectic form mod two and h acts as an isometry since its adjoint is its inverse (the Prym polarization is the restriction divided by two). Its integral action at two is seen below. The relation h²+h+1=0 gives the scalar field F₄, and trace duality gives a nondegenerate Hermitian form. For the alternating form b define H by Tr(aH(v,w))=b(v,aw) for every scalar a. Adjointness and alternation give Hermitian symmetry. Thus the group lies in U₈(2).

## 1. An integral description at two

Use cohomology over the complex numbers with 2-adic coefficients. Write j for the inclusion of the line punctured at the twelve ordinary bad values. First suppose the label monodromy is SL₂(F₃), as it is in the test family below. Let W be the rank-four lattice of odd functions on the labels. This is also the quotient of the full permutation lattice by even functions via subtraction of opposite entries. In coordinates choosing one label in each pair put
\[
              W' = W+\mathbf Z_2\cdot\big((1,1,1,1)/2\big).
\]
This lattice is independent of the chosen signs. The matrix of U has zero diagonal and off-diagonal entries ±1. Hence W'=W+hW, and the polynomial of h makes W' a free rank-two module over the unramified quadratic integer ring at two. The quotient W'/W is constant of order two. All coefficient sequences here stay exact under j_* because the local inertia groups have order three.

The permutation-lattice sequence identifies
\[
 H^1(B,j_*W)=H^1(D,\mathbf Z_2)/\pi^*H^1(D^+,\mathbf Z_2).
\]
Indeed finite pushforward has no higher sheaves and pullback on H² is multiplication by two. The torsion of this quotient has order two. On homology the image of pushforward for the connected double cover is the kernel of its nonzero character to Z/2 by abelianization of the fundamental group. Dualize to see the elementary divisors on H¹. The free quotient is the dual of the kernel on homology, which is the integral homology of the connected Prym by the description with complex tori. These identifications respect rational Hecke operators via restriction to the smooth part. Passing to the dual representation does not alter fullness of the isometry group.

There are no global W' invariants since the central involution acts by −1. From W'/W the connecting image is therefore exactly the above subgroup of order two and
\[
       H^1(B,j_*W')=H^1(B,j_*W)/{\rm torsion},
\]
as H¹ of the constant F₂ on the sphere vanishes. This proves integrality of h on the required lattice.

Let E₂=W'/2W'. It has a trivial one-dimensional F₄ quotient. Indeed the functional W'→W'/W and its translate by h are independent over F₂ (evaluate on W) and their span is h-stable. Its kernel on E₂ is a rank-one F₄ system Ψ. At each ordinary bad value the transvection has characteristic polynomial (x−1)²(x²+x+1) on W. Thus on Ψ it acts by a primitive scalar ω, the same at all twelve points since the transvections are conjugate with the same orientation. We get
\[
 A_2=H^1(B,j_*W')/2 \ \hookrightarrow\ H^1(B,j_*E_2)
         \ =\ H^1(B,j_*\Psi)/\langle\varphi\rangle ,
\]
where φ is the boundary of 1 in the quotient system. It is nonzero since H⁰ of E₂ vanishes by the preceding torsion-free calculation. The left side has dimension eight over F₄ by Riemann–Hurwitz (genera 17 and 9). The right side has dimension nine. The injection needs no assumption that H² of the enlarged lattice is torsion-free.

The construction is compatible with braid transport. At a collision of two equal transvections the other branch values can be kept fixed up to isotopy and a basepoint chosen off the collision disc. Transport of labels at this basepoint around a small meridian is trivial since its elliptic fibre stays smooth throughout. Thus the action on Ψ has no additional scalar. Conjugating the local path by a path to and from a fixed configuration preserves this assertion.

## 2. Eight explicit meridians

Use rational elliptic surfaces
\[
                  y^2=x^3-3x+2g(t)
\]
for monic sextics g with simple roots of g²−1. The coefficients are Weierstrass sections of O(4), O(6) on the line, and the leading coefficient gives good reduction at infinity. The twelve singular fibres are I₁. At g=t⁶ the twelve critical values for the elliptic pencil form the unit twelve-gon, alternating between g=1 and g=−1. The curve over the g-line has two vanishing cycles of intersection one. In the double cover of the x-line the three real roots at g=0 include the two adjacent pairs which meet at g=±1. Their lifted arcs meet transversely at the single common ramification point. Radial transport from t=0 therefore gives two generating transvections of SL₂(F₃).

For either sign move the six roots with that value of g radially towards 0 by changing the constant term of g. The other six move out. Once the small roots are in a disc separated from the others the coefficients let their unordered configuration vary freely there, keeping the other roots in disjoint small neighbourhoods. Take an adjacent half twist among the small roots and return. This is a meridian of an ordinary double-root event in coefficient space. At the initial configuration its arc is a chord joining vertices i and i+2 through the inside of the polygon. The interior avoids all vertices during the expansion back and the endpoints stay on their original rays. Both colours are available.

Write coordinates x_i for cocycle values on the twelve standard generators in cyclic order. The space H¹(B,j_*Ψ) is
\[
      \{x:\textstyle\sum_{i=1}^{12}\omega^{i-1}x_i=0\}/
                \langle(1,\ldots,1)\rangle .
\]
The equation is the product relation, constants are coboundaries, and each local parabolic test is empty because ω−1 is invertible. By the change of consecutive generators (a,b) to (aba⁻¹,a), an adjacent braid acts by
\[
                  T_i:(x_i,x_{i+1})\mapsto
                 (\omega^2 x_i+\omega x_{i+1},x_i).
\]
Either inverse gives the same generated cyclic group. The chords in the disc give
\(B_i=T_{i+1}^{\epsilon}T_iT_{i+1}^{-\epsilon}\),
with the same convention ε=1 or −1 throughout. In fact the map of the boundary arc from i to i+1 by one of the two signed half twists at i+1,i+2 passes the middle vertex on the inner side. A small collar with the complementary closing edge removed identifies all these choices.

Write \(B_i=1+v_i l_i\). In the three consecutive coordinates the possible column and linear functional are
\[
\begin{array}{c|cc}
 \epsilon& v_i^t&l_i\\\hline
 +1&(\omega,\omega^2,1)&(1,0,1)\\
 -1&(\omega,0,\omega^2)&(1,\omega^2,\omega).
\end{array}
\]
Both have \(l_i(v_i)=\omega^2\), so B_i has order three.

For i=1,…,8 the matrix \(G_{ij}=\omega l_i(v_j)\) is nonsingular Hermitian. In the first convention it has diagonal 1, first upper diagonal 1, second upper diagonal ω², and is zero at distance ≥3. In the other convention rescale consecutive vectors by successive powers of ω², and the matrix is its conjugate. See [u8_check.py](../historical-programs/u8_check.py.txt) for the multiplication, elimination and finite group checks.

Thus the space spanned by these eight directions is an invariant summand of dimension eight, with complementary joint kernel of the l_i of dimension two. Even after killing the invariant φ it remains such a summand, because φ lies in this kernel. The eight-space is irreducible under the B_i. Indeed a nonzero vector has nonzero pairing with some row, giving the corresponding direction by applying B_i−1, and neighbouring directions then follow since adjacent entries are nonzero. Its intersection with the invariant A₂ in the nine-space has dimension at least seven. Thus A₂ equals this summand.

For completeness the finite calculation forms the orbit of the first basis vector by adding \(\omega^2 (Gx)_i\) to coordinate i. The count is 32,640, and every vector has Hermitian norm one. This exhausts the norm-one vectors since in orthonormal coordinates they are the vectors of odd weight and their number is \((4^8-(-2)^8)/2\). Thus the group contains reflections in every unit vector, by conjugation. These generate the whole unitary group. On three orthonormal coordinates the three coordinate phases and the reflection in (1,1,1) generate 648 elements (verified in the script), the full order by successively choosing unit vectors, 36·6·3. 
In larger dimension successively reduce any unit vector to a coordinate vector by combining triples of nonzero entries, and finish in its stabilizer by induction down to three. This also proves the order is the full possible one for the original polarization, without a separate identification of the two forms.

## 3. From the elliptic family to the family of cubic surfaces

The ordinary elliptic surfaces just used are rational with section O. We recall the standard facts on rational elliptic surfaces in [Schütt–Shioda, §§8, 11](https://arxiv.org/pdf/0907.0298). Here the fundamental line bundle has degree one, K=−F for the fibre class F and the perpendicular to O,F in the Picard lattice is negative E₈. One can take three disjoint sections in every such surface. Choose two roots r,r' with r·r'=−1. Then O+F+r and O+F+r' square to −1, pair to zero and have intersection zero with O. Riemann–Roch gives effective representatives since the Serre duals have negative fibre degree. Each is a section plus fibres by irreducibility of all fibres. A section has square −1 by adjunction, so there are no extra fibres. The representatives are unique.

Contract the three disjoint sections. The pullback of the new anticanonical class is F plus the three sections. Its square is three and it has positive intersection with every other curve, including every fibre. Thus the resulting surface is a smooth cubic in the anticanonical embedding and the given fibration is its plane pencil based at three distinct points. The axis avoids all lines of the cubic since every member is irreducible. Its nonzero three-torsion cover is the one computed above.

Along the **square** of each of our meridians the three chosen sections return. Indeed at a simple collision the Weierstrass surface acquires one ordinary double point, as seen from the nonzero quadratic terms at the coalescing critical point and the square in y. The parameter smooths it transversally. Picard–Lefschetz on H² has order two. Sections in their classes are unique and continue locally by deformation of curves of normal bundle O(−1). Along this loop the cubic embeddings can be chosen continuously and closed up since the frame group is connected. Equivalently use the complete system F plus the three sections relatively. The identification of Jacobians is functorial. Thus the universal family of smooth cubics with an ordinary axis contains B_i² in its monodromy. These generate the same group as the B_i, avoiding a possible loss on marking the three sections.

## 4. Passing to each fixed cubic

Over the universal smooth cubic let U₀ be the open of axes meeting the surface transversely and disjoint from all its lines. The Prym local system at two on ordinary axes extends over U₀. The only other singular plane sections permitted are cuspidal irreducible cubics. The locus for one cusp comes from the irreducible incidence of a cuspidal plane cubic, a smooth surface restricting to it, and an axis in that plane. At its general point there is an ordinary A₂ degeneration, the other singular members ordinary.
Indeed for a fixed smooth surface the parabolic locus is proper by the finite Gauss map in characteristic zero. Two different cuspidal tangent planes prescribe their common axis. Thus two cusps cost at least two dimensions in the space of axes. At a single cusp the tangent-plane unfolding is versal (linear forms span 1,x in the deformation algebra of y²−x³), and the pencil moves the constant deformation since the axis misses the cusp.

A small disc about the cusp value contains two nodal values on a nearby ordinary pencil. Their vanishing cycles have intersection one by the degree-three local model for the cusp. Hence the eight-cover over the disc is connected, with Euler characteristic 8−4−4=0. It is an annulus. The boundary monodromy has cycles of lengths 2 and 6, each preserved by negation. Indeed the product of transvections has trace 1, with cube −1 and a negative eigenline over F₃. The exterior extends over the filling parameter disc with fixed boundary marking. A relative mapping class of the annulus is a power of a twist around its core. The core is invariant under negation because each boundary circle is preserved with orientation. Hence the twist is trivial on rational anti-homology and so also on the integral Prym lattice. This proves extension around the general cusp divisor. Loci of complex codimension at least two cause no further fundamental group obstruction by transversality.

Choose a plane Π meeting the cubic smoothly and meeting its 27 lines in distinct points, and z in Π off the curve. Require the pencil of axes through z in Π to have 27 distinct members through those points and six different simple tangents to the smooth cubic curve, with no coincidences between the lists. This is possible for **every** smooth cubic by general choice, using ordinary projection of a smooth plane cubic. These are exactly the excluded axes in this pencil for U₀. Let the flag and the smooth cubic vary over this connected open parameter space. Adding a remaining axis gives a topological fibration with fibre the projective line minus 33 points, by local continuous motion of the punctures.

The total fibration maps to U₀ surjectively on fundamental groups. Indeed it is an open in the bundle of flags containing the chosen axis, with fibre a product of two projective lines. The bundle has connected fibre and removing a proper algebraic complement surjects on fundamental groups. Hence each punctured-line image is normal in U₈(2), and all these images are conjugate.

For one general flag a meridian of an axis meeting a surface line is an order-three reflection on A₂. As in [e8-monodromy.md](e8-monodromy.md) the two colliding branch values have equal transvections. The two exchanged three-sheeted components cap to elliptic curves with model w³=x²−s² and separating boundary. Their anti-diagonal is an integral direct summand of the kernel of pushforward on homology, also at two. The meridian acts there by a primitive cube root, trivially on the complement. Thus it has rank-one difference from the identity over F₄ since the two-dimensional F₂ action has polynomial x²+x+1. Its moving line is nonisotropic by invariance and semisimplicity.

The conjugates of this reflection generate U₈(2) by §2 and transitivity. This proves the claim for every good flag. Restricting further to ordinary axes does not shrink the image when this open is nonempty. General flags have that property for each fixed X by ordinary Lefschetz pencils. Comparison and the finite-cover interpretation give the geometric statement over algebraic closures in characteristic zero.

## 5. The dyadic parity switch

This section supplies the extra odd local condition in [e8-affine §§33–34](e8-affine.md). Use a dyadic completion F of odd residue degree, so F(ζ₃)/F is unramified quadratic with character χ. Use the local integer
\[
                 d_F(B)=v_3\#B^\chi(F)[3^\infty]
                                  -v_3\#B(F)[3^\infty] .
\]
It agrees with the signed U-isogeny defect by [e8-parity §3](e8-parity.md). Allow a finite enlargement with residue degree still odd. For every X there are open sets of axes giving either parity of this integer while keeping a local marked base point as in [e8-initial §17.1](e8-initial.md).

Obtain a line ℓ after an odd-degree extension by the odd number 27. Choose a general axis meeting ℓ transversely as in the first degeneration of e8-monodromy.md. This can be done through a general specified point P of X off the lines. Indeed the incidence parametrizing such axes with their point on ℓ and one of the two other surface points is dominated by X×ℓ via the join. Thus one can keep P in a prescribed nonempty local open. Vary the collision parameter s transversally among axes through P since meeting ℓ is a line condition in the plane of directions.

After s=r³ the abelian family has good reduction at r=0 (this valuation is geometric, of residue characteristic zero). Indeed inertia on the 3-adic Tate module has order three by the two separating elliptic tails. Apply Néron–Ogg–Shafarevich on the local curve. Descent by r↦ζ₃r extends by uniqueness, giving an order-three automorphism ρ on the central fibre over F(ζ₃), inverted by the other sign. The central Tate module is an **integral** direct sum of a rank-two moving piece and a fixed complement. This follows from the integral separating-tail splitting at three in e8-monodromy.md by smooth base change, since passage to the anti-part only divides by two. Thus the rational projectors of ρ preserve the full lattice. They commute with Galois and h. Their rational summands are Tate spaces of abelian subvarieties over F by the images of 1+ρ+ρ² and 2−ρ−ρ². The moving one is an elliptic curve with an automorphism of order three, hence of potentially good reduction.

Enlarge F totally ramified to make this elliptic curve good. Indeed quotient the local Galois group by the kernel of inertia on the elliptic Tate module. Remaining inertia is finite. The closed procyclic subgroup generated by a lift of Frobenius maps isomorphically to the residue Galois group, via the section from the free procyclic group. Its preimage gives the required finite totally ramified extension.

Choose a uniformizer ϖ and compare s=ϖ^{3m} with s=ϖ^{3m+1} for m large. The central models for the comparison are the central fibre and its twist by the descent action ρ evaluated on the cubic Kummer cocycle of ϖ (inverting ρ has the same consequence). At any prescribed finite precision 3^n these central models give the actual local torsion representations for all sufficiently large m. Indeed the finite étale 3^n-torsion over the r-disc trivializes near zero after splitting the central fibre torsion and adjoining ζ₃ and the cube root of ϖ. Unique continuous lifts of the finite set of points, by Hensel's lemma, transport both Galois and the finite descent maps. Evaluating r=ϖ^m or ϖ^m times that cube root gives the stated comparison. Take n large enough that the four central rational torsion groups (also taking the two χ-twists) have exponent strictly below 3^n. No element of order 3^n can then appear in the four nearby fibres, so the finite comparison gives equality of the actual lengths.

The fixed pieces make identical contributions. For the good moving piece the signed difference is zero since Frobenius Φ anticommutes with the invertible rational operator ρ−ρ². Thus det(1−Φ)=det(1+Φ), and the valuations give the two lengths. For its cubic twist the inertia-invariant part of the primary torsion has order three since the eigenvalues are the two primitive cube roots. Frobenius acts by one of the two signs, so the difference is odd. This gives the two parities. Each persists on a local open by the same finite torsion comparison.

For the global use starting over the rationals one dyadic completion of degree e is compatible with an overall extension of degree prime to three. Choose n≡1 mod 6, n>e, prescribe that field and n−e rational linear factors locally, and impose irreducibility elsewhere. This is an initial choice, not a claim over a field all of whose dyadic completions contain μ₃. A Brauer–Manin point may first be extended to all completions and perturbed within opens of constant evaluation. At the selected place choose P in this open, the axis of desired parity through P, then the centre sufficiently close to P along this axis as in e8-initial §17.1. P is simple on the nearby axis, so the Taylor argument there applies. In further field changes split this place to retain the condition or verify its survival separately. These local assertions do not themselves prove the simultaneous lifting theorem.
