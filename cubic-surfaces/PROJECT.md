# Rational points on cubic surfaces and the decidability of cubic equations

[Manuscript](manuscript/cubic-surfaces.pdf) · [TeX](manuscript/cubic-surfaces.tex) · [Research handoff](RESEARCH.md) · [Verification inventory](verification/CLAIMS.md)

## Questions and scope

Work over the rational numbers. "Rational point" on a projective hypersurface always requires a nonzero coordinate vector. A surface is a smooth degree-three hypersurface in projective three-space unless explicitly qualified.

1. **CS.** For every such surface $X$, prove $X(\mathbf Q)\ne\varnothing$ if and only if $X(\mathbf A_\mathbf Q)^{\mathrm{Br} X}\ne\varnothing$. This is the existence part of the Colliot-Thélène–Sansuc conjecture for smooth cubic surfaces over $\mathbf Q$. It neither asserts density in the Brauer–Manin set nor treats all geometrically rational surfaces. Give an effective test, allowing a search for a witness on positive instances.
2. **HD.** Establish the Hasse principle on smooth projective cubic hypersurfaces of dimension at least three over $\mathbf Q$. The geometric section lemma is stated separately over number fields.
3. **DEC.** Decide existence of a rational zero of **one** polynomial of total degree at most three, with rational coefficients and any finite number of variables. Include reducible, singular and constant inputs and the possibility that a projective solution lies at infinity. A polynomial is a finite list of exponent vectors and signed numerator/positive denominator pairs, with a declared number of variables. Clear coefficients' denominators exactly. All decisions are classical and need only terminate.
4. **H.** Deduce a computable upper bound on the smallest rational witness for soluble inputs with fixed bounds on coefficient height and number of variables. Use maximum absolute primitive numerator or common denominator for point height, and the maximum of reduced coefficient numerators in absolute value and positive denominators for input height. No quantitative efficiency bound is asserted.
5. **Z.** Deduce a decision for a nonzero integral zero of a homogeneous cubic. The general inhomogeneous integer problem, systems of equations, and integral approximation are outside the claim.

The number fields in the construction of the two twists are auxiliary. Passage back to the original surface needs a zero-cycle of degree prime to three. The finite decision is over the original field. It does not use a uniform bound on a family of Tate–Shafarevich groups.

## Verification boundary

This is an AI-authored mathematical manuscript. Use [Protocol A, edition 2 with the research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). In addition to published mathematical results, this project accepts exact Lean-verified facts as external theorems. The two recent results used in this way are the finiteness of the Tate–Shafarevich group for abelian varieties over number fields and descent of cubic surface points along extensions of degree coprime to three. The [source inventory](verification/SOURCES.md) records the declarations, versions, public verification evidence and comparisons. The new argument is checked as written mathematics. There is no claim of a Lean formalization of this paper, human peer review, or independent reproduction of either external build.

The intended statements have no additional conjectural premise. Publication requires an unconditional argument. Any gap or outstanding verification of an essential input prevents release. A build, a computation on examples, or agreement between models cannot replace such a proof.

## Delivery

The project directory contains the complete TeX and PDF manuscript, linked inventories of claims, applications, findings and computations, and a cumulative research handoff with inspectable mathematical notes. The release destination is the public Astra 6.3 mathematics repository, directory `cubic-surfaces`, version 1.0.0. Only the project materials and the repository's corresponding index entries belong in this publication. Superseded research arguments are evidence of development. They are not additional hypotheses.
