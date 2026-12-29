# Source applications

[Claim register](CLAIMS.md) · [Findings](FINDINGS.md) · [Paper](../manuscript/cubic-surfaces.pdf) · [Research guide](../RESEARCH.md)

The 19 records below contain 228 numbered entries. Each record groups repeated uses, gives its own source locators, and includes the comparison or a proof. Several entries document alternatives, rejected citations and corrections. A record referring to a section of a draft is preserved at its original digest. The middle column below locates the argument in the assembled paper. Use [the provenance table](../research/ORIGINS.tsv) to recover the version a check concerns. The disposition in the last column controls which parts the paper uses.

## Application map

| Record | Uses | What supplies the step |
|---|---|---|
| [TO-01–13](sources/tori.md) | §1, Appendices A and B | Type, duality for tori, line norm and Brauer–Manin descent. Use Colliot-Thélène and Sansuc's journal theorem with the geometric Picard lattice and the torus dual to that lattice. The generic retraction and the factor of two require the argument in Appendix A. |
| [EF-01–15](sources/effective.md) | §§1–2, Appendix D | Compute the line data and the exceptional local tests. The arithmetic of units is in a finite splitting field with all stabilizer fields included. Real and local field decision procedures apply to finite charts. |
| [SE-01–13](sources/secants.md) | §§2–3, 7 | Secant geometry, integral frames, dominance and geometric integrality, polar double cover, finite-field estimates. The open conditions use a fixed number of constructions of bounded degrees. The estimate in SE-12 is needed uniformly in the reductions. |
| [MP-01–12a](sources/matching.md) | §§4–6 | Matching classes, degrees and the vector family. MP-07 supplies separate interpolation inequalities. MP-12a and DF-14–15 distinguish the simultaneous degree-one component from separate specializations. |
| [DF-01–20](sources/deformation.md) | §§5–6 | Exceptional divisors with multiplicities, relative deformation, purity, extension, specialization and descent. Use the algebraic comparison in DF-13 and the two separate discrete valuation arguments. The warning at DF-20 matters even for a normal base. |
| [SP-01–15](sources/specialization.md) | §§6–7, 9 | Local neighborhoods, finite-field uniformity, weak approximation, Hilbert specialization and auxiliary extensions. SP-13 treats all the root conditions in a single field. |
| [SY-01–17](sources/symmetric.md) | §8 | Albanese and symmetric powers, integral homology, the torsion cover and the marked surface. SY-07 and SY-09 give the arguments used in place of two longer citation routes. |
| [MN-01–16](sources/monodromy.md) | §§8–9 | Equivariant jets, the through-point linear system, irreducible incidence, permutation and division data, characters and the cycle calculation. Constants are algebraically closed for the geometric function-field computation. |
| [SL-01–14](sources/selmer.md) | §§9–11 | Signed isogeny conditions, Kummer classes, Poitou–Tate duality, intersections, characters, translations and ranks. Use the local comparison before imposing the two global signs. |
| [CU-01–09](sources/cusp.md) | §§7, 10–11 | Separating collision, the change of signed local condition at one completion and the initial local index. Good reduction is required of the Jacobian at the specified step. |
| [RY-01–08](sources/rays.md) | §§2, 7, 10–11 | Ray conditions, conjugacy, local cubes, independence and the common scalar. One choice has to work on the two covers together. |
| [CT-01–10](sources/pairing.md) | §§10–12 | Duality, principal polarization, the norm fibre, the final signs and passage to actual divisors. Apply the corrections recorded there. The final finite modules are treated individually. |
| [SHA-01–08](sources/sha.md) | §§11–12, Appendix D | Finiteness for the final abelian varieties and for a plane cubic's Jacobian. SHA-03 checks the local comparison. SHA-07 supplies an explicit finite Selmer procedure. |
| [CP-01–05](sources/closed-point.md) | §§9, 11–12 | Pass from one closed point of degree prime to three to a rational point on a cubic surface. The signed cycle yields such a support point. CP-05 is an alternative in characteristic zero. |
| [HS-01–12](sources/sections.md) | Appendices B–C | Hyperplane sections, vanishing cycles, integral reflection lattice, transitive marking cover and specialization with prescribed neighborhoods. |
| [AF-01–11](sources/affine.md) | Appendices D–E | Factorization, radicals, the omitted hyperplane, plane cubics and the distinction between affine and homogeneous solubility. Use SHA-06–07 for the finite descent. |
| [SN-01–08](sources/singular.md) | Appendix D | Density, singularity alternatives, small orbits and the conjugate-triple theorem. SN-02 supplies a direct argument. Check the six-point ordinarity calculation in the paper. |
| [NI-01–09](sources/nine.md) | Appendix D | Use the direct geometry and configuration arguments in NI-02 and NI-04. The arithmetic test is the [unit construction](../research/audits/nine-units.md), also checked in [the exceptional-cases report](../research/audits/exceptions.md). The alternative Brauer calculation does not enter the proof. |
| [HD-01–12](sources/slicing.md) | Appendix D | Bad hyperplanes, simultaneous geometric and arithmetic section conditions, the three orders of the plane lift, and recovery of the two vertex triples. |

## Exact formal inputs

This project admits a theorem with a checked Lean proof as a source of mathematical truth under the explicit project brief. The two formal imports are as follows.

1. **Finiteness.** [OpenAI, ShaAV solution, lines 106–117](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L106-L117), `SAV.AbVar.finite_tateShafarevich`. Compare the [target and its fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/ShaAV.lean#L36-L128) with [the verification evidence at MIT](https://math.mit.edu/~drew/openai-bsd/). The applications use only the three-primary part over each fixed number field. This covers Jacobians and the abelian subvariety in the norm argument. No uniform bound, analytic rank formula or decision oracle for points on a varying family is used.
2. **Cubic descent.** [Cassels–Swinnerton-Dyer formalization, solution](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/ComparatorChallenge/Solution.lean#L10-L18), `CasselsSwinnertonDyerChallenge.rational_point_descent`. Compare [the verification log](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/evidence/comparator-main-20261017.txt#L1-L14) and CP-03. The input is a homogeneous polynomial in four variables with a nonzero vector over a finite extension of degree prime to three. It does not say the cycle is effective. It does not require the extension to be Galois.

Both records distinguish the problem declarations from the solution files. The proofs of those external theorems are cited. No proof check of the new manuscript by a formal system is claimed.

## References in the article

The twenty-six bibliography entries in the paper identify the cited works. The application records also cover standard facts and auxiliary results used inside proofs. The comparisons in the introduction, including the statistical result of Browning and Zanoli, explain the context. They supply no implication used to prove the three theorems. Appendix F gives the comparison for the localization map in the first formal input. In §6.4, [Stacks, Lemma 59.90.2](https://stacks.math.columbia.edu/tag/0F0B) applies to the separated finite type chart over algebraically closed constants. It is quasi-compact and quasi-separated. The constant sheaf has order a power of three, invertible in characteristic zero. In degree one the isomorphism, followed by duality of finite abelian groups, identifies the two geometric quotients in (17). The [deformation record](sources/deformation.md) gives the source revision.

## Dispositions after assembly

* The use of the arithmetic descent theorem is the existence statement. Neither weak approximation nor the full conjecture for all geometrically rational surfaces is inferred.
* For the cubics with nine singularities, the access limitation at NI-01 remains a fact about the source search. Geometry is proved directly. In particular, the proof does not require that article's final text, the candidate preprint proof of a unit assertion, or descent of an unramified class to a singular model. The final test works with one common auxiliary cubic over all completions.
* In the smooth projective slicing step the incidence cover consists of compatible markings. In the singular slicing step use the simultaneous pencil and the formal lift. A separate density argument in Appendix D avoids relying on the scope of an inaccessible theorem about unirationality.
* The bibliography and the notebooks mention related work and historical routes. In particular the simultaneous twist argument is proved here. No assumption about the density of twists with a given rank or an unpublished announcement supplies it. The [findings register](FINDINGS.md) records the changes that affected dependencies.
