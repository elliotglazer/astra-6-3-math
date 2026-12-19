# Findings and revisions

All dispositions below are author resolutions. No outside review was supplied. The [handoff](../RESEARCH.md) preserves earlier arguments in their original form. Hashes are SHA-256.

| ID | Version examined | TeX |
| --- | --- | --- |
| D1 | [First note](../research/Laver_witnesses1.tex) | `d7b7be4a52abc7c31fbd83eb2f9ffc630442181525d91a8ad3d953d69b6c0bc9` |
| D2 | [Expanded note](../research/Laver_witnesses2.tex) | `c4ad4f3ac0aa075ea9509515a7adf985dd2671352ac3ce0a830ef76fd4452409` |
| D3 | [0.1.0 manuscript retained in 0.2.0](https://github.com/cameronfreer/astra-6-3-math/blob/ddfa660924db69f23965056f19d15d39ef0b346b/laver-consequences/manuscript/laver-consequences.tex) | `4e17da2e9c7284617fce51e8f820b864642b200a9174619549961ae8300ad8e3` |
| D4 | [0.3.0 manuscript](https://github.com/cameronfreer/astra-6-3-math/blob/25e2e6e2b4fc84bd415e4765234987d9584906cb/laver-consequences/manuscript/laver-consequences.tex) | `d7688839c9e79647698e44175c72c47f1e72814c50eb681212c86162950a4a96` |
| D5 | [0.4.0 manuscript](https://github.com/cameronfreer/astra-6-3-math/blob/b7e839ba3b9e25ad51129c23d2314c450d8226f0/laver-consequences/manuscript/laver-consequences.tex) | `79d2590de02eea9cc17ea384ec7d8f124e1b4fdb5256bdfed1b077d990ca13c7` |
| D6 | [0.5.0 manuscript](https://github.com/cameronfreer/astra-6-3-math/blob/a840240f3b143d01f64b25fac6b61021def623b8/laver-consequences/manuscript/laver-consequences.tex) | `98665f701e04ad4047f6df107cddaeeccd7cf9f6fdf3f3404c35ba441f5433e7` |
| D7 | [0.6.0 manuscript](https://github.com/cameronfreer/astra-6-3-math/blob/49b50b88810db47fe838441089f3d246a7866e75/laver-consequences/manuscript/laver-consequences.tex) | `aaa8c422045f303f2d5b80615c643a63a4b93b4f7423ba5272f10adb7b5c97bc` |
| D8 | [0.7.0 manuscript](https://github.com/cameronfreer/astra-6-3-math/blob/be5dde16c0c980f4a0550132b848444e810ffaac/laver-consequences/manuscript/laver-consequences.tex) | `42ab7ef5dbef8eeb3e35edd45714a2fb2f3a476b60992e8ebbcc37e31aa23f69` |
| D9 | [0.8.0 manuscript](../manuscript/laver-consequences.tex) | `fcb88a99e8a95217fdf3e6d1a00aef0b5bed3d7eaa9f115b10d72d4ec564467d` |

**I01 · D1 and D2, proof status.** The original caveat about the quantitative interpretation is substantive. The cited fixed existential result alone does not imply a game with arbitrary final tests. D3 specifies the R2 assumptions before the final cut and uses persistence, conditioning on numerical parameters and universal instantiation explicitly. Rechecked C01–07, C11–12. The unpublished interpretation remains conditional.

**I02 · D1 and D2, first threshold.** Both notes lack a formal charge for the coloring translation. D2's uniform proof avoids writing the input but leaves the proof length unknown. D3 keeps the first-threshold inequality inside a conditional paragraph after Corollary 16. Neither the PA report nor the separate numerical estimate of Lemma 18 closes this question. C11–12.

**I03 · D2, period formulation.** Eliminating LT for a statement at table orders does not remove the other mathematical inputs. D3 states S and H5 explicitly, includes the small exponent case, and proves the transfer separately. The final application to U additionally needs totality in the ambient theory. C11, C16, C18.

**I04 · D2, proof extraction.** Deriving a PA proof for a fixed standard numeral from a PA existential by witness reading would be unjustified. D2 already had the compactness argument. D3 retains it, gives the model construction, explains comparison decisions and separates the finite lemmas and segment interpretation assumed from H. Checked the internal descent and the single common realization at the end. No independent certification of H2 is claimed. C08–10.

**I05 · D2, simultaneous cells.** D2 delegated both eligibility calculations to the synchronization reference. D3 writes the shifted product and the transport to the common column. The old witness must be acted on by the position-six row. Ordinary composition alone need not control the new fifth argument. The top bound and the support inequality were rechecked for the longer prefix. C09–10.

**I06 · D2, graph input.** The published statement is about infinite sets. For a bad sequence one must also force the direction of comparison. D3 extracts a strictly increasing order subsequence within one tag. The apex proof already handled isolates for nonempty sources. The empty case for the abstract padding map is recorded in C18. Rechecked C13–16.

**I07 · D2, huge scheme and Friedman.** The measure convention is Definition 14.1 of Hu, rather than the §2 locator of D2. D3 derives the normal measure by the first omitted ordinal and gives the rank argument for uniform arithmetic soundness. The two Friedman implications are conditional because of the publisher-copy limitation recorded in [SOURCES](SOURCES.md). This is a source limitation. It does not affect the graph comparison or the basic joint bound. C10, C16.

**I08 · D3, assembly.** Reviewed the title, abstract, standing hypotheses, numbered statements 1–22, accompanying unnumbered applications and their dependencies against [C01–C18](CLAIMS.md). The three Lean arguments check restricted mathematical steps. The computations and their limits are in [RELEASE](RELEASE.md). No claim of a full formalization, independent verification or publication priority is made.

## 0.2.0 supplement

**I09 · C18, labelled graph equality.** With labels, distinct isomorphic obstructions can be mutually minor. Applying the old abstract antichain predicate directly to all obstructions would therefore require an extra identification. The new upperOfSize uses equality of orders instead. For the converse excluded_avoid proves inclusion, enough for the gap test. The original theorem remains available. Rechecked C19–20, including empty graphs and intervals starting off the iterates.

**I10 · C18, use of conditional Lean results.** The new graph proofs discharge the old padding and extremal assumptions given RS. The two Laver arguments still leave a gap at insertion. C21 and C22–23 identify their different hypotheses. The 30-declaration audit and the module guide distinguish logical axioms from mathematical parameters. The [original evidence](https://github.com/cameronfreer/astra-6-3-math/tree/c8736ec41f7f2ed9e4e476292fac1e059bf9d593/laver-consequences) remains unchanged.

**I11 · Kernel replay.** The optional aggregate Lean 4.36.0 replay exited 139, including after increasing the shell stack and requesting one worker. All ten individual module replays succeeded. The aggregate crash is unexplained. The reproduction script includes the working per-module method. The clean build, statement audit and paper claims are unchanged.

## 0.3.0 supplement

**I12 · C24–25, representation of rows.** The equation asserting that left application by row zero preserves the index literally fails for indices at or above the size. The concrete operation reduces them. Removed this equation from the row assumptions. Transport gives the identity action and agreement gives the required congruence. The initialization and subsequent reconstruction use these facts. K4 now derives the projected edge and closes the insertion gap of I10.

**I13 · C11 and C27–28, strength of the coloring input.** A bare monochromatic configuration need not itself be separated. Refining by residues and integer bins handles this on the very same finite interval with an explicit palette. D4 replaces the separated input with the ordinary theorem at the appropriate proof strength. Rechecked the change of parameters, the effective cutoff argument and both uses of S in §§5 and 7. The PA proof-length question remains open.

**I14 · C26 and C29, interpretation and growth.** Theorems about abstract transitions and finite lists do not certify that all short proofs give those transitions or that the lists can be reflected in the required theory. The new statements make those data explicit. The bridge discharges the finite table portion only. The graph search can omit every entry where the arithmetic test fails, and allowing the weaker bad sequence condition still suffices. No bound on stabilization times is used by the level test.

**I15 · D4, assembly.** Rechecked the unchanged title, abstract, standing assumptions and numbering against the new §5.1 and its consumers. The [formal dependency guide](../lean/README.md) separates the formal results from paper claims and lists unresolved applications. The author and contributing agents performed the checks. There was no independent referee.

## 0.4.0 author audit

**I16 · D4, orders and interpretation.** The paper projected to one above the transported endpoint. The bridge projected to q(k) minus one. Both orders preserve the edge because every required output is at most the endpoint. D5 uses the bridge order throughout §§2–3, including the fallback in the support definition. The proof of Lemma 9 permits replacement chains anywhere below that cap. The standing interpretation input now states the open-premise case explicitly. The description of Lean coverage distinguishes the cited project's §10 from this submission.

**I17 · D4, graph tree.** The 0.3.0 proof guide suggested that the use of forward comparisons could allow longer nodes. This was incorrect. Strictly increasing orders preclude any reverse minor. Replacing every optional graph on a failing interval by the corresponding failure preserves the remaining conditions. The theorem level_iff proves equivalence at every level. This supersedes the suggestion of a weaker comparison in I14. D5 also gives the finite collection argument needed to transfer the totality of the control function from H5.

**I18 · D5, second author check.** Checked all 22 numbered statements against the [map](PROOF-MAP.md), the source applications and the proofs after the cap change. The new coloring argument uses a proof of the uniform finite statement in the relevant calculus. Neither a short tableau nor a PA derivation follows from running the Lean checker. H2–H4 still cover the external interpretation, synchronization and comparison hypotheses in §4. The source limitation on the optional Friedman implications persists. The mathematical review was by the authoring agent only.

## 0.5.0 author audit

**I19 · D5, visibility of the application.** The title and opening described proof machinery before showing the recent coloring application. D6 leads with the ordinary least interval, gives the outer TREE comparison separately from the stronger separated threshold, and identifies the bounded-period case. Checked the program inputs and output witnesses against H5. C33–C34 give the details.

**I20 · D6, explicitness.** An eventual bound alone supplies no starting index here. The trial method computes one with preliminary threshold calls. Under the finite-order hypotheses a different argument uses two proof charges and three requests per iteration. The second reply must identify the least length to justify the exact composition. The fixed-index time bound in §5.2 has its own short majorant proof. None of these steps establishes a numerical tableau length for general sums and products. See C35–C36.

**I21 · D6, numerical two-color proof.** Translating previously chosen centers could destroy their color relations. The final extension is chosen first via profiles, and the shorter construction is applied to the induced coloring. We also checked the step-zero case, the largest exponent and the extra divisions needed to force multiples. The first-threshold comparison uses a 200-coordinate recursion whose totality proof is counted separately from the polynomial argument. C37–C39 record the checks. The agent who proposed the finite construction reviewed §5.3 as a contributing author.

**I22 · D6, scope.** Rechecked the abstract, introduction, examples, numbered results and consumers against the [proof map](PROOF-MAP.md). The new arguments are on paper. The formal sources, recorded axiom reports and two original notes are unchanged. There was no independent review.

## 0.6.0 author audit

**I23 · D6, location and scope.** The introductory comparison and the fixed-index proof were outside the numbered results. D7 gives Theorems A and B on page 1 and Theorem C in §5.1. The two claims in B now have separate proofs. The table on page 4 lists the inputs and the proof map links the statements to their arguments. C43 records the concordance check.

**I24 · D6, cost of the recursion proof.** The former budget gave slack for subterm naming but left the conversion of guarded equations and the two recursive calls implicit. D7 specifies the two base premises, one step premise per coordinate and the generation of each branch. Naming the entire code term gives exactly the required guard. The count includes arithmetic side proofs and the syntax of the premises. C40–C42 recheck the estimate and the final application of Theorem 1. This remains an author-checked paper derivation. It provides no charge for the general 32-color theorem.

## 0.7.0 author audit

**I25 · Is the proposed application immediate?** Yes, conditional on the original charge for a single computation. This includes the adaptive scan. D8 §8.5 makes the short-proof requirement explicit. Theorem D changes both parameters of the uniform statement. The original monotonicity rule permits reducing the allowance and raising the ceiling. A short proof of totality of the hierarchy does not certify termination of searches for all the longer T proofs. This comparison makes no priority or logical separation claim. C44, C48–C50.

**I26 · Missing witnesses.** The early draft cited the exported least-witness maximum for existence. The definition omits unwitnessed requests. D8 cites q5_witness_bound for the original route and traces the program that supplies the individual witness for D. C44 and C49.

**I27 · Rejected row calculation.** An attempted additional stage at μ confused U(4) with U(μ). In §8.3 U(4) is already θ₅, hence U(μ) is larger. The [failed construction](../research/goucher-nest.md) is excluded. D8 uses U only on 0, 1, 4. The later rows are different and their actions are derived separately. C46–C47.

**I28 · Room and projection.** An early proposal used a grid value as if it were a last index. The last inner link in D8 is explicitly reserved to turn the price16 value into enough links for the final seed. We checked the actual intermediate endpoint, the three starting links, the doubled list and the terminal strictness. The bare formula LiftData would lose the last point identity, which §8.4 keeps before projection. C45–C48.

**I29 · Evidence and scope.** Rechecked the two new statements, the revised abstract and table, and the unchanged uses in A–C and 1–22. The source and charge checks here are author checks with assistance from three AI subagents. Neither the new proof nor the specific Hilbert certificates were checked in Lean. Q remains conditional. C44–C50 and the original source records delimit the result.

## 0.8.0 author audit

**I30 · Wrong image in D8.** In §8.3 put B = c ∗ a. Then B2 = θ₅ and Bθ₅ = θ₇. The image W′(θ₅) equals B(K2) = Bμ, strictly below θ₇ since μ < θ₅ and Bθ₅ is live. D8 printed equality with θ₇. D9 [corrects the table](../manuscript/laver-consequences.tex#L2451). The doubling argument only uses an upper bound. [outerRow](../theorem-d/TheoremD/Iteration.lean) proves the strict form. C46–C47.

**I31 · Concordance of D9 with Lean.** The Lean grid uses more spare positions and carries the actual iterates of the fast-growing functions. It projects the input grid, low rows and precision statements to C and lifts there. The paper lifts first and projects the result. Both use C = R′(θ₇) computed at m, and neither supposes another period crossing at C. The [proof guide](../theorem-d/README.md) separates these modifications from the unchanged theorem statement. C48, C51–C52.
