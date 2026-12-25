# Findings and status

Initial record for 0.2.0, with updates through 0.10.0. The original files are in [research](../research/). This ledger distinguishes changes to the proof from remaining source work. No independent referee has reviewed this revision.

| ID | Question or change | Disposition |
| --- | --- | --- |
| F1 | Original G8 compares words as long as $2D$. The pair estimate only covers length $D$. Can one condition on a first successful test? | The original compression works. The revision uses a shorter spacing and the second square estimate. At $j=d/2-1$ the cut is still $2d$, and at the first hit the shortened length is at most $D$. Conditioning specifies only positions at or above the cut. See [G8](../manuscript/laver-geometry.pdf#page=7). |
| F2 | Original G14 argues from finite truncations to infinitely many high bits. | The tests below each truncation suffice for descent. On their common event the same bound holds on a cofinal sequence for every fixed cut. Monotonicity fills intervening lengths. The four extra bits are independent. See [G14](../manuscript/laver-geometry.pdf#page=12). |
| F3 | A finite output action valid at a single level does not automatically give arbitrary-level square estimates. | [G §3](../manuscript/laver-geometry.pdf#page=4) now proves the weak inequality at arbitrary levels and isolates the strict case at $D+1$. It derives the carry step, including the negated column, and the induction triples. This adaptation of Hu's proof deserves separate review. |
| F4 | The original checking program was unavailable. | K1 and K2 are new implementations. The period-four count 34697 and the byte counts agree with the originals. The revised inequalities use additional level-20 counts. This establishes no identity with the missing program. |
| F5 | A delay of one partial revolution might enter the reduction in B5. | The product of the other strands has its new value immediately after the selected pass. Before the selected strand next reaches the front, each remaining crossing preserves the product of those other strands or leaves the passing color unchanged. The revised proof spells out the timing. Small examples check the selected position as well as the time. |
| F6 | Which external results are available in final editions? | S1 uses the journal PDF and S2 has a published formulation there. Final-edition and correction checks for the original Dougherty papers, Dougherty–Jech and Dehornoy have not all been completed. Hu's reflection and program results are preprint inputs and explicitly assumed. There is no Protocol_A completion claim. |
| F7 | Scope of the motivating questions | The limiting law and braid bounds are proposed results. Neither efficiency of individual frequency computation nor the generator-pair extremality problem is settled. Priority has not been established. |

The [Lean supplement](../formal/README.md) checks the finite conditioning step of F1 and the width reduction of F5 for all starting positions. For F3, [Square](../formal/Square.lean) proves the three bounds at every aligned cut and the scaling formula at every level above the square. It uses finite restoration for the carry step. At 0.2.0 F2 remained a paper argument. [Decay](../formal/Decay.lean) proves Lemma 9, and [HaarRows](../formal/HaarRows.lean) gives the limiting law with sharper constants. The estimates for the mass at four and the positive support argument still needed separate verification at that stage.

The initial author pass covered the arguments and dependencies in [CLAIMS.md](CLAIMS.md). The priorities at that stage were the full-block entry computation in G §3, the new recurrence constants, the conditional probability estimate for the last byte and the moving suffix test in B6.

## Companion papers

[Audit and attribution](DIAGONAL.md) records the dependency on hzyhhzy, the missing returns note and the references that did not match the supplied geometry version. The new formalization proves the atom scan and the equivalence for runs of atoms. It leaves the next-bit identity as a hypothesis in the fourth-drop theorem.

## Update for 0.3.0

| ID | Question or change | Disposition |
| --- | --- | --- |
| F8 | Can the last-byte estimate be avoided for the majority claim? | Yes. [FourCount](../formal/FourCount.lean) and [Support](../formal/Support.lean) give $\omega_2>0.517$. The proposed sharper interval still uses the longer estimate and K1–K2. |
| F9 | Does the positive mass survive infinitely many cuts (F2)? | [Support](../formal/Support.lean) proves G14 by monotonicity on a limsup event and proves exact support. [Moments](../formal/Moments.lean) proves almost-sure finiteness and infinite expectation for the image size. |
| F10 | Do the companion arguments require Hu's logical comparison for finite insertion? | T §2 gives a local derivation using G §3. The exact hypotheses are in [S3](SOURCES.md). K4 tests insertion through level 10. The reflection and domination applications retain the separate assumptions in S4. |
| F11 | Can the old cap alone determine the next hit? | Saturation alone cannot. The [review](../research/diagonal-review.md) checks the additional carry argument of F18–20 conditional on its finite inputs. [Midpoint](../formal/Midpoint.lean) checks the deduction after preservation of the critical entry. See the [outstanding checks](DIAGONAL.md). |

F6 remains open. These records describe AI-assisted author verification. Independent review and a complete Protocol_A check remain outstanding.

## Update for 0.4.0

| ID | Question or change | Disposition |
| --- | --- | --- |
| F12 | Can the sharp estimate in F8 be checked without constructing a level-32 table? | [SharpCount](../formal/SharpCount.lean) combines two 16-bit blocks for the upper bound. The five-step lower bound uses three thresholds. [LimitingLaw](../formal/LimitingLaw.lean) gives $0.52851<\omega_2<0.529366$ after the tail deduction. |
| F13 | Does the all-ones byte invalidate the count? | [LastByte](../formal/LastByte.lean) treats it separately. [TwentyCheck](../formal/TwentyCheck.lean) checks 73,176 cells in 5,523 row prefixes. The shortcut uses [insertion](../formal/Insertion.lean), now proved in Lean under the finite hypotheses of T §2 (F10). K1 checks the complete level-20 table separately. |
| F14 | Can one cover the exceptional parameters using only the first block? | [JumpCover](../formal/JumpCover.lean) also uses cylinders of length $2d$ for a boundary case. [Dimension](../formal/Dimension.lean) sums the costs of both lengths for each exponent above $11/12$. This concerns parameters of embeddings. G13 on individual images remains separate. |
| F15 | Must continuity be assumed to classify endomorphisms? | [LimitShelf](../formal/LimitShelf.lean) proves continuity directly from a finite orbit and identifies the translation uniquely. [Congruence](../formal/Congruence.lean) checks the general congruence classification separately. |

The [edition checks](EDITIONS.md) record the versions inspected, substitutions and correction searches. F6 remains open for five published texts. The [diagonal audit](DIAGONAL.md) records the remaining hypotheses in F19 and G23.

## Update for 0.5.0

* **Outer descent.** The old diagonal supplies more than its period. The half-period entry bounds the rank of every nonzero diagonal image. This removes the separate width-one calculation at the final cap and discharges the exceptional outer label by projection.
* **Inner descent.** The exceptional label needs only two adjacent entries of one row. Composition and left distributivity give the transport identities. The [conditional Lean theorem](../formal/Diagonal.lean) checks this deduction.
* **Scope.** Preservation of the safe column now follows under the [three earlier inputs](DIAGONAL.md). The remaining checks include the old diagonal, the two groups of finite transition conditions and the backward products in F20. The general one-level lemma at arbitrary intermediate caps remains outside this formalization.

## Update for 0.6.0

* **Old diagonal.** [CapInduction](../formal/CapInduction.lean) derives it as a conclusion. Between consecutive powers of $p$ only the already completed digits are carried. Computing the next entry by recursion removes the separate geometric growth estimate from this induction.
* **Base case of F17.** The first two blocks suffice for the exceptional short row at $p^2$. With the projected short-label alternatives this proves the $s=1$ case. The [two remaining hypotheses](DIAGONAL.md) exclude that case and exclude the target row $g$ from the short-label tests.
* **Open checks.** The proof still needs both families of transitions. In particular the repetition proved at $pw$ uses $p$ source bits. The proposed construction of the exceptional witness for $s\ge2$ uses $p^2$ source bits. The edition checks in F6 and the separate backward computation for row 11 also remain open.

## Update for 0.7.0

* **Precision in F17.** The composition uses only the cubic part of T6. At a reduced cap $dh$ the first gap gives $J_{U_d}(h)\ge dh$ with the action computed at the cubic cap and $h\le d^2$. This justifies reducing the inner argument modulo $2^h$. The [formal proof](../formal/WideScale.lean) includes this step.
* **Exceptions.** The [two columns and the upper endpoint](../formal/Exceptional.lean) now follow without transition hypotheses. The short labels and the remaining ordinary labels still require witnesses as specified in the [audit](DIAGONAL.md). The higher lifts in T6 and the separate propagation to row 11 remain open in Lean.

## Update for 0.8.0

* **A single hypothesis.** [`diagonal_of_short`](../formal/Transitions.lean) takes `Short` at $T$. The induction proving F17 needs its projection to $p^3/2$ and works for all positive exponents, extending the earlier range $1\le s<p$.
* **Pure digits.** [The action identity](../formal/Repeated.lean) holds at digit boundaries even at saturation. The resulting rank inequality suffices. The proof of F17 no longer needs full interpolation.
* **Shifted digits.** [The bound at input two](../formal/ShiftRank.lean) uses the shifted square estimate at a scale dividing the source width. This removes the appeal to the stronger shifted estimate (13) in F17. Other uses of the shifted estimates remain subject to review.

## Update for 0.9.0

* **Level 257.** At that level the single product $13*3=65534$ gives both exact hits used in the growth argument. In the Lean proof of (12) the transported edge from 4 to 16 can use the row $14*14$ without evaluating its label. The shifted form of A6 remains open.
* **Last interval.** The [proof](../formal/LastInterval.lean) checks the small residues at level 8 and uses the rank bound for $g$ for the twelfth row. The [individual transitions](../formal/LastRows.lean) use the same hit at 256 obtained from row 13.
* **Open computations.** The eight inputs in 0.9.0 distinguish the level-256 tests from the bounds at $T$. A proof using the long estimates to bound the two carries needs an independent check at 257 to avoid circularity.

## Update for 0.10.0

* **Independent products.** The proof in the [appendix](../manuscript/laver-fifteen.pdf#page=18) obtains $13*3=65534$ at level 257 and $1*2=12$ at level 256. This removes the potential cycle through the scan in §6. The unshifted estimates (12) and (13) and F12 now have Lean proofs without any assumed table entries. Applying (13) to $13*14$ also settles the rank bound on row 13.
* **Negative tests.** In temporary copies of [CarryCheck](../formal/CarryCheck.lean), replacing the child index by the current index made the kernel decide that the node test was false. Reusing column one for every root lookup made the coverage test false.
* **Boundary.** The level-257 carries alone give no proof of their lifts to $T$. Both remain among the [six open inputs](DIAGONAL.md#remaining-inputs-in-0100). The translated estimates in A6 also remain open.
