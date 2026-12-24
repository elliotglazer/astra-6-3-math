# A finite diagram for the Chang model · Claim ledger

The locations refer to [the manuscript](../manuscript/sequence-hod.pdf). The [working derivations](L-notes.md) give the coding details and the changes of universe. Write $U\models\mathsf{ZFC}$ and $C=C^U=L(\mathrm{Ord}^\omega)^U$. The unconditional obstruction is L07–L08. L09–L12 specify exactly where a term presentation is assumed.

## A set of tests

| ID | Proof location and claim | Verification and dependencies |
|---|---|---|
| L01 | L:lists, L:compress. Simultaneous compression and extension for countably many lists. | Close the union of ranges with zero and the desired countable initial segment. There are countably many cuts. Its enumeration has no countable-cofinality value at a successor position. Extend by ordinal addition to $\omega_1$. The inverse lists retain their continuity and have successor values at successor places. |
| L02 | L:formula. Fixed value and distinguishing formulas and a finite family of tests. | L01. Jointly compress pairs for the atomic comparisons. Use the set of names below the last position value plus $\omega_1$ for the collapse test. Define the fresh coordinate by the least bound of a name for the parameter. The defining formulas refer only to the format of the data. The Chang recursion test uses K01, set satisfaction and existence of every definable slice. |
| L03 | L:code. One first-order witness condition $P_0(p)$ and guarded rank sentence $\sigma_{\rm diag}$. | L02. Write out the finite relativizations to the set $M$. The closure assertion on lists, pattern comparisons and restrictions are in the surrounding structure. Use the least nonzero limit $w$, the least positive ordinal omitted as a range of a function on $w$, and the absence of a largest ordinal. |

## Arbitrary ordinal coordinates

| ID | Proof location and claim | Verification and dependencies |
|---|---|---|
| L04 | L:collapse. Transfer of comparisons and existential witnesses. | L01–L03. Given $U\models P_0(p)$, compress any finite joint instance. The test on each subtuple agrees by pattern invariance. Push a witness from $M$ by the same extension map used on the parameters. A descending membership sequence would compress at once to a descent in $M$. |
| L05 | L:bounded. Wellfounded extensional set quotients with compatible collapses. | L03–L04. Above the final position of the upper name shorten a predecessor list to consecutive positions. Clause 4 identifies the values, and $\xi+\omega_1\le m+\omega_1$ for $\xi<m+\omega_1$. This captures every predecessor and every distinguishing witness within the bound. Coherence follows by set recursion on the induced predecessor sets. |
| L06 | L:collapse, L:closure. The transitive image $N$ satisfies the indicated tests and contains $C$. | L01–L05. The marked ordinals are unbounded. Choose names for an ambient countable list by Collection and Choice in $U$. One map on small lists fixes all natural numbers on values and carries the function of the small values to this list. Transfer the finite set operations and Chang histories. Correct stream spaces and set satisfaction give the stages of K01. |
| L07 | L:closure, L:guard. No $p\in C$ satisfies $P_0$ even with all tests performed in $U$. | K01–K02, L02, L05–L06. With $p\in C$ every bounded quotient and collapse is computed in $C$, giving $N=C$. Over a name for $p$ with least final coordinate $\beta$, the projections at $\beta+1$ and $\beta+2$ have the same pattern. Both satisfy the single-valued defining test in $C$, contradicting distinctness. |
| L08 | L:guard, L:main. $C\models\neg R_{\sigma_{\rm diag}}$ and $U\models R_{\sigma_{\rm diag}}$ exactly when $U\models P$. | K02, L03, L07. At the guarded height all streams into each candidate ordinal up to $\Omega$ are present. Thus $\Omega=\omega_1^U$. Small lists, maps from $\omega$ to $M$ and required finite tuples fit below the height. Literal relativizations to $M$ are absolute. Conversely a true witness in $U$ works at all sufficiently high limit ranks. This yields the inconsistency of $E_1^C(\sigma_{\rm diag})$ and the implication from $\mathsf{ZFC}+\mathsf{CM}+P$ to $E_3(\sigma_{\rm diag})$. |

## Explicit sufficient hypothesis

| ID | Proof location and claim | Verification and dependencies |
|---|---|---|
| L09 | L:input, L:extract. A term presentation gives the list evaluations with simultaneous comparisons. | Assume generation, projections, joint availability and truth on the finite family of L02, and set restrictions. Enumerate occupied intervals of length $\omega_1$. Their beginnings must be present. Store all offsets, argument places and any dummy zero in the label. A change of list preserves suitability and limit status in a finite union. |
| L10 | L:extract. The values on small lists form an extensional set with the required tests and ambient countable closure. | K02, L01, L09. Compress any witness while fixing a countable initial segment covering the parameters. For a countable list use also names for all entries and natural numbers, then preserve the function and entry tests. These calculations pass to the transitive collapse. |
| L11 | L:extract, L:main. The collapse of the small evaluations satisfies $P_0$ under the presentation hypothesis. | L03, L09–L10. Repeat the tail of a predecessor more often than the cardinality of the fixed upper value. The pair pattern gives equality at every ordered pair of separated placements. A third placement gives equality for overlapping tails. This is clause 4. |
| L12 | L:strong. A full ZFC rank $W$ of $C$ cannot have the specified term presentation in $W$ for $C^W$. | L08–L11 inside and outside $W$. The presentation in $W$ would put an actual set witness in $W$, which satisfies the height guard. The consequence for $\sigma_{\rm str}$ uses K:guard and the explicit additional hypothesis of such presentations at the candidate full ranks satisfying $\mathsf{CS}$. |

All proof inputs are given in the manuscript. L:input is a stated hypothesis on terms and indiscernibles. The construction under ChStart:J is given in the [accompanying sections](ChS-ledger.md).
