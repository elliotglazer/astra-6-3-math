# The lower bound for the diagram · Claim ledger

[Proof of §36](../manuscript/sequence-hod.pdf) · [Calculations](ChU-notes.md) · [Diagram](L-ledger.md) · [Forced measures](D-ledger.md)

The working assumption is $\mathsf{ZF}+\mathsf{DC}+R_{\sigma_{\rm diag}}$. The parameter $r$ is a set of streams. Section 5 allows an arbitrary set in the parameter lemma. Its later use of a real as a base is a separate step.

| ID | Location and assertion | Dependencies and verification |
|---|---|---|
| ChU01 | ChLow, first paragraph. Obtain $P_0(p)$ in the ambient model. | L:guard for a full ambient rank. A limit height with the two ordinal tests contains the graphs on $\omega$ into each given component. |
| ChU02 | ChLow, choice requirements. The class $N$ contains $C$ with actual stage histories. | ChU01, L:compress, L:bounded, L:closure, K:stages. DC supplies descents in non-wellfounded set relations. Countable choice and Collection suffice for names and codes. |
| ChU03 | ChLow, reindexing. The maps $j_e$ preserve the tests and fix all ordinals below $h_a$ when $e$ fixes the initial segment through $a$. | ChU02 and L:code. Strict monotonicity and continuity preserve the cofinality restriction. Apply clause 4 with the ordinal as a member of $h_a$. |
| ChU04 | ChLow:stages. Elementarity on a construction stage. | ChU02–03. Use the history matrix, exact pairs, graph evaluation, finite assignments and the terminal satisfaction table in L:formula. The truth assertion is about a set. |
| ChU05 | ChLow:finite. The images of any one ordinal eventually agree. | ChU03. Intervals start at successors and have nondecreasing lengths. Turning a single bit changes one copy of an entire interval and retains the joint pattern for that comparison. Infinitely many strict changes would yield a descending sequence. |
| ChU06 | ChLow:measure. The parameter images agree. | ChU03–04. The stream loses one entry under each map. Deleting two different entries gives streams that eventually agree with one another. The target stage contains the whole original stream space. |
| ChU07 | ChLow:measure. Stabilization on $B_r$. | ChU04–06, D01, K01. Use one decoder and uniqueness over a reflecting stage. Its index and all finitely many ordinal inputs stabilize. |
| ChU08 | ChLow:measure. Every internal map into a smaller ordinal is eventually constant on $z$. | ChU03 and ChU07. The two deletion maps at $n,n+2$ send the respective arguments at $n,n+1$ to the same point. Both fix the possible answers. |
| ChU09 | ChLow:measure. The eventual filter is an internal complete ultrafilter. | ChU08. Strict increase gives nonprincipality, and the shifted first point exceeds $\omega$. Replace the stream by an arbitrary member of its tail class in the definition. For completeness use a first omitted index and an extra value for no omission. |
| ChU10 | ChLow:measure. The supremum belongs to $T^B$. | ChU09 and D01 inside $C$. The parameter model is a set-generic extension of ordinary HOD there. Use the forcing truth lemma separately for each ordinal. |
| ChU11 | ChLow:main. One inner model with unbounded measurables and an inaccessible limit of them. | ChU10 makes $T^B$ unbounded. D18 with the empty real gives a fixed $D$. Interlace its measurables with the distinguished ordinals, then use ChU09 again. Inaccessibility descends to $D$, giving the full set rank and hence consistency. |
| ChU12 | ChLow:limits. Higher lower bound and conditional conclusion. | ChU10–11. Interlace with $T^B$ for the limit points and with the inaccessible limits in $D$ for the stronger set model. A single inner model realizing all of $T^B$ would see measurable limits there. No existence of such a common model is assumed for the set-model conclusions. |
