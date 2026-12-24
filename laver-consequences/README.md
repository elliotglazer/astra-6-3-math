# Making ineffective theorems effective with Laver tables

[Paper (PDF)](manuscript/laver-consequences.pdf) · [Assumptions by theorem](manuscript/laver-consequences.pdf#page=4) · [TeX](manuscript/laver-consequences.tex) · [Proof map](verification/PROOF-MAP.md) · [Lean supplement](lean/README.md) · [Hindman in Lean](hindman/README.md) · [Theorem B in Lean](theorem-d/TheoremB.md) · [Theorem D in Lean](theorem-d/README.md) · [Theorem E in Lean](theorem-d/TheoremE.md) · [Research guide](RESEARCH.md)

How long an interval forces a monochromatic configuration in Hindman’s finite sums and products problem? Let $S_0(r,d)$ be the least $M$ such that every $r$-coloring of $[1,M]$ admits $d$ distinct positive integers whose nonempty subset sums and products all lie in the interval and share one color.

**Theorem A.** Use Friedman’s TREE function for both parameters. Apply it **again** to the answer. Under the [ordinary coloring hypothesis S and Hu’s witness implication H5](verification/SOURCES.md), assuming unbounded first-row periods, for all sufficiently large $k$,

$$
\mathrm{TREE}\bigl(S_0(\mathrm{TREE}(k),\mathrm{TREE}(k))\bigr)<q(k)-1.
$$

Here $q(k)$ is the first **order** $m$ at which the first-row period $p_m$ reaches $2^k$. The table has $2^m$ elements. Even allowing bounded periods, the same left side at $p_m$ is eventually below $m$. The inputs grow only if periods are unbounded.

**[Theorem D](manuscript/laver-consequences.pdf#page=30).** How long a proof still gives a witness below $q(5)$? [Goucher’s bound](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower.lean#L214) covers Hilbert proofs of charge $f_{\varepsilon_0}(120)$ in ZFC with a proper class of 1-superhuge cardinals. Assuming $q(5)$ exists, we use his [intermediate results Q](verification/SOURCES.md) to raise that charge to **$f_{\varepsilon_0+2}(2047)$** and lower the common witness ceiling. This applies to every translated bounded existential request in his calculus. The proof rebuilds a grid repeatedly, with one line controlling how many times to use another.

**[Theorem E](manuscript/laver-consequences.pdf#page=34).** Even the proof lengths allowed on later calls can grow with earlier answers. This application follows from a single short certificate and already works with Goucher’s original theorem if that certificate fits. The required charge and the ordinary proof sizes for a fixed TREE–Hindman comparison remain unverified. The [Lean proof](theorem-d/TheoremE.lean) constructs the bounded matrix and proves the adaptive bound conditional on a sufficiently short derivation of its translation.

**[Theorem B, proved in Lean](theorem-d/TheoremB.md).** If $q(5)$ exists, every two-coloring of $[1,q(5)-2]$ contains multiples of 32 with $x>32$, $y>64x$ and $x,y,x+y,xy$ all in the interval and of one color. [Part 1](manuscript/laver-consequences.pdf#page=22) gives an explicit length $M_*$ and allows any divisor and gap parameter up to $2\uparrow\uparrow249$ in the stated ranges. [Part 2](manuscript/laver-consequences.pdf#page=24) proves $M_*<f_{\varepsilon_0}(120)$ unconditionally. The [Lean comparison](theorem-d/TheoremB.lean) needs only existence of $q(5)$ to place that budget below $q(5)-1$.

## What can one threshold do?

* **Feed a bound back into the next question.** Theorem 1 gives a budget for adaptive requests under finite-table and interpretation hypotheses. In [Theorem C](manuscript/laver-consequences.pdf#page=20), three requests compute the displayed function once. With a uniform PA proof of the finite coloring theorem, two proof lengths give an index for any prescribed number of iterations. Their numerical sizes remain open.
* **Find one interval for many assertions.** Theorem 12 computes a common interval of agreement for short provable eventual assertions without deciding the truth of extra universal premises.
* **Find where the bound starts.** Theorems 13–14 search for a specific trial length and a PA proof that it suffices. With the stronger interpretation inputs, preliminary Laver evaluations then give a cutoff.
* **Bound a gap when the last exception is inaccessible.** Independently of Laver tables, Theorem 20 compares the best uniform gap bound for excluded minors with the length of a controlled bad sequence, with a shift of one in the starting order. Theorem 22 combines graph and arithmetic requirements on one interval.

**Another use of $q(5)$.** Under the stated hypotheses, §5.2 bounds the time to compute floors of real exponential towers at this fixed threshold, if it exists. The corresponding proof-length estimate for the general coloring application remains open.

## Verification

**Protocol_A tracked author verification** for the stated conditional results and the independent graph argument, edition 2 with the [December handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). AI-generated research with an author check only. The [source record](verification/SOURCES.md) distinguishes hypotheses in the paper from imported Lean proofs. There has been no independent review.

### Lean coverage

**Finding a length and a PA proof.** Given a totality proof in B. Hu’s huge-cardinal calculus, the [verified search](trials/TrialSearch.lean#L12) in Theorem 13 returns a positive standard trial length and a checkable PA derivation. Every component of a finite witness tuple is bounded separately by the trial level. No LT is required.

**The long interval in Theorem 14.** [Lean proves](trials/Theorem14.lean#L134) the $2^{d_i}$ range for standard inputs at the cutoff in equation (15), using LT for the preliminary searches. The [finite theorem](trials/Theorem14.lean#L110) works from the required period hits and a certified trial length $\ell\ge6$. We raise shorter lengths to six before computing the cutoff. The [proof guide](trials/README.md) explains how one trial admits the entire interval.

**One bound for every input through $2^k$.** Under LT, [Lean verifies an alternative cutoff](trials/RangeCutoff.lean#L47) for the exponential consequence of Theorem 14. The argument works for every fixed arithmetic term in place of $2^k+1$. For this family [every true fixed-cutoff instance is PA-provable](trials/RangeExclusion.lean#L45) under the same hypotheses.

[Theorem A](lean/Consequences/TheoremA.lean) now includes a proof of [Kruskal’s tree theorem](lean/Consequences/Kruskal.lean#L106) for the embeddings used here. The [combined proof](hindman/FromHindman.lean#L62) imports Yao Xu’s proof of the infinite sums and products theorem. Both comparisons use a growth implication for the specified searches, with unbounded periods required only for the threshold form. The [least lengths](hindman/FromHindman.lean#L40) and [standard truth of the path sentence](hindman/FromHindman.lean#L52) require no growth assumption.

**Adaptive coloring questions.** Start at $\mathrm{TREE}(k)$. At each step choose the number of colors, length, divisor and both gap parameters up to the running maximum. The answer is the least interval that works. For any **fixed** number of steps, [Lean gives one bound](hindman/FromHindman.lean#L76) $B$ for all branches with $\mathrm{TREE}(B)<q(k)-1$ eventually under the same growth and totality hypotheses. The [period version](hindman/FromHindman.lean#L86) needs only growth. For [growing depth](hindman/FromHindman.lean#L93) use the growth implication for one loop. Both the initial allowance and the number of questions may then be $\mathrm{TREE}(X(k))$. The cutoff is unspecified. See [pages 38–39](manuscript/laver-consequences.pdf#page=38).

[Theorem C](lean/Consequences/TheoremC.lean) gives another route. Once both proof charges fit, [one crossing](bridge/Concrete.lean#L197) covers every start up to $2^k$ and every iteration count through $\lfloor X(k)/3\rfloor$. The [executable checkers](lean/Consequences/CheckedSearch.lean) now supply trace soundness. With local interpretation rules for these requests and the specified square entries, even $(2(y+2))^{y+1}$ lies below $q(k)-1$ for the [last answer](bridge/Concrete.lean#L227) after a positive number of iterations. The [guide](lean/README.md) separates these assumptions.

**What does it cost to certify the first answer?** The [appendix](manuscript/laver-consequences.pdf#page=35) separates that question from proving that an answer exists. Both [the coloring trial](bridge/ColorFormula.lean#L66) and [the TREE trial](bridge/TreeFormula.lean#L127) now have verified bounded arithmetic formulas. Given a pure proof that some trial succeeds for every input, the [tableau construction](bridge/Wrapper.lean#L137) adds 293,760 units for coloring or 695,584 for TREE to certify the least answer and its history. It uses one true universal arithmetic premise per search. The starting proofs and their lengths remain open in Lean.

**How much does compactness cost?** The [new deduction](manuscript/laver-consequences.pdf#page=37) encodes a coloring one bit at a time. Starting with a proof that every path encounters a prefix forcing a solution, in the [set formulation](bridge/Bar.lean#L59), the tableau obtains a uniform interval bound. It adds [1,517,871](bridge/ColorCompact.lean#L100) units to reach the existence statement or [1,828,046](bridge/ColorCompact.lean#L118) to include the complete history, using two or three true universal arithmetic premises respectively. Lean proves the [set formulation from the infinite theorem](bridge/ColorPath.lean#L133) in the standard model. Its proof charge in finite-order arithmetic remains unknown.

**From one path to a uniform interval.** We can go back one step further. Start with a proof of an [infinite statement](bridge/Route.lean#L51) in which the time of success can depend on the entire path. [Lean verifies](bridge/InfiniteColor.lean#L39) that in the standard model this is equivalent to the ordinary infinite sums-and-products theorem. The [pure path selection argument](bridge/PathBar.lean#L67) costs 316,336. Including compactness and the complete history, the [total added charge](bridge/InfiniteColor.lean#L67) is 2,144,382 with the same three universal premises. The [appendix](manuscript/laver-consequences.pdf#page=37) explains what remains to be priced.

**How much room is left below the threshold?** A [second deduction](manuscript/laver-consequences.pdf#page=36) works in pure finite-order arithmetic. It names a predecessor and calculates the whole history from the answer. The [extra charges](bridge/RecordTerm.lean#L98) are 364,906 for coloring and 876,712 for TREE. After $j>0$ iterations, spend each remaining round asking for TREE at the largest available number. Apply $u\mapsto 2^u$ to the final history $X(k)-3j$ times. [The resulting number](bridge/PureGame.lean#L125) still lies below $q(k)-1$ under the table and interpretation hypotheses for these requests.

The [Theorem D supplement](theorem-d/README.md) checks both ranges end to end. Only the existence of $q(5)$ is assumed for the advertised bound. The strict increase in the numerical charge needs no hypotheses. See [K5](verification/RELEASE.md) for all eleven axiom reports. The [Theorem E guide](theorem-d/TheoremE.md) explains the formalized scan and a sufficient proof-size test. See [K6](verification/RELEASE.md) for fifteen additional reports. [Theorem B in Lean](theorem-d/TheoremB.md) checks both the finite coloring theorem and the numerical comparison, including the [multiples of 32](theorem-d/TheoremB.lean#L79). See [K7](verification/RELEASE.md).

* The [concrete table proof](bridge/Concrete.lean) derives the tall edge in the table of order $q(5)-1$ given just the first-hit hypothesis in a binary table family. At larger scales it needs [one specified nonzero product per scale](bridge/README.md). The [insertion proof](lean/Consequences/Insertion.lean) handles the general line.
* The [adaptive game](lean/Consequences/Game.lean), [conditional replies](lean/Consequences/Conditional.lean) and [common interval](lean/Consequences/Envelope.lean) use explicit local interpretation assumptions. The proof of those rules for the tableau calculus remains on paper.
* [Section 5.1](lean/Consequences/Hindman.lean) reduces separation, divisibility and both collision conditions to ordinary finite sums and products on the **same interval**.
* [Theorem 20](lean/Consequences/Obstructions.lean) and [Corollary 21](lean/Consequences/Runs.lean) use the graph minor theorem. [Theorem 22](lean/Consequences/Diagonal.lean) adds finite lists of programs and eventually true tests. The uniform bound is independent of the classes.
* The [proof guide](lean/README.md) lists the external inputs and the remaining work on formal arithmetic. The [alternative coloring proof](bridge/Concrete.lean) uses the uniform request in the finite-order game and avoids the eventual growth estimate for this application. The 32-color, 32-term question at $q(5)$ remains open.

[Scope](PROJECT.md) · [Claim inventory](verification/CLAIMS.md) · [Source checks](verification/SOURCES.md) · [Findings](verification/FINDINGS.md) · [Version and reproduction](verification/RELEASE.md) · [Hashes](SHA256SUMS)

From the repository root run `python3 laver-consequences/verification/check.py --rebuild --lean`.

For the additional check against the pinned Laver sources follow the [bridge instructions](bridge/README.md).
