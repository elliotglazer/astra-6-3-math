# Making ineffective theorems effective with Laver tables

[Paper (PDF)](manuscript/laver-consequences.pdf) · [Assumptions by theorem](manuscript/laver-consequences.pdf#page=4) · [TeX](manuscript/laver-consequences.tex) · [Proof map](verification/PROOF-MAP.md) · [Lean supplement](lean/README.md) · [Theorem D in Lean](theorem-d/README.md) · [Research guide](RESEARCH.md)

How long an interval forces a monochromatic configuration in Hindman’s finite sums and products problem? Let $S_0(r,d)$ be the least $M$ such that every $r$-coloring of $[1,M]$ admits $d$ distinct positive integers whose nonempty subset sums and products all lie in the interval and share one color.

**Theorem A.** Use Friedman’s TREE function for both parameters. Apply it **again** to the answer. Under the [ordinary coloring hypothesis S and Hu’s witness implication H5](verification/SOURCES.md), assuming unbounded first-row periods, for all sufficiently large $k$,

$$
\mathrm{TREE}\bigl(S_0(\mathrm{TREE}(k),\mathrm{TREE}(k))\bigr)<q(k)-1.
$$

Here $q(k)$ is the first **order** $m$ at which the first-row period $p_m$ reaches $2^k$. The table has $2^m$ elements. Even allowing bounded periods, the same left side at $p_m$ is eventually below $m$. The inputs grow only if periods are unbounded.

**[Theorem D](manuscript/laver-consequences.pdf#page=31).** How long a proof still gives a witness below $q(5)$? [Goucher’s bound](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower.lean#L214) covers Hilbert proofs of charge $f_{\varepsilon_0}(120)$ in ZFC with a proper class of 1-superhuge cardinals. Assuming $q(5)$ exists, we use his [intermediate results Q](verification/SOURCES.md) to raise that charge to **$f_{\varepsilon_0+2}(2047)$** and lower the common witness ceiling. This applies to every translated bounded existential request in his calculus. The proof rebuilds a grid repeatedly, with one line controlling how many times to use another.

**[Theorem E](manuscript/laver-consequences.pdf#page=35).** Even the proof lengths allowed on later calls can grow with earlier answers. This application follows from a single short certificate and already works with Goucher’s original theorem if that certificate fits. The required charge and the ordinary proof sizes for a fixed TREE–Hindman comparison remain unverified. Theorem E is a paper argument.

**Theorem B.** [Part 1](manuscript/laver-consequences.pdf#page=22) gives a numerical bound without Laver or coloring assumptions. [Part 2](manuscript/laver-consequences.pdf#page=24) compares it with $q(5)$. Under the row and interpretation hypotheses, if $q(5)$ exists, every two-coloring of $[1,q(5)-2]$ contains multiples of 32 with $x>32$, $y>64x$ and $x,y,x+y,xy$ all in the interval and of one color. The bound even allows any prescribed divisor and gap parameter up to $2\uparrow\uparrow249$ in the stated ranges.

## What can one threshold do?

* **Feed a bound back into the next question.** Theorem 1 gives a budget for adaptive requests under finite-table and interpretation hypotheses. In [Theorem C](manuscript/laver-consequences.pdf#page=20), three requests compute the displayed function once. With a uniform PA proof of the finite coloring theorem, two proof lengths give an index for any prescribed number of iterations. Their numerical sizes remain open.
* **Find one interval for many assertions.** Theorem 12 computes a common interval of agreement for short provable eventual assertions without deciding the truth of extra universal premises.
* **Find where the bound starts.** Theorems 13–14 search for a specific trial length and a PA proof that it suffices. With the stronger interpretation inputs, preliminary Laver evaluations then give a cutoff.
* **Bound a gap when the last exception is inaccessible.** Independently of Laver tables, Theorem 20 compares the best uniform gap bound for excluded minors with the length of a controlled bad sequence, with a shift of one in the starting order. Theorem 22 combines graph and arithmetic requirements on one interval.

**Another use of $q(5)$.** Under the stated hypotheses, §5.2 bounds the time to compute floors of real exponential towers at this fixed threshold, if it exists. The corresponding proof-length estimate for the general coloring application remains open.

## Verification

**Protocol_A tracked author verification** for the stated conditional results and the independent graph argument, edition 2 with the [December handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). AI-generated research with an author check only. The [source record](verification/SOURCES.md) distinguishes hypotheses in the paper from imported Lean proofs. There has been no independent review.

### Lean coverage

The new [Theorem D supplement](theorem-d/README.md) checks both ranges end to end. Only the existence of $q(5)$ is assumed for the advertised bound. The strict increase in the numerical charge needs no hypotheses. See [K5](verification/RELEASE.md) for all eleven axiom reports. The earlier Lean package is unchanged. The TREE application, its iterated bound and the numerical two-color argument are paper proofs. The [proof-length audit](manuscript/laver-consequences.pdf#page=25) counts the tableau for the numerical recursion in Theorem B(2).

* The [concrete table proof](bridge/Concrete.lean) derives the tall edge in the table of order $q(5)-1$ given just the first-hit hypothesis in a binary table family. At larger scales it needs [one specified nonzero product per scale](bridge/README.md). The [insertion proof](lean/Consequences/Insertion.lean) handles the general line.
* The [adaptive game](lean/Consequences/Game.lean), [conditional replies](lean/Consequences/Conditional.lean) and [common interval](lean/Consequences/Envelope.lean) use explicit local interpretation assumptions. The proof of those rules for the tableau calculus remains on paper.
* [Section 5.1](lean/Consequences/Hindman.lean) reduces separation, divisibility and both collision conditions to ordinary finite sums and products on the **same interval**.
* [Theorem 20](lean/Consequences/Obstructions.lean) and [Corollary 21](lean/Consequences/Runs.lean) use the graph minor theorem. [Theorem 22](lean/Consequences/Diagonal.lean) adds finite lists of programs and eventually true tests. The uniform bound is independent of the classes.
* The [proof guide](lean/README.md) lists the external inputs and the remaining work on formal arithmetic. The [alternative coloring proof](bridge/Concrete.lean) uses the uniform request in the finite-order game and avoids the eventual growth estimate for this application. The 32-color, 32-term question at $q(5)$ remains open.

[Scope](PROJECT.md) · [Claim inventory](verification/CLAIMS.md) · [Source checks](verification/SOURCES.md) · [Findings](verification/FINDINGS.md) · [Version and reproduction](verification/RELEASE.md) · [Hashes](SHA256SUMS)

From the repository root run `python3 laver-consequences/verification/check.py --rebuild --lean`.

For the additional check against the pinned Laver sources follow the [bridge instructions](bridge/README.md).
