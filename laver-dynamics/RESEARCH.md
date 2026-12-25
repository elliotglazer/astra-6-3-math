# Research guide for the Laver papers

## Starting point

The motivating question asks for a natural finite principle that reflects the strength of large cardinals. The discussion around Elliot Glazer's question, in particular the comments by @ModelOfTheory on monogenic shelves and the endomorphisms of the inverse limit, suggested looking beyond the distinguished first row. The problem is to read a threshold from the algebra itself and to understand how representative its extremal behavior is.

The contributor supplied [Laver_geometry.tex](research/Laver_geometry.tex) and [Braid_dynamics.tex](research/Braid_dynamics.tex). These are the original working notes, preserved byte for byte in commit `6ea7b23` and in the [manifest](SHA256SUMS). They include the original proofs, examples and bibliography. They predate the edits in the current [geometry](manuscript/laver-geometry.tex) and [braid](manuscript/braid-dynamics.tex) papers. The originally linked PDFs and Laver_checks.py were unavailable. The new programs were written from the definitions. No earlier computation log, private conversation or complete history of the original discovery is represented here.

## From row frequencies to geometry

The original first theorem concerns strict image drops. In this revision the first theorem addresses the question in [Biane §8](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=20). Existence of each limit permits escape of all mass. The argument instead couples the exponents at all levels by one binary expansion. The height law then follows from translating the parameter by one. This shift is essential when comparing heights with image sizes.

* [Section 3](manuscript/laver-geometry.pdf#page=4) derives the carry identity by inserting full blocks in reversed numbering. It treats the zero high part separately and supplies the simultaneous induction that constructs the rows used at the next scale. This makes the finite ingredients of Hu's argument inspectable independently of the arithmetic comparison.
* [Proposition 8](manuscript/laver-geometry.pdf#page=7) originally tested positions $D-4jd$ against a bound of $4d$. The largest possible input length is $2D$. At a cut $s\ge2d$ this already fits $s+2D-d$. Compression to $2d$ therefore suffices. Spacing by $2d$ gives $d/2-1$ tests, and the exponent of $u$ in the numerator improves from $d-5$ to $d-3$. The new recurrence gives dimension $11/12$ and rate $1/36$, replacing $31/32$ and $1/96$.
* [The mass at four](manuscript/laver-geometry.pdf#page=9) reduces to short counts for a byte and three counts for the exceptional high byte. The upper bound uses two blocks of sixteen bits. The lower bound tracks three thresholds through five blocks. These replace the original interval $(0.52455,0.52970)$ and the intermediate $(0.52844,0.52940)$ by $(0.52851,0.529366)$.
* [Lemma 14](manuscript/laver-geometry.pdf#page=12) handles the opposite quantifier. A finite reset controls only bounded incoming values. The mixed blocks at successive higher cuts keep those values bounded simultaneously with positive probability. The proof now specifies which tests each finite truncation uses. [Theorem 19](manuscript/laver-geometry.pdf#page=13) concerns metric comparisons of isomorphic copies under LT. It uses a noneffective list of total programs.

## From one strand to a pair of colors

The [braid paper](manuscript/braid-dynamics.pdf) distinguishes time to a first zero from time to the axes. Its reduction combines all strands other than the earliest minimum into one ordered product. In particular their product already changes during the selected strand's pass. Waiting until that strand next returns to the front would give an off-by-one risk. The revised proof tracks both times and identifies the exact ceiling involving two-strand survival. Using the two-strand bound to start induction also improves the upper estimate for arbitrary words. The finite examples illustrate where width changes survival even though the number of twists agrees.

## Work still worth doing

Check the source editions and the proofs listed in the [findings](verification/FINDINGS.md). The [inventory](verification/CLAIMS.md) identifies the uses of the numerical evidence. Open problems include linear growth of $-\log_2\omega_k$ for $k\equiv1\bmod4$, the growth exponent of the number of period doublings, and whether the generator pair always attains worst twist time. The latter question is distinct from the reduction to width two. See [Van Name's comparison](https://mathoverflow.net/questions/325058/growth-rate-of-the-critical-points-of-the-fibonacci-terms-t-nx-y-vs-t-n).

## What changed in the Lean proofs

The [supplement](formal/README.md) was added after the paper drafts at `73ed6f6`. In [Classification](formal/Classification.lean), let $N$ be the first return time of the generator cycle. Suppose $d$ is a power of two dividing $N$ with $d<N$. Compare the last $2d$ positions with the standard table of size $2d$. Its nonzero row periods divide $d$, so shifting by $N-2d$ preserves those rows. If $N$ leaves remainder $d$ modulo $2d$, evaluation at the return gives a nonzero idempotent. The row comparison excludes this. Hence $2d$ divides $N$, and iteration forces $N$ to be a power of two. This proves the cyclic identification directly.

For $f=L_a$, the value $f^r(a)$ itself witnesses a strict image drop whenever it is nonzero. Every value in the next image lies in its row. By the strict increase before the last zero, that row omits its own nonzero index. See [drop_iff](formal/Height.lean).

In [Twist](formal/Twist.lean) split a coloring as a left list, a distinguished strand and a right list. Track the color the strand will have on reaching the front, together with the product of the two lists in order. Every pass while the left list is nonempty preserves both entries. The pass at the front updates the pair by two crossings. This accounts for a whole revolution starting anywhere, even when the distinguished strand starts last.

## Removing LT from the square estimate

The proof of [Lemma 6](formal/Square.lean) uses a finite version of the argument in the [source record](verification/SOURCES.md). Write $u=J_{K+2^s-1}(d)$ in the ambient table, with $2^s\mid K$. We want $u\le J_K(s+d)$. If $u<s$, inflation up to the cap suffices. Otherwise project to level $u$. The shifted row now hits the cap at $d$. Restoring the low $s$ digits by the finite restoration theorem shows that row $K$ hits that same cap by $s+d$. Projection reads this as the desired lower bound in the original table.

This argument works even if the original action was saturated. The same restoration result gives the additive entry identity. [Carry](formal/Carry.lean) supplies these finite facts to the repeated-digit construction. Two applications of the transported segment $(0,b,2b)$ give the longer bounds, and [the recurrence](formal/Stopping.lean) now applies at every scale of the paper with its stated arithmetic conditions.

## From bytes to a probability law

Only the count of 48 failed resets enters the convergence proof. In [Seed](formal/Seed.lean), the period at level 8 divides the period at level 16 for the corresponding row. Testing whether the earlier period still gives zero at level 16 therefore suffices. The [certificate checker](formal/RowCert.lean) verifies short prefixes of the rows needed for these queries.

Write $d=12j+4$ at the square scales starting with $d=256$. Squaring replaces $j$ by $12j^2+8j+1$. Choosing $u=2^{-j-1}$ in the recurrence preserves $\alpha_d\le 2^{-j-2}$, leaving room to combine two error terms by spending one binary digit. [FiniteTail](formal/FiniteTail.lean) gives a bound uniform in the last level $m$. At $n=256$ the first comparison with $65536$ costs at most $104/10^9$, and all further comparisons together cost at most $1/10^9$.

For [Haar rows](formal/HaarRows.lean), let $m$ increase to infinity. The event of a change by $m$ increases to the event of any later change. Its probability is bounded by $2^{-\lfloor n/36\rfloor}$, so the complementary event of agreement controls every set of periods at once. The bound tends to zero. The events of settling at individual powers of two therefore exhaust a set of full measure.

## Additions of 20 December

The [new sources](research/fifteen/) are the supplied TeX, scripts, reading guide and transcript. A trailing blank line in the combined script was removed. The three companion PDFs were regenerated from edited TeX. The [audit](verification/DIAGONAL.md) records the use of hzyhhzy's endpoint argument and unresolved dependencies. The geometry paper now uses the stronger constants proved in Lean. Its final finite section presents the greedy scan, interval criterion and runs consequence alongside the original height problem.

For the fourth drop, only three values of the action are needed. With $p=256$ and $g=2^p-3$, the trajectory of valuations starts at $0,1,p$. Its next value is the exact endpoint required in the diagonal argument. This explains why a single new bit can distinguish the third and fourth powers of one translation.

## Follow-up on the probability law and diagonal in 0.3.0

The short count on [page 9 of 0.3.0](https://github.com/cameronfreer/astra-6-3-math/blob/aa4d1fe67566da791d5208bfe0f59fe6be45cf59/laver-dynamics/manuscript/laver-geometry.pdf#page=9) avoids a second, much larger Lean certificate. [FourCount](formal/FourCount.lean) suffices to prove a majority for four. The sharper interval still uses the separate level-20 verification. The [forcing argument](formal/Forcing.lean) pays for each further cut out of a decreasing allowance $2/t$. [Support](formal/Support.lean) passes from a uniform finite bound to the infinite event in G14. The proof of [infinite expectation](formal/Moments.lean) needs only the identity row at each level for the lower bound.

The [three review notes](research/diagonal-review.md) record the checks behind the F19 and F20 edits. The old rank estimate for the width-one case follows directly from the old diagonal. The formal [midpoint argument](formal/Midpoint.lean) isolates the remaining carry problem at a single column. See the [audit](verification/DIAGONAL.md) for the inputs and attribution.

## Shorter proofs of 21 December

A first improvement to the upper bound was to distinguish input zero from positive input in the last block at level 20. Distinguishing the inputs through two works better. The number of successes at input one and at two is the same, and at three the count drops by one. We can therefore condition on the exponent of a whole sixteen-bit word and bound the next sixteen bits without constructing the level-32 table.

The exception is important. When the high byte is all ones, the intermediate exponent can exceed eight. Truncating it to eight can introduce spurious successes. Check column four directly in rows 0 through 255, projecting from level 20. Three successes disappear from input zero to one. The counts at one and four agree, so monotonicity fills the gap. The [prefix checker](formal/Prefix.lean) uses [insertion](formal/Insertion.lean) to avoid expanding many aligned rows. For the lower estimate [FiveSteps](formal/FiveSteps.lean) keeps all three thresholds until the final block. Leaving the intermediate bounds as fractions saves enough to improve the fifth decimal place.

[LimitingLaw](formal/LimitingLaw.lean) gives a finite list for each requested precision. Even the first list has at least $2^{256}$ entries. Its purpose is to certify the approximation guarantee. The much smaller counts above serve the numerical question.

For [G11](manuscript/laver-geometry.pdf#page=10), shift the first residue to zero before taking representatives. The second becomes exactly half a period. This proves the [congruence classification](formal/Congruence.lean). There is also a direct proof of automatic continuity. For an endomorphism followed by projection to level $m$, write $F$ for the composite and $e=2^m$. From $F(-2e)$, right multiplication by $F(1)$ reaches zero within $e$ steps and then follows a row whose period divides $e$. The values after $e$ and $2e$ steps agree. Hence $F(-e)=F(0)=0$, since zero is the only idempotent. Applying $F$ to $L_{-e}(x)$ now shows that $F$ factors through reduction modulo $e$.

## The last carry in 0.5.0

At the final cap every digit that changes under $r\mapsto r+1$ fits entirely below $T$. Thus the endpoint in the old row and strict increase determine the whole required prefix, even for width one. The half-period argument bounds the rank of every nonzero image of the diagonal by $T/p$. At that smaller cap the old halfway entry of $g$ vanishes. This handles the exceptional outer label without the general gap bound.

The exceptional inner digit also admits a shorter argument. At $pw$ its two defining columns in the repetition row $B'$ give $B'*P=x$ and $B'\circ P=U_w$. The identities for the actions follow by composition. A transition at input $j$ can use $J_{B'}(j)$ directly, without computing that input by interpolation. The [audit](verification/DIAGONAL.md) records where this leaves the formal argument.

## Carrying only completed digits in 0.6.0

Fix $u=p^k$. At a level $u<t\le pu$, the prefix of length $2^k$ ends with $g*E_k=U_u$. The successor rule gives $g*2^k=U_u*P$. The existing repetition theorem computes this at $pu$ and projection gives $2^t-2^u$. That one value supplies both the period at $t$ and the rank bound for the next carry. Only at $pu$ do we need to reconstruct the rest of the row. The [proof](formal/BlockEnd.lean) uses its known residue modulo $2^u$ and its position above the halfway entry.

The period at the left endpoint $u$ already handles the exceptional outer label $g$. In the first block only the entries at zero and one need to persist. This gives the diagonal at $p^2$ before the first transition is used. It is why [the final theorem](formal/CapInduction.lean) can start the remaining small-table tests at $s=2$.

## Repetition at a cubic cap in 0.7.0

At a square scale $d$, the first $2^d$ entries of row $2^d-2$ already repeat bits at level $d^3$. For the difficult low digit, choose the first dyadic interval $[b,2b)$ above the low $d$ bits that contains a one. If it is full, insertion at $b$ reduces the rank to the rank below the cut. Otherwise the mixed digit gives a bound at $4b$, or at $d^3$ in the last interval. The [terminal case](formal/CubeTerminal.lean) propagates this gain using the doubling inequality. This uses the finite anchors, crossing lemmas and stretch calculations of hzyhhzy through the pinned build.

Now group the input into $d$ digits of $d$ bits. A carry changes one digit and clears its predecessors. For that digit the prefix calculation applies, and insertion at the larger scale $d^2$ handles the cleared digits. This gives [all $d^2$ input bits](formal/CubeFull.lean). Composition gives the two entries of [the exceptional row](formal/Exceptional.lean) for every width in the diagonal.

## Transport in 0.8.0

To transport a transition through $F_d$ it suffices to compute the action at multiples of $d$. The smaller table has level $pe$, the larger one $dpe$. If a row has rank below $e$ in the smaller table, then the repeated row has rank at most $d(e-1)$. Otherwise transport the witness or the exceptional digit. A separate descent on the transition targets proves the full rank bound.

For the shifted case, write $e=p^r$ and let $b$ be the largest square scale at most $e$. Then $pe\le b^2$ and $b$ divides $e$. In the row $K=2^{e-1}$ fill the bottom $e-b$ bits with ones. The remaining $b$-bit digit has a single one, so the shifted square bound applies. The carry inequality gives $J_K(e)\ge pe$. This bounds the rank of $E_{e-1}$ by two and the rank of the repeated shift row by $2d$. See the [proof of F17](manuscript/laver-fifteen.pdf#page=11) and the [Lean argument](formal/ShiftRank.lean).

## Reducing the short labels in 0.9.0

[The proof of F16](formal/StrictSteps.lean) splits a 256-bit label into sixteen digits. If a mixed digit occurs above the units, F12 and restoration exclude all offsets except 240, and at 240 the remaining low bits must vanish. Insertion transports the width-16 witness in this case. Repetition transports it for a pure label. The units case accounts for the two remaining background estimates in [the audit](verification/DIAGONAL.md#remaining-inputs-in-0100).

In 0.9.0 the small entry left to check independently was $13*3=65534$ at level 257. By [application](formal/Thirteen.lean), $J_{13}(4)=J_{65534}(16)=256$ and $J_{14}(16)=256$. These hits suffice for the valuation-four step of [the jump proof](formal/LongRank.lean) and the edge from 4 to 16. Once proved independently, this entry would give the unshifted bounds (12) and (13) without any further table inputs.

## Closing the two small products in 0.10.0

The [appendix](manuscript/laver-fifteen.pdf#page=18) bounds the ranks of all lifts of a residue at level 257. Grouping rows this way lets the proof use just the low 16 bits of a product when transporting a bound. The eight starting bounds cost one extra action input each. The 586 subsequent applications cost none. This proves the entry for row 13 without relying on the scan at $T$. The [descent to row one](formal/SmallProduct.lean) removes a second computation from the assumptions of F16.

Since $J_{13}(1)=4$ and $J_{13}(4)=256$, applying row 13 to the triple $(1,4,16)$ gives $(4,256,J_{13}(16))$. Thus (13) gives $J_{13}(16)=T$. This removes the separate rank hypothesis on row 13.

The [six remaining inputs](verification/DIAGONAL.md#remaining-inputs-in-0100) separate the level-256 transition table from the calculations at $T$. A [level-16 calculation](verification/DIAGONAL.md#a-smaller-test-for-the-transition-candidates) narrows that table to thirteen candidates. The next finite target is to verify the reduction and the thirteen witnesses in Lean.
