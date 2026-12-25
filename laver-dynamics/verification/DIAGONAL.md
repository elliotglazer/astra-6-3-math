# Companion papers and audit boundaries

The letters A, T and F refer respectively to [Indecomposable generators](../manuscript/laver-atoms.pdf), [Dyadic twins](../manuscript/laver-twins.pdf) and [Column fifteen](../manuscript/laver-fifteen.pdf). The [supplied notes, scripts and transcript](../research/fifteen/) are preserved separately. These are proposed proofs under author review.

## What comes from hzyhhzy

The critical index $2^{2048}$ and the associated row-11 computation are due to [hzyhhzy](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543/exact-values/j11-gamma3). Read the [proof](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/exact-values/j11-gamma3/proof.md) alongside A §3 and F §§5–8. A uses the crossing and growth arguments of Appendices A, B and E. F adapts the diagonal and carry analysis, including Appendix D. F §1 records the earlier Drápal announcement. No priority claim is made for the index or diagonal.

The upstream theorem [finite_table_reading_of_I3](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/exact-values/j11-gamma3/lean/RankSteelEndpoint.lean) takes I3 as an explicit hypothesis. Its input cannot be discarded on the strength of an axiom report. The proposed contribution in F is a route using finite tables alone. In particular our existing adaptation of the shifted comparison for G6 does **not** discharge all hypotheses in the upstream endpoint proof. No copy of that formalization is included.

## How to check the arguments

| Claims | Inputs and audit |
| --- | --- |
| A1–5, G20–21 | A row label is one less than its generator. The scan maximizes the valuation over all positive covering rows, not the numerical row name. An earlier witness of maximal label must contain the preceding entry. The scan and run implication are [checked in Lean](../formal/Intervals.lean). The density theorem additionally uses Hu's insertion formula. |
| T1–11 | Check the descent to the least witness, the special last digit in the repeated rows and the guards on interpolation. The two small scales use the supplied script. The alternative check compares two algorithms at 256. It does not exhaust the whole table. |
| T12–16, G22 | The count of runs follows from interpolation and crossing. A pair starting at even $w>0$ would send arguments 1 and 2 to $w,w+1$, contradicting T3 at $w$. This part does not use the numerical twin verification. |
| A6–20 | The shifted estimate excludes digit $2^{256}-2$. The eight exceptional rows are obtained by narrowing the list and tracking their products. The scan may admit a new atom even if that label itself does not grow. The separate atom script tests the classification directly at levels 2 through 16. |
| F1–4, F6–9 | The one-point criterion includes an endpoint test. The geometric data alone are weaker. At cap $2^{64}$ the shorter column-15 route uses the two square comparisons and the valuation-256 endpoint. The longer diagonal computation has a separate dependency on the transitions in §§7–8. |
| F16–20, G23 | At level $T=2^{2048}$ the truncated equality $J_g(256)=T$ gives only a lower bound. F19 needs the same equality at $T+1$. [G23 in Lean](../formal/NextBit.lean) takes that single equality as input for the cutoff and both rows of image sizes. F20 further distinguishes the two lifts of $g$. Generator 12 uses row 11. It is a different calculation from the fourth drop for row $g=2^{256}-3$. |
| F21–25 | For the three proposed sets, count the row-$P$ box symbolically. The other two sets have 240 and 252 members, intersection 2, overlaps 12 and 2 with the box, and triple intersection 1. This gives $2^{32}-65536+477$ growth levels. The localization for all labels stops at the strict bound $2^{64}$. |

The [small independent checks](extra.py) use direct row recursion to test the greedy scan, the earlier crossing and the sizes under iteration through level 10. The example with $p=2$ crosses at level 5. The numerical scripts check selected inputs and consequences of the digit formulas. They do not construct $A_T$ or establish the induction at arbitrary caps. At the 0.2.0 handoff the main outstanding checks were A6 with shifts, F18 with arbitrary high bits, F19 at the midpoint, F20's backward transport of products and the localization in F §10.

## Targeted review in 0.3.0

The [working notes](../research/diagonal-review.md) examine F18–20 against the earlier TeX. These are local author checks. We found no gap given the indicated finite inputs.

* **F18.** The full old prefix is needed. A product known modulo $2^t$ suffices only when the argument bounds both lifts. For the exceptional transition the hit at $p$ must be visible below its cap before repetition. The estimate at $T$ is never applied as a long bound at $T+1$.
* **F19.** In the width-one case the rank bound follows by applying left distributivity to the old diagonal at $p-1$. For the last safe column $2^{255}$ the lift matters. [Midpoint](../formal/Midpoint.lean) proves that preserving its old value is equivalent to the next bit under the old entry hypothesis. Given this preservation and the old period, it derives the midpoint at column $2^{256}$ and the full doubled row. At that stage the old diagonal and preservation remained on paper. G23 separately deduces the drop profile from the next bit.
* **F20.** At the width-four endpoint the transition ending at 14 needs the strengthened bound 256. The paper now expands the last reduction by the rank bound for row 13. No Lean proof of backward transport is included.

The detailed checks still needed include the shifted A6 estimate, the F16–17 transition inputs to F18 and localization in F §10. The separate long replay in K4 tests the supplied finite computations. Its transcript does not establish these universal statements.

## Bibliographic limits

The supplied T note cites a longer geometry manuscript whose section and theorem numbers do not match the geometry paper here. The edited version includes the ordinary digit calculation with its proof and omits the aside on entropy. The cited working note on returns was unavailable. Its provenance is recorded for the question and crossing argument. T3 gives the crossing proof explicitly. Independent checks of the source editions and all proof dependencies remain open.

## Insertion in 0.4.0

[Insertion](../formal/Insertion.lean) now proves the finite identities used in T §2 under their stated hypotheses. The full block statement adds the remaining distance to the endpoint and reduces modulo $2^m$ to handle a zero endpoint without natural-number underflow. This also supplies the aligned-row shortcut in the probability certificate. The pending A6 and F16–17 checks have wider scope.

## From the old diagonal to the fourth drop in 0.5.0

[Proposition 19](../manuscript/laver-fifteen.pdf#page=13) and [Corollary 23](../manuscript/laver-geometry.pdf#page=15) are linked by `diagonal_and_drops` in [Diagonal](../formal/Diagonal.lean). Write $p=256$, $T=p^p$, $P=2^p-2$, $g=P-1$ and $U_w=2^w-2$. These were the three hypotheses in 0.5.0. The next section records the reduction to two in 0.6.0.

| Input | Content | Location in the paper |
| --- | --- | --- |
| [Old](../formal/F19.lean) | At $T$, $g*j=\Pi(j)$ for $0\le j<2^p$. The old period is deduced. | The induction in F §8 up to and including the old cap. |
| [First](../formal/Diagonal.lean) | For $1\le i<P$, $i*2^p=0$ at $T$. If the period is $2^p$ and $i\ne g$, a strict transition with $z<P$ exists. | The unshifted part of (12) and [F16](../manuscript/laver-fifteen.pdf#page=9). |
| [Second](../formal/Diagonal.lean) | For $w=p^s$, $1\le s<p$, each $1\le x\le U_w$ at level $pw$ has rank below $w$, a transition to a larger label at most $U_w$, or a row $B'$ with $B'*P=x$ and $B'\circ P=U_w$. | [F17](../manuscript/laver-fifteen.pdf#page=10) and the two exceptional entries of F18. For the exception take $B'=U_{w/p}$ using repetition on $p^2$ source bits. |

The last condition on $B'$ specifies its column $P+1$. The composition identity gives $J_{B'}(p)=w$ because $J_P(1)=p$. Thus the exceptional step needs no interpolation hypothesis. In 0.5.0 the repetition proof covered $p$ source bits. The extension to $p^2$ bits is recorded below.

The proof checks the instance of F18 needed at the last cap. In that instance all nonzero diagonal images have rank at most $T/p$ by [old_rank](../formal/Aligned.lean), including the width-one case. The induction at earlier caps was added in 0.6.0. The formal conclusions concern $g$. The backward propagation to row 11 in F20 is separate.

## Constructing the diagonal in 0.6.0

The theorem `diagonal_256` in [CapInduction](../formal/CapInduction.lean) now proves `Old` and `Embeds` as well as the doubled row, next bit and both conclusions of G23. It has two remaining mathematical hypotheses.

| Input | Required alternatives | Source of the proposed argument |
| --- | --- | --- |
| [Short](../formal/Diagonal.lean) | For each $1\le i<g$ at $T$, either $i*2^{p-1}=0$ or there are $1\le b\le P$, $\beta<p$ and $i<z<P$ with $J_b(\beta)=p\le J_i(\beta)$ and $i*b=z$. | The unshifted bound (12) with [F16](../manuscript/laver-fifteen.pdf#page=9) suffices. The new statement imposes no rank bound on $g$. |
| [Higher](../formal/CapInduction.lean) | For $w=p^s$, $2\le s<p$, each $1\le x\le U_w$ at $pw$ has rank below $w$, a transition to a larger label at most $U_w$, or the two adjacent entries of `SmallSteps` above. | [F17](../manuscript/laver-fifteen.pdf#page=10) and the exceptional entries from repetition on $p^2$ bits. |

[BlockEnd](../formal/BlockEnd.lean) uses the already proved repetition on $p$ bits to compute the next entry by recursion. In particular the first two blocks are available before using any transition assumption. The proof of `base_steps` uses them for $g$ at $p^2$, projects `Short` for smaller labels and uses the identity row for $P$. This discharges $s=1$ without invoking the diagonal at $T$.

At each later step, `Short.project_to` projects the strict witnesses to the working cap. For $u=p^k$ the period at $u$ divides $2^{p-1}$ whenever $k<p$. Its projection therefore handles $g$ in the first descent. The rank bound needed for the other diagonal images follows from the halfway entry at the current cap. This proves just the cases of F18 used by the construction, including the final passage to $T+1$. Full F18 for arbitrary high bits and the separate argument for row 11 in F20 remain outside this theorem.

## Exceptional columns in 0.7.0

[Equation (18)](../manuscript/laver-fifteen.pdf#page=10) is now proved in [WideScale](../formal/WideScale.lean) as `wide_square`. For any $a=p^r$, repeating each of $p^2$ source bits $a$ times gives the entry of row $U_a$ at level $ap^2$. The Lean statement quantifies over every representative below $2^{p^2}$. The theorem `wide_embedding` in [Exceptional](../formal/Exceptional.lean) also proves the period is exactly $2^{p^2}$ and the map is an injective shelf homomorphism. The proof uses [the cubic part of T6](../formal/CubeFull.lean). T6 also describes higher lifts at the fourth power. Those lifts are outside this proof.

At $w=pa$ the cap $ap^2$ equals $pw$. Applying repetition to $P$ and $P+1$ gives $2^w-2^a=X_w$ and $2^w-1$ respectively. Consequently $U_a\circ P=U_w$. These are unconditional checks in [Exceptional](../formal/Exceptional.lean). At the other endpoint $J_{U_w}(p)=pw$ after projection. Thus $R_{pw}(U_w)\le p<w$ when $s\ge2$.

The combined theorem `diagonal_of_regular` has exactly two remaining inputs.

* `Short` is unchanged. At $T$ and $1\le i<g$ it requires rank below $p$ or a strict transition.
* `Regular` concerns $w=p^s$, $2\le s<p$, and $1\le x<U_w$ with $x\ne X_w$. At $pw$ it requires rank below $w$ or witnesses $b,\beta,z$ with $x<z\le U_w$, $x*b=z$ and $J_b(\beta)=w\le J_x(\beta)$. The proof supplies the two excluded labels before invoking `diagonal_256`.

At this stage the transport of transitions through pure labels remained open. The next section records the proof.

## One remaining hypothesis in 0.8.0

The 0.8.0 [combined theorem](../formal/Transitions.lean) is `diagonal_of_short`. Its only hypothesis is [`Short T 256`](../formal/Diagonal.lean). For each $1\le i<g=2^{256}-3$, at $T=2^{2048}$, prove either

* $i*2^{255}=0$, or
* there exist $1\le b\le P$, $\beta<256$ and $i<z<P$ with $J_b(\beta)=256\le J_i(\beta)$ and $i*b=z$.

[Equation (12)](../manuscript/laver-fifteen.pdf#page=6) and [Lemma 16](../manuscript/laver-fifteen.pdf#page=9) give the proposed route. The rank estimate is needed only for unshifted labels. The target $g$ has no test. This is a family of open finite assertions. The axiom audit checks the deductions from it.

[Theorem `f17`](../formal/Transitions.lean) uses just `Short (2^23) 256`. It proves the full statement of [Lemma 17](../manuscript/laver-fifteen.pdf#page=10) for every positive $s$. At $w=p^s$ and $1\le x\le U_w$ it proves that the period divides $2^w$. At equality it gives $x=X_w$ or a transition with all bounds of (17). In particular, [`Transition`](../formal/Transition.lean) requires $1\le b\le U_w$ and $\beta<w$ in addition to the conditions in `Regular`.

The reduction to $2^{23}=p^3/2$ is specific to F17. For $x<P$, the rank bound at the half level starts from $g$, whose rank at $p^2$ is two. Seven doublings give rank at most $p$. Descending on the strict targets $z<P$ keeps this bound. A final doubling gives rank at most $2p<p^2$. This argument does not supply the witnesses at $T$ used in F18. Proving those, the separate backward calculation for row 11 in F20 and the localization in §10 remain open in Lean.

## Remaining inputs in 0.10.0

[StrictSteps](../formal/StrictSteps.lean) proves `f16` and `DigitInputs.short` at every cap $257\le t\le T$. Its theorem `diagonal_of_digits` specializes to $T=2^{2048}$ and proves the conclusions of `diagonal_of_short`. The [statement in the paper](../manuscript/laver-fifteen.pdf#page=13) uses $q=16$, $p=256$, $W=65534$, $c=65520$ and $M=2^{256}$. The six fields below are open hypotheses. For the last five, all products and ranks are at level $T$.

| Field of `DigitInputs` | Required assertion |
| --- | --- |
| `steps` | At level 256, for $1\le y<W$, the rank is at most 15 or there is a [transition](../formal/SmallStep.lean) at width 16. Both the column and the target are at most $W$. |
| `carry` | $14*14=c$. |
| `next` | $c*14=W$. |
| `scan` | $R_T(i)<256$ for $1\le i<W$ outside $12,13,14,c$. The row-13 case follows independently from `rank_thirteen`. |
| `bottom` | $R_T(F_{16}(y)+i)\le16$ for positive even $y\le65532$ and $1\le i\le W$. |
| `full` | $R_T(M-65536+i)\le16$ for $1\le i<c$. The strict upper endpoint matters. |

The [bottom-digit lemma](../manuscript/laver-fifteen.pdf#page=7) covers the last two fields. For `bottom`, the upper fifteen digits contain at least one full digit and at least one zero digit. The proof needs only these repeated backgrounds. For `full`, all fifteen digits are full. Recursion gives the entry at column $c$ using ranks only through $c-1$.

[LongRank](../formal/LongRank.lean) uses the finite exponential growth estimate in hzyhhzy’s [EndpointGrowth](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/exact-values/j11-gamma3/lean/EndpointGrowth.lean). Its sole table input for the unshifted (12) and (13) is $13*3=W$ at level 257. [Certified](../formal/Certified.lean) proves this product independently. In particular the rank and jump bounds are available when proving the two carries at $T$.

The [appendix](../manuscript/laver-fifteen.pdf#page=18) works at level 257. [CarryEdge](../formal/CarryEdge.lean) transports a rank bound for an entire residue class modulo $2^{16}$ by left distributivity. At the eight starting rows the square bound only guarantees a hit at or above 256. Increasing the input by one reaches 257. [CarryCheck](../formal/CarryCheck.lean) checks that every subsequent application uses an earlier bound and that all 195 pairs in [FourCarry](../formal/FourCarry.lean) are covered. The resulting products are at level 257. Lifting them to $T$ is still open.

The stronger bound $R_T(13)\le16$ used in F15 follows by applying (13) to $13*14$. The valuation and the next hit suffice, even though we do not yet know the label of this product in Lean. [SmallProduct](../formal/SmallProduct.lean) uses $J_{13}(4)=256$ to prove $1*2=12$ at level 256. In particular the product is independent of the transition test at that same level.

[LastMixed](../formal/LastMixed.lean) proves F12 with the certified product and uses restoration to leave only offset 240 with zero lower remainder. [LastInterval](../formal/LastInterval.lean) bounds the twelve interior rows by rank four. The [witnesses of F16](../manuscript/laver-fifteen.pdf#page=10) now follow without assuming any transition at width 256. The backward calculation for row 11 and the localization argument in §10 remain separate.

## A smaller test for the transition candidates

The numerical [filter](transition_scan.py) uses only the table at level 16. Set $U(y)=16$ for $1\le y\le65534$. This bounds the rank at level 256 of every lift of $y$ by the square estimate. Work downwards in $y$. For $w\in\{1,2,3,14,15,255\}$ let $z=y*w$ at level 16. Use the first rule of the [appendix](../manuscript/laver-fifteen.pdf#page=18) at cap 256 whenever $y<z\le65534$. A value $j=J_w(i)<16$ is exact at that cap. If $J_y(i)\ge U(z)$ at level 16, then $U(y)$ may be reduced to $j$ whenever this improves it.

Of the 65,533 labels in the range of `steps`, only the thirteen listed in F13 retain the bound 16. This one-sided calculation does not require equality of the computed bounds with the true ranks. The remaining products $y*w=z$ must hold as integer entries at level 256. The long replay checks those entries numerically. Both the filter and the transition witnesses still need Lean proofs.
