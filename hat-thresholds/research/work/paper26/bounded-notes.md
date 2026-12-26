# Proof inventory for the bounded-run section

The manuscript component is [bounded.tex](bounded.tex). The comparison source is [Bounded-hat-runs.tex](../Bounded-hat-runs.tex). Its substantive argument occupies lines 92–600. The manuscript treats arbitrary guess length directly, so it needs only one construction of the two sides.

## Statements and dependencies

| Manuscript label | Content | Dependencies |
| --- | --- | --- |
| `bd:section` | The score dichotomy and bounded runs | Binary stacks indexed by the natural numbers |
| `bd:dichotomy` | Either every finite mean is at most the independent benchmark on some deal, with exact floor values, or all fixed lengths have bounded loss from half | The list construction, doubling, the transfer proposition, and the elementary score bounds |
| `bd:lists` | Definition of $\mathcal C(p,h)$ with a polylogarithmic length bound | No external result |
| `bd:witness` | A strict finite mean gain at any $k\ge2$ implies $\mathcal C(p,2)$ | The first bound in `est:tails` |
| `bd:doubling` | $\mathcal C(P,a)$ and $\mathcal C(p,2)$ imply $\mathcal C(pP,2a)$ | Fixed partition of $\omega$ into infinite parts |
| `bd:ordinary` | A side has ordinary strategies with bounded mean loss for every fixed input | The third bound in `est:tails`, the parity test and $\mathcal C(p,h)$ |
| `bd:transfer` | $G_h(4m)\ge2m-2pc$ for every sufficiently large $m$ | The ordinary list and a second partition, with size test `bd:size` and net transfer inequality `bd:receipts` |
| `bd:runs` | Each fixed $h$ has bounded runs of least thresholds, including $h=1$ | The dichotomy, minimality of $M_h(w)$ and complementary averaging |

The only cross-file references are the two uses of the concentration lemma in [estimates.tex](estimates.tex). All new labels start with `bd:`. The component uses the requested theorem environments, the standard AMS packages, numbered lists via enumitem and the expectation macro. It introduces no global macros or counter changes. It uses the paper's notation $G_h(n)$ and $M_h(w)$. Here $h$ is the desired final guess length, $k$ is the length in the original witness, and $p$ is local to each step. In particular the number of boxes after doubling need not equal the original witness team size.

## Changes from the source

* The statement puts the quantifier over **all finite lists** into alternative (i). This makes the trigger for alternative (ii) the literal logical negation of that clause. The floor formula follows by using one-entry lists and the elementary lower bound. A growth rate of one half excludes (i) already at $h=2$.
* The list lemma combines source lines 185–232 and 523–535. Testing frequencies at one color as well as at $k$ distinct colors gives the explicit constant $\gamma=\eta/((1-2^{1-k})\binom k2)$. This specializes to $2\eta$ at $k=2$ and improves the coarser constant used for general $k$ in the source.
* Doubling and trimming, source lines 537–575, precede the parity test. One test treats the comparisons between the first position and every other position of an $h$-set, combining lines 234–282 and 577–592.
* In the assignment argument, source lines 286–300, it suffices to control sets of exactly $U$ pairs. If at least $U$ pairs had too few good trials, a set of $U$ of them would already witness failure. This permits $U=\lceil8p\log(16p)\rceil$ and $T=\lceil U\log_2(2m)\rceil$.
* The ordinary index space has order $N$ equal to the least power of two at least $TL$. The source uses the larger product $2TpL$. The second condition $N\ge 2pL$ follows from $T\ge U\ge 2p$.
* Lines 333–509 are combined into one proposition. Its ideal change is defined for each reserved role separately, including the roles of mistaken pairs. This allows direct summation without assuming a pair knows whether it has made a mistake.
* The run argument comes last. It uses only $G_h(n-1)\le w-1$ and $G_h(n+r)\ge w+r$ in alternative (ii). This avoids an additional choice of witness from a run. The elementary case $h=1$ is included explicitly.

## Checks, objections and resolutions

### Quantifiers and probability

1. **Could the positive excess shrink to zero along a sequence of deals?** For a list of length $b$ on $p$ players the possible mean scores are among $0,1/b,\ldots,p$. A strict gain everywhere has a common excess $\eta>0$. Even for fixed real weights of finite support there are finitely many possible score vectors. If a weighted version is needed, approximate the weights in $\ell^1$ to within $\eta/(2p)$ by rational probability weights, then repeat entries.
2. **Is there an implicit probability law on strategies or infinite stacks?** All concentration estimates concern finite random maps or assignments, fixed by the existence proof before play. Once colorings are given, the averaging over maps and witness entries is finite. The resulting lists are deterministic. Nothing in the proof integrates an arbitrary stack function against a probability measure.
3. **Does the selected word depend on the map whose frequency is being bounded?** The witness strategy is played on the mapped stacks. Its rule at one box sees only the other mapped stacks. Conditioning on the witness and the other maps therefore fixes both positions and predicted bits. Conditional on all maps one can instead average over the witness entry and invoke the guarantee. These are two computations of the same finite mean.
4. **Are enough maps available when $q<k$?** Yes. There are no $k$-tuples of distinct colors in that case. The one-color frequencies still suffice. The union bound for all $q\ge2$ is at most $(2q+(2q)^k)\exp(-2D\epsilon^2)\le2e^{-2}<1$. Maps may repeat. A color repetition can impose mutually inconsistent bits, which only decreases the hit probability.
5. **Does the list count normalize correctly?** With $Z$ counting boxes with a repetition, the excess inequality gives $(1/2-2^{-k})\mathbb E Z\ge\eta/2$. A repetition contributes at least one good pair among the $\binom k2$ pairs. There are $bD^p$ joint choices and list length $bD^p\binom k2$ per box. The guarantee is on the total across boxes, without an extra factor $p$ in the denominator.

### Doubling and the parity test

6. **Can a box see the new color of its own group?** It never uses that color. The outer list at a group depends only on the new colorings of other groups. The individual sets to unite are determined by the other boxes of the same group. The success symbols and shared colors used to form the new coloring are only needed by other groups.
7. **Can matching words agree only at failure symbols?** At each index every group has at least $\gamma_1L_1$ success coordinates. Equal words have the same successes and the same colors there. The disjointness of the two parts makes each union have exactly $2a$ positions. Trimming cannot destroy a successful entry. Starting at $p_0$ boxes, $j$ doublings suffice when $2^{j+1}\ge h$, using $p_0^{j+1}$ boxes. Since $\log q'=PL_1\log(q+1)$, the length remains polynomial in $1+\log q$ for every fixed $h$.
8. **Does testing use either partner's hidden stack?** The list at the box depends only on other boxes. Each omitted sum excludes the whole pair. Its missing term is either zero or $a_i$, so the test membership in $\{0,a_i\}$ is invariant under putting it back. Any nonzero discrepancy $s_j$ singles out at most one possible accepting pair. No linear independence of the $a_i$ is needed. Distinct nonzero vectors suffice.
9. **Does one target correctly predict all $h$ bits?** On a good trial the recovered coefficient at $j$ is exactly $d_i(t_0)+d_i(t_j)$. Adding the same target to these coefficients gives the true difference vector precisely when the first difference equals the target. Opposite targets score one in total. Equal targets score zero or two. Every position belongs to the chosen $h$-set, whose entries are distinct. Trials may reuse positions since each player makes only one final announcement.

### Ordinary loss

10. **Could good trials all land in empty boxes?** For any fixed set of $U$ pairs and any assignment satisfying the spreading condition for that set, each box contains at least $U/(2p)>0$ of its pairs. In that assignment at least $(U/(2p))\gamma L$ good trials are counted within the set. Assignments without this property can simply contribute zero to the lower bound.
11. **Is the simultaneous assignment bound strong enough?** The count in a particular box is binomial with mean $U/p$. Using $\delta=1/2$ in the third estimate of the appendix bounds the probability of any failure in one assignment by $p\exp(-U/(8p))\le1/16$. Independence across assignments and a union bound over subcollections of size at least $T/2$ give $2^T(1/16)^{T/2}=2^{-T}$. Finally $m^U 2^{-T}\le2^{-U}<1$. This works for odd $T$ as well. The same fixed assignments work on every deal.
12. **Can modulo selection bias a bad trial too much?** A retained trial occurs at most $\lceil N/\ell\rceil\le2N/\ell$ times, because $N\ge TL\ge\ell$. At a pair with $g_i\ge\gamma/(4p)$ the list is nonempty, and the loss fraction is at most $2f_i/(g_i+f_i)$. There are fewer than $U$ other pairs. Since $\sum_i f_i\le p$, the full mean loss is at most $U+8p^2/\gamma$. The decision to retain a trial and the length $\ell$ use only outside stacks. The indicator $D_i(v)$ may require the full side and is used only in analysis and by the opposite side.

### Transfers

13. **Is there room to perform transfers whose own index space grows with $m$?** Choose the palette by $q=2^{\lceil\log_2(m+1)\rceil}\le2(m+1)$. Then $L$ is polynomial in $1+\log m$, $T=O_p(\log m)$ and $N<2TL$. Consequently $pcN^2(N-1)=o(m)$ with all witness-dependent constants fixed. There is an $m_0$ for which every larger $m$ works, even though the choice of $N$ jumps.
14. **Why are mistaken pairs rare on average?** Each first good entry is accepted. A mistaken pair must have accepted a bad entry, including a false acceptance in a losing box. Every bad entry can account for at most one pair, so the number of mistakes per side is at most $pL$. Their identities are fixed before any external index is supplied. A reserved pair is enabled at only one index. The extra charge has mean at most $2pL/N\le1$.
15. **Do the two sides need to coordinate sequentially?** The transfer partition and roles are fixed in advance. A side's index is the sum for its first winning box. Its ordinary table uses all hypothetical ordinary plays, and its augmented table uses only that table and the mistakes on the same side. All of these are determined from that side's stacks alone. Thus the opposite side knows both the index and the full table before any player predicts. In particular $P$ uses $u_Q$ and the plan for $F_Q$, while the compensating term is evaluated at $u_P$. It never needs to read $u_P$.
16. **Why is capacity $c$ sufficient on each ordered pair of indices?** A donor $s$ supplies at most $c-F(s)\le c$ in total. The mean bound guarantees total demand at most total supply. Assigning units greedily in a fixed order therefore yields a plan with multiplicity at most $c$ on each arc. Each box has an assigned pair for every external index, ordered arc and copy number.
17. **What if an actor mistakes a transfer trial or switches in a losing box?** For a correct trial in a winning box, $u_B=y_i+d_i(t_0)(s+t)$. Adding $s+t$ interchanges $s$ and $t$, hence the local test is equivalent to $u_B\in\{s,t\}$. Choosing the unique bit sending $y_i$ to $t$ gives the two points at $t$ and zero at $s$. All other correct cases retain ordinary play. An enabled mistaken pair can lose at most two relative to the requested lower bound $1-D_i(v)+\Delta_i\le2$. This covers both a missed gain and a spurious change. A mistaken pair without an enabled assignment cannot switch.
18. **Do several winning boxes or identical indices cause double counting?** Every winning box has its own disjoint set of pairs for the whole plan. Its ideal total is $g_Q(u_B)$ even if two boxes have equal indices. The first winning box supplies at least $F_Q(u_P)-c$ and every other winner at least $-c$, by nonnegativity. The two inequalities for the opposite sides therefore cancel their loss tables pointwise, without an averaging assumption on the realized indices.

### Final quantifiers

For $n=4m+j$ with $0\le j\le3$ and $m\ge m_0$, the deficiency from $n/2$ is at most $2pc+j/2$. For $m<m_0$ the trivial score suffices with $C_h\ge2m_0$. At a run of least thresholds, $n\ge2w\ge2$, so $G_h(n-1)$ is defined. The start gives $n-2w\le2C_h-1$ and the end gives $R\le n-2w$. The bound applies to the number of unit steps in the run. The number of thresholds in that run is $R+1$. The constant is fixed once a witness and target length are fixed in a model. This argument claims no bound uniform over models with different witnesses.

## Finite verification

The independent finite checks in [Check-bounded-hat-runs.js](../Check-bounded-hat-runs.js) ran successfully on 4,672 parity cases for lengths two to four, 495 small deficit tables, and 2,000 combined synthetic trials. The combined trials included 121 spurious switches and 38 missed gains. The script tests the unchanged parity and transfer calculations. It does not test the infinite witness, prove the random assignment lemma or replace the quantifier arguments above. The changed assignment parameters are checked directly in items 10–13.

I also checked two complete finite ranges independently.

* For $V=\mathbb F_2^3$ and $2\le h\le6$, enumerate all ordered distinct $s,t\in V$, indices $u\in V$, and difference words $d\in 2^h$. Set $b=s+t$ and $y=u+d_0b$. Verify $y\in\{s,t\}$ exactly when $u\in\{s,t\}$. When the test holds, set $\xi=\mathbf 1_{\{y=s\}}$ and check $y+\xi b=t$. Then $2\mathbf 1_{\{\forall j\ (\xi+d_0+d_j=d_j)\}}=1+\mathbf 1_{\{u=t\}}-\mathbf 1_{\{u=s\}}$. All 55,552 cases passed.
* For $(N,c)=(4,2),(8,1)$ enumerate all nonnegative integer vectors of length $N$ with sum at most $Nc$. For each vector send the requested units to successive deficit indices using the least available donor at each step. Check the arc bounds and the net receipts at every $u$. The two ranges comprise 495 and 12,870 vectors, respectively. All 104,940 combinations of a vector and an index passed.

The section's environment nesting, delimiters, ten distinct labels, internal references and two references to the estimates appendix also passed static checks. Final typesetting is handled in the combined manuscript.
