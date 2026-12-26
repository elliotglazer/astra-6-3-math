# Referee report on §3, the score dichotomy and bounded runs

I checked lines 518–942 of [Score thresholds for hat guessing on countable stacks](v0/hat-thresholds.tex), version 1.0.0 of December 26, 2026. The SHA-256 of the reviewed source is `F7701E9C76AE8D0BD2698001069D71CD95239D5BC8940A6DDBAA9B61BD220022`. The review uses the game definition at lines 80–99, the elementary bounds at 156–170 and the two concentration statements at 9043–9068. It concerns only the proof in §3 (`bd:section`), including the deduction of `main:bound`.

## Assessment

I find the dichotomy and the bound on runs proved. In particular the construction gives a deterministic simultaneous strategy at every fixed guess length once a finite average beats the fair score at one length. The constants are uniform in team size after the witness and the desired length have been fixed. They need not be uniform in the witness.

The principal point worth making explicit is that a pair's **eligibility for a transfer is fixed before looking at the transfer plan**. Otherwise the loss tables could appear to depend on one another. I give a precise formulation below. I found no need to weaken the theorem or increase any constant. The last section gives an optional way to reduce the number of pairs required by the transfer construction.

## From a score witness to monochromatic entries

### Finite averaging at lines 555–613, `bd:lists` and `bd:witness`

A list of length \(b\) has score in \(\{0,1/b,\ldots,p\}\), so a strict improvement on every deal gives a uniform gain. One can even take \(\eta=1/(b2^k)\). In a random map to bits, the indicator of a specified bit at one color has mean \(1/2\). The indicator of a specified word on a tuple of distinct colors has mean \(2^{-k}\). Each test uses \(D\) independent maps. The one-sided tail bound at \(D\epsilon\), followed by the union bound, gives
\[
 \bigl(2q+(2q)^k\bigr)e^{-2D\epsilon^2}
 \le \bigl(1+(2q)^{1-k}\bigr)e^{-2}<1.
\]
For \(q<k\) the distinct-tuple tests are empty. This causes no difficulty.

At a fixed box, conditioning on the joint strategy index and all **other** maps leaves the positions, predicted bits and collision indicator fixed. The original coloring at that box was fixed before the averaging. Its map is still uniform in the chosen list. If the positions have a color collision, the first bit test bounds the probability of full success even when predictions at repeated colors disagree. Conversely fixing all maps gives a binary deal to which the witness applies. These two finite averages give
\[
 (1/2-2^{-k})\,\mathbb E Z \ge \eta-p\epsilon=\eta/2.
\]
The sign and factor of two in the stated \(\gamma\) are correct. Listing all pairs for all joint choices costs \(bD^p\binom{k}{2}\) entries **per box**. The monochromatic count is a sum over boxes, so no extra factor \(p\) divides the guarantee. A box can enumerate even its own map index as a dummy index because its selected positions use only the other maps and colorings. Repeated entries are allowed.

Only the finite random choices have been averaged. This step works for arbitrary strategies on infinite stacks. As a boundary check, a one-player strict witness is impossible. All the finitely many one-player predictions are fixed, and fair averaging on the finite union of their positions gives the fair mean.

### Doubling at lines 615–650, `bd:doubling`

The new index coloring of a group contains information a member of that group may lack. This is safe. The second rule needs only the index colorings of the **other groups** to return the assigned pairs. Within a selected pair of parts the first rule needs only the other boxes of the member's own group to return the two sets. The member never needs to decide whether either set is monochromatic. Disjoint parts give exactly \(2a\) distinct positions. On a pair with equal index colors, at least \(\gamma_1L_1\) coordinates carry matching ordinary colors by the guarantee on the first part. Agreement at coordinates marked by the special symbol contributes nothing.

For an explicit growth check, take \(L_i(z)\le A_i(1+\log z)^{B_i}\) for the two input rules. Then
\[
 1+\log q'\le (1+PA_1)(1+\log q)^{1+B_1},\qquad
 L_1(q)L_2(q')\le A_1 A_2(1+PA_1)^{B_2}
 (1+\log q)^{B_1+(1+B_1)B_2}.
\]
Starting with \(p_0\) boxes for pairs of positions, one may take \(p_0^j\) boxes for \(2^j\) positions. Taking \(j=\lceil\log_2 h\rceil\) and retaining the first \(h\) positions proves the required statement with parameters fixed before the team size varies.

## Ordinary play at lines 652–755, `bd:ordinary`

For \(m\ge1\) the palette for testing entries consists of \(q=2^r\) binary vectors, with \(m+1\le q<2(m+1)\). There are enough distinct nonzero \(a_i\), including when \(m+1\) is a power of two. Empty boxes have constant coloring, which is permitted. For the assignment argument one should fix a single rule of length \(L(q)\) for use on all assignments and on both sides, as at lines 667–670.

For each \(j\), the omitted summand in \(s_{j,-i}\) belongs to the subgroup \(\{0,a_i\}\). Adding that summand preserves membership. Thus the visible test accepts every good entry. Any nonzero \(s_j\) forces \(a_i=s_j\) at an accepting pair, which bounds acceptance of a bad entry by one pair per box. Both partners compute the same coefficients. Their own entire pair has been removed from the test.

On a good entry, correctness at position \(t_j\) is equivalent to
\[
 d_i(t_j)=\xi+\beta_{i,j}
          =\xi+d_i(t_0)+d_i(t_j),
\]
so one target bit describes the full success event. In fact an accepted bad entry gives no full successes. Correctness at \(t_0\) would force \(d_i(t_0)=\xi\), and a nonzero \(s_j\) would then contradict correctness at \(t_j\). The proof only uses the lower bound zero in that case.

For \(m\ge U\), a particular \(U\)-set fails the spread condition in one trial with probability at most \(pe^{-U/(8p)}\le1/16\). Independently repeating the assignment \(T\) times gives a probability at most \(2^T16^{-T/2}=2^{-T}\) of at least half being failures. This also works for odd \(T\). The union bound over all \(U\)-sets is at most \(m^U2^{-T}\le2^{-U}\). The estimates apply at \(m=U\) as well.

The spread condition rules out concentrating all the guaranteed good entries in empty boxes. For a fixed \(U\)-set, each spreading assignment has at least \(U/(2p)\) members of that set in **every** box. Every good box entry therefore supplies at least that many good trials to the set, giving the bound \(\sum_{i\in S}g_i\ge\gamma U/(4p)\). Hence fewer than \(U\) pairs can satisfy \(g_i<\gamma/(4p)\).

At every other pair, \(\ell=TL(g_i+f_i)>0\). Reduction of the integer index modulo \(\ell\) uses each retained trial at most \(2N/\ell\) times, including the case \(\ell=1\). Thus bad trials cost at most \(8pf_i/\gamma\) on average. Summing uses \(\sum_i f_i\le p\). An empty retained list occurs only in the exceptional group, whose cost was already bounded by \(U\). The fixed zero predictions still have the required domain of size \(h\).

The bookkeeping table uses facts that the pair may not know. The pair chooses the ordinary trial by acceptance alone. Full knowledge of the stacks on its side suffices to fill all the entries of the loss table. This distinction is essential for the next step.

## Transfers at lines 759–903, `bd:transfer`

### Capacity and order of computation

For line 728 choose \(N\) as the least power of two at least \(TL\). Then \(2pL\le TL\le N<2TL\), since \(U\ge2p\). In particular \(N=O((1+\log m)^{B+1})\). Each box has exactly \(N\cdot N\cdot(N-1)\cdot c\) prescribed roles. The count in `bd:size` at lines 774–785 is sufficient. All \(p\) boxes fit on each side for every sufficiently large \(m\), since \(pcN^2(N-1)=o(m)\). Here \(c,p\) are independent of \(m\). The further partition imposes no restriction on the earlier \(T\) assignments. They may reuse all of the same pairs.

For lines 785–789 and 803–821, I recommend explicitly defining
\[
 e_i(v)=\mathbf 1\{\text{pair }i\text{ has a role whose first coordinate is }v\},
 \qquad
 E_P(v)=\sum_{i\text{ mistaken on }P} e_i(v).
\]
An unassigned pair has \(e_i\equiv0\). This definition takes no account of demand, the copy number test or whether the pair will actually switch. A mistaken pair accepts a bad entry, including in a box without a good entry. Since at most one pair accepts any bad entry, there are at most \(pL\) mistakes. Each role has one first coordinate, giving \(\sum_v E_P(v)\le pL\). This proves the mean bound with \(2pL/N\le1\).

The following order of computation makes the information requirements explicit.

| Quantity | Who can compute it | Reason |
| --- | --- | --- |
| \(u_P,D_P(\cdot),E_P(\cdot),F_P(\cdot)\) | Every player on \(Q\) | Use all stacks on \(P\), the public roles and hypothetical ordinary trials at every index. |
| \(u_Q,F_Q(\cdot),\pi_{F_Q}\) | Every player on \(P\) | Reverse sides and use the fixed allocation order. |
| Ordinary trial, transfer-box acceptance and, when needed, \(\beta_{i,j}\) and \(y_i\) | Both partners of pair \(i\) on \(P\) | Lists use stacks outside the box. Each sum over the box omits the entire pair \(i\). |
| Final chosen entry and both prescribed targets | Both partners, before using the other partner's bits | The plan comes from \(Q\), and the branch uses only shared data. |
| Predicted bit at each selected position | Each player separately | Apply one's own prescribed target and correction to the visible partner bit at that position, or use the fixed fallback. |

In particular \(u_B\) always uses the directions of **all** pairs in \(B\), including those whose role is inactive, with zero for unassigned pairs. A player on \(P\) need not determine any of the winning boxes on \(P\). An index is converted to an integer only for the ordinary trial selection. Sums in the transfer test use the vector space \(V\), so they are bitwise XOR.

### Adverse cases and net receipts

For a nonnegative integer table with \(\sum_u F(u)\le Nc\), total spare capacity covers total excess because
\[
 \sum_u(c-F(u))_+-\sum_u(F(u)-c)_+=Nc-\sum_uF(u)\ge0 .
\]
Each source sends at most \(c\), so no ordered pair needs more than \(c\) copies. Even the extreme table with \(Nc\) at one point and zero elsewhere fits, with \(c\) units from each other point. This checks the per-edge bound implicit in `bd:receipts` at lines 825–837.

For an assigned unit on a nonmistaken pair in a winning box,
\[
 \{y_i,y_i+b_i\}=\{u_B,u_B+b_i\}.
\]
For \(b_i=s+t\ne0\), this two-element set either equals \(\{s,t\}\) or is disjoint from it. In the first case the common choice \(y_i+\xi b_i=t\) gives two successes at \(u_B=t\) and zero at \(u_B=s\). In the second case both players keep ordinary play. This proves the lower bound \(1-D_i(u_Q)+\Delta_i\) even if the ordinary trial would have been bad. A nonmistaken pair in a losing box retains ordinary play. An enabled mistaken pair can lose at most two relative to that expression, including a spurious switch in a losing box or a missed gain in a winning box. A disabled pair keeps ordinary play, regardless of mistakes.

Including the ideal changes of mistaken pairs in the sum is necessary. It ensures that each winning box contributes exactly \(g_Q(u_B)\) before the separate mistake charge. If \(k_P\) boxes win, then \(1\le k_P\le p\), and retaining the first box's \(F_Q(u_P)\) term gives
\[
 S_P\ge m-F_P(u_Q)+F_Q(u_P)-k_Pc.
\]
Adding the same inequality with the roles of the two sides exchanged cancels both table evaluations at their actual arguments. This is a pointwise calculation. It needs neither independent outcomes across boxes nor an assumption that the selected ordinary index is typical.

## Completion at lines 905–941, `bd:dichotomy` and `bd:runs`

If no strict witness exists, every finite list has a deal at or below the fair score. Length-one lists and integrality give the upper bound on \(G_h(n)\), while the disjoint teams in the introduction give the matching lower bound. A single witness, when present, suffices to start the construction for every \(h\ge2\) by doubling and truncation.

Take \(m_0\) to be an integer at least \(U\) beyond which the size inequality always holds. If \(n=4m+j\) with \(m\ge m_0\), the \(j\) unused players can make any legal predictions. The loss from \(n/2\) is at most \(2pc+j/2\le2pc+3/2\). If \(m<m_0\), then \(n\le4m_0-1\), and \(C_h\ge2m_0\) suffices even with a guarantee of zero. This covers \(n=1,2,3\). The elementary complement argument supplies the upper bound and the exact value for \(h=1\). The alternatives conflict already at \(h=2\) for \(n>4C_2\).

For a run beginning at \(M_h(w)=n\), one has \(n\ge 2w\ge2\), so the estimate at \(n-1\) is in range. Minimality gives \((n-1)/2-C_h\le w-1\), or \(n-2w\le2C_h-1\). The last threshold gives \(w+R\le(n+R)/2\), hence \(R\le n-2w\). This checks the endpoint subtraction of one and the convention that \(R+1\) thresholds form a run of length \(R\).

## Independent finite checks

I checked the local identities by exhaustive enumeration on small domains. These checks address the decisions inside the strategy. They do not instantiate its asymptotic team-size hypothesis.

* With three pairs and directions \(a_i=1,2,3\) represented by two-bit words, I enumerated all \(2^{3h}\) arrays \(d_i(t_j)\) for \(h=2,3,4\). Of 4,672 arrays, 112 were good, 1,680 were bad with one accepting pair, and no bad array had two accepting pairs. For each accepting pair I varied its first stack over the \(2^h\) words and set its second stack by the prescribed sum. Both target bits and both partners gave the claimed score identity in 112,128 individual prediction tests.
* For \((N,c)=(2,1),(2,2),(4,1),(4,2),(4,3),(8,1)\), I enumerated every nonnegative integer table of sum at most \(Nc\). Greedy allocation in index order obeyed the capacities and receipts bound on all 15,276 tables. At all 112,542 table and box-index combinations, I tested each unit of the plan with both possible hidden bits and checked its signed change against the difference of endpoint indicators. I also checked the direction-based calculation below at those same combinations.

## Optional refinement of the size condition

The paper's construction suffices. If reducing the required team size is desirable, one can give a pair responsibility for a direction and allow the visible value \(y_i\) to select the two endpoints. This removes a factor of \(N\) in the number of roles. Grouping external indices also saves the excess of \(N\) over the scale \(2pL\).

Let \(J\) be the least power of two at least \(2pL\). Then \(J\le N\), and \(V\) can be partitioned publicly into \(J\) equal classes. In each transfer box use one pair for every triple
\[
   (\alpha,b,\lambda),\qquad 1\le\alpha\le J,\quad
   b\in V\setminus\{0\},\quad 1\le\lambda\le c .
\]
Give it direction \(b\), and enable it at every external index in class \(\alpha\). Unassigned pairs again have direction zero. Each mistake is now counted at most \(N/J\) times, giving \(2\sum_v E_P(v)/N\le2pL/J\le1\). Keep the same \(c\) and choose the supply-to-demand plan of the paper, which never sends along both orientations of an edge.

An enabled pair with an accepted entry uses its first accepted entry and computes \(y_i\) as before. For the two endpoints \(y_i,y_i+b\), it looks up the plan in both directions. If neither copy count reaches \(\lambda\), it keeps ordinary play. Otherwise it uses the head of the unique qualifying direction as the target in \(y_i+\xi b=\text{head}\). All these tests are visible to the pair.

In a winning box at \(u=u_B\), an enabled pair correctly recognizing the first good entry sees exactly the unordered edge \(\{u,u+b\}\). For the plan \(\pi=\pi_{F_Q}\) define its ideal change, including for a mistaken pair, by
\[
 \mathbf1_{\{\pi(u+b,u)\ge\lambda\}}-
 \mathbf1_{\{\pi(u,u+b)\ge\lambda\}} .
\]
The same two-success or zero-success calculation applies. Summing over all nonzero \(b\) and copy numbers at the active class gives exactly \(g_Q(u)\), since \(u+b\) runs once through every other endpoint. Mistaken pairs still cost at most two each, and in losing boxes all ideal changes are zero.

This variant only requires \(m\ge pcJ(N-1)\), with right side \(O(L^2\log m)\). In particular, for the transfer implication alone one may relax the length bound in `bd:lists` to \(L(q)^2\log q=o(q)\) along powers of two. The proof in the paper obtains the stronger polylogarithmic length hypothesis directly.
