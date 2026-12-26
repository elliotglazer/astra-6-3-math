# Common columns, parity donors and sparse matching

I audited [run_coding_K2.tex](../run_coding_K2.tex), lines 678–1883 and 3480–3646, and traced the resulting guarantees through Sections 10–12. The source had SHA-256 `644E6132C030AABC6A2B209CED9B10CF7D7B3CC888328106AA0C29A9F05AB609` when I checked it. I left it unchanged.

## Verdict

I found no counterexample to the common-column bounds, the donor lemma with its support hypothesis, the sparse ordinary estimates or the imbalance switch. In fact the common-column rule has sharp separate lower bounds \(f/2-13/2\) and \(s/4-e/8-11/8\). I give the extra proof and extremal lists below. The new threshold \(l=b+2h\) works, including the two mixed levels. There is a repairable issue in the later erasure argument at \(h=H_0\). The independent [matching](k2_transition_audit.md) and [zero-private](k2_zero_audit.md) reviews identify the same issue. I recommend the inclusive alternating-sign convention below.

The proofs depend on two distinctions that are easy to lose during editing. The donor calculation needs the auxiliary availability vector **frozen throughout one expansion**. The projected sums need a **conservative match count**, since the true apparent count can vary with information unavailable in the projection. I give explicit failure examples for the stronger readings. Neither example refutes the stated construction.

I checked the finite-rule use of the low aggregate, grant quotas and physical chunk bounds conditional on the supplied nomination, grant and private-column operations. This is not an audit of the separate arguments constructing those operations or of the forcing iteration.

## Repairs and precise conventions

1. **Resolve the endpoint at \(H_0\)** (2510–2548, 2565–2589, 2676–2701 and 6925–6936). Use the chunk pairing for resources of true missing count \(h<H_0\), and the single alternating sign for \(h\ge H_0\), with \(H_0\) strictly beyond the editable and exceptional counts as stipulated. Keep the enlargement condition \(j\le H_0\) on the acting line. If chunk pairing were used at \(h=H_0\), singleton actors would see \(j=H_0+1\). Two singleton winners in one chunk can be in different physical blocks. One block can switch while the representative's block stays, so charging the whole chunk to that representative does not bound erasures. At \(h\ge H_0\) the alternating sign allows a direct polynomial list of credit patterns. At \(h<H_0\), singleton actors on the low side have \(j\le H_0\) and recover the same enlarged block index throughout a chunk. The sparse donor calculations and rates are unaffected.
2. **Give a single preliminary scan** (123–135, 206–211 and 3832–3846). The initial public-order scan and the later maximum-contribution scan give different answers on the ordered tags \(\{1,2,3\},\{1,2,3,4\}\). The first covers three and the second covers four. Use the maximum-contribution convention of Section 12 throughout. Removing a surviving candidate never changes an earlier maximizer or its tie-break, by induction. The estimates use this invariance, the count \(2a+r\) with \(r\ge a\), and the size-two bound on the reduced tags. The subsequent pair scan still uses public seat order. In every local-lemma test fix this preliminary frame first and work on its reduced tags.
3. **Specify the residual list for the role calculation** (940–945, 1472–1488 and 3943–3976). In a block \(A\), remove the whole matched set \(W\) from the surviving tags, then blank each remaining label appearing outside \(A\). Use this second deletion solely to compute the roles. For example, a match \(\{1,2\}\) followed by \(\{1,3\}\) inside \(A\) leaves a two-label survivor if one performs only the exterior deletion. The entire operation still uses \(W\) and the same global completed word for a given \(u\). In particular its successful parity is common across blocks.
4. **Make the input class of the local donor bound explicit** (1144–1148, 1251–1266 and 1776–1784). A sufficient sentence is “For the perturbation estimate, both functions depend only on the two supports and fixed data. Compare the expansion with \((b,\mathbf g)\) held fixed to the one with \((b,\mathbf g')\) held fixed. Only the support, the missing count and the induced gate are updated in the recursion.” This is the convention used by the proof. Take \(t\) integral.
5. **Set the final batch count before \(\nu\)** (3242–3249, 3691–3696 and 4041–4048). If the number \(G\) of label intervals is increased, evaluate \(\nu=\tau/(10^8G)\) at the final \(G\), then decrease \(\epsilon\) for the remaining inequalities. This keeps \(\nu<\rho_*=\tau/(256G)\). The parameter order in Section 12 already allows this.

## The common columns

At a fixed side and cut, deletion from one reference permutation gives \(t_v=I+j_v\bmod2\) by the permutation minor sign. If the two views put the other's surviving occurrence in the same slot, insert both consecutively in that slot to obtain the common permutation. This second argument needs no agreement with the original reference order.

The eligible singleton side is exactly the side indexed by the XOR of the distinct true label bits. The singleton cut is unchanged. Its side has weight at least \(M-3\), with \(M=2s+e\). Subtracting all \(2e\) repeated weight and dividing by four leaves at least \(s/2-e/4-3/4\) singletons. The two consecutive bit classes cost at most one after taking halves. This gives the slightly stronger bound \(s/4-e/8-11/8\).

The following checks cover the borderline cuts for the free actors.

| Positions | Verification | Maximum debit from half |
| --- | --- | --- |
| Pure markers | Both marker weights rise by three and the threshold rises by three. A crossing keeps the cut. With both left, or both right and first prefix at least \(M+3\), the surviving mate occupies the same slot on both views. | \(1\) for the crossing groups |
| Heavy markers | A hole at either first marker adds three there and one at the third occurrence. If the second marker is through \(c_-\), neither cut occurs before the second and the two cuts agree thereafter. If the first is beyond \(c_+\), both cuts are \(c_+\). The first marker crossing \(c_-\) and the later occurrences crossing \(c_+\) are distinct actors. A triple contributes a removable opposite pair on the right. | \(1\) for the two crossing groups |
| Zero weights | A hole increases weight by four and the threshold by two. To the left, the visible selected positive-weight positions are exactly those through \(c_{M-2}\), even if the hole itself is the last position included. To the right, after excluding already charged crossings, one obtains the terminal part of group five at \(c_+\). At prefix weights \(M-1,M,M+1\) there is at most one zero gap per value. | \(5/2\) |
| Unresolved markers | Pure pairs can be charged at the first marker's prefix in \([M,M+2]\). Heavy markers can be charged at their own prefixes in \([M-1,M+1]\). Distinct positive-weight markers have distinct prefixes. The maximum is three pure charges and one half charge. | \(7/2\) |

The total is eight. A zero gap or an empty side contributes no negative correction beyond this count. In a block, the repeated-label charge on the singleton score counts only labels confined there. Summing these charges costs at most \(c/8\). At the early exit \(r\ge2m+40\), even the unblocked bound exceeds or equals \(Q\) since \(r/4\ge m/2+10\).

### Sharp separate bounds for this rule

First lower the free debit to seven. The two crossing estimates and the two outer zero-weight estimates cost three together. Charge the remaining actors by prefix weights \(M-1,M,M+1,M+2\). At \(M-1\) only a zero gap and a heavy marker need charging. At \(M+2\) only a pure pair can need charging. Each endpoint costs at most one.

At either interior weight \(M\) or \(M+1\), the zero gap and a possible heavy marker likewise cost at most one. In the only other case of concern, the positive marker immediately after the gap is the first actor \(v\) of a pure pair \(v,w\). The gap may be empty. Each gap actor and \(v\) itself use the left side, as their temporary cuts are at their own positions. Consider the left reference list for the cut immediately before \(v\). Each gap deletion agrees with that reference by the original gap argument. Deleting \(v\) also agrees, because \(w\) remains in group five on the right of the cut, even when it becomes a singleton. In this one list the gap and \(v\) are consecutive in group five. Their joint debit is at most one half by alternation, and \(w\) costs at most another half. The four central charges therefore cost at most four altogether.

The value seven is impossible. Suppose it is attained. All of the preceding bounds must be equalities. In particular the following counts are odd.

* The number \(a_*\) of pure labels crossing \(c\).
* The number \(b_*\) of heavy labels crossing \(c_-\), from the alternating group of first markers.
* The number of zero-weight actors with \(W\le M-2\).
* The number of zero-weight actors at \(W=M-1\).

There must also be an unresolved heavy marker at \(W=M-1\) to achieve the full unit there. It must be a **second** marker. If it were the first, the left reference immediately before it would again put the preceding zero gap and the marker consecutively in group five. Its temporary cut is at the hole, and its remaining occurrences are all to the right. The joint charge would then be at most a half.

This second marker is exactly \(c\). Thus \(b_*-1\) heavy labels cross \(c\). Write \(s_L\) for the number of left singletons at this cut. In the left reference list at \(c\), groups one through four have total size
\[
          k=s_L+a_*+(b_*-1)+2j
\]
for some \(j\), so \(k\equiv s_L+1\pmod 2\). These groups consist precisely of all positive-weight positions through the cut. The number \(Z\) of preceding zero-weight positions is even by the last two odd counts above.

At \(W=M\) a full unit requires an odd alternating group in group five of this same left reference list. For an unresolved heavy marker this is the odd zero gap preceding it. For a pure pair this is the zero gap together with its first marker. Passing over a gap changes no positive-position selection in a left reference list. In either case the group's first rank is \(k+Z+1\equiv s_L\pmod2\). But the odd pure crossing group on the left starts at rank \(s_L+1\). The inversion constant and the chosen box coincide for both groups. Their opposite first parities prevent both from losing half a point. This rules out seven. Since the free debit is half-integral, it is at most \(13/2\).

This constant is attained on the following list, using zero for a blank, all label bits zero, the natural label order and \(\tau_0=\tau_1=0\).
\[
  9,11,4,5,8,3,7,1,7,0,10,9,0,11,2,0,6,10,1,8,1,11,3,6,10,2,4,9,5,4,4 .
\]
All 31 seats are free. For the four pairs \((u,t)=(0,0),(0,1),(1,0),(1,1)\) their counts are \(4,12,5,10\), giving nine wins. The zero-parity seats are \(3,4,7,11\) in the left box and \(21,22,25,29,30\) in the right box. I checked the counts by direct pairwise inversions, by transpositions of the sorted list and by accumulating the parity of inversions with earlier groups. The singleton example in the final section attains \(11/8\). These are separate optima for the given rule.

## Donor algebra and visibility

Write \(D=D_*\). The exact identity is
\[
 \mathcal T=I-\mathcal L+\mathcal B,\qquad
 \mathcal T(\mathcal R D-\mathcal R\mathcal B\mathcal R D)-D
 =-\mathcal L^t D+\mathcal L^t\mathcal B\mathcal R D
      -\mathcal B\mathcal R\mathcal B\mathcal R D .
\]
It uses \((I-\mathcal L)\mathcal R=I-\mathcal L^t\). No commutativity of \(\mathcal B\) with \(\mathcal L\) is needed.

Consider a term with \(r\) contact steps and \(k\) choices from \(\mathcal B\). Reading the successive configurations from left to right, the first use of a singleton moves it permanently to \(F\). The eligible domain \(F\cup S_u\) stays fixed. Contact erasures act only on contacts and commute with the denominators and with the singleton erasures. A fixed ordered tuple with contact support \(A\) gives \(\prod_{v\in A}(I-E_v)\), since the factors are idempotent. Its coefficient is at most \(n^{-r-k}\). A repeated use of a seat changes neither that product nor the already executed singleton move.

A nonzero product requires each seat in \(A\) to belong to a full carrier set contained in \(A\). This accounts also for contacts having a carrier outside the eligible domain. Selecting at most one witness set for each such seat produces \(A\) as a union of at most \(r\) of the \(a=|U|\) carrier sets. Count only unions of size at most \(r\), then at most \(r^r\) ordered tuples per union. For \(r\le a\) the binomial bound follows by applying \((1+r/a)^a\le e^r\), and for \(r>a\) the sum of binomial coefficients is at most \(2^a\). Thus the absolute coefficient sum after expanding all contact differences, before the \(\mathcal B\) choices, is at most
\[
       (2C\max(a,r)/n)^r\le2^{-r}\quad(1\le r\le2t).
\]
The case \(r=0\) is the empty tuple. In \(H\) the longest path has \(2t-1\) operations. Both error terms with \(\mathcal L^t\) and the double-\(\mathcal B\) term use at most \(2t\) operations.

For the double-\(\mathcal B\) term the two chosen positions must be distinct original \(S_u\) positions. If they avoid \(A\), the intermediate counts, eligibility at each step and all coefficients agree across all such ordered pairs. The contact erasures and the moves from \(S_u\cap A\) then give one fixed deleted configuration for each expanded difference term. Apply (D1) there with \(Q\) the labels of \(S_u\setminus A\). The remaining ordered pairs number at most \(4rd\), as there are at most \(2d\) seats. This yields
\[
 |\mathcal B\mathcal L^j\mathcal B\mathcal L^kD|
 \le n^{-2}2^{-j-k}\big(d^{1.9}+4(j+k)dM\big).
\]
Summing uses finite geometric and first-moment sums. It gives \(O_\delta(d^{-1/10}+M/d)\). With \(t=\lceil10\log_2 z\rceil\), \(2^{-t}M=O(z^{-13/2})\).

### Why freezing the parameter matters

Here is a counterexample to extending the local sup norm bound to arbitrary pointwise perturbations. Take \(n=d\), all seats free, all carrying the same one contact. Let \(D(X')=(-1)^k\) where \(k\) seats have had their contacts erased from the original graph. This has norm one and the pair sums are vacuous. It depends on more than the union, since the union remains unchanged at every proper subset of erasures.

Now \(\mathcal B=0\) and \(\mathcal L=d^{-1}\sum_v(I-E_v)\). At the full configuration a tuple with support \(A\) gives \(2^{|A|}\). In particular
\[
       \mathcal L^j D(X)\ge 2^j(d)_j/d^j
\]
by the distinct tuples alone. For growing \(t=O(\log\log d)\) the sum defining \(H\) is unbounded. Thus a local pointwise bound alone would fail without the support dependence. The actual application has that dependence when both availability vectors are frozen separately. The observed vector differs from the true one by at most five in \(\ell^1\). For every reached projection the estimate at unchanged \(b\) gives a difference \(O(z)\). The local operator then keeps the error at \(O(z)\) in \(H\), and dividing by the observed count and summing over the seats of active blocks keeps that order of error.

### What a helper really computes

* Removing contacts on a survivor never changes the matching. Every contact remains on a matched actor, so \(h\) stays fixed. These contacts are repeated initially, giving the bound \(2\kappa d\) on the union. An ideal singleton erasure removes one globally private label and increases \(h\) by one. The external tags, the fixed part of the interior support, and the two varying supports determine the projected test, even if an exterior pair becomes anonymous.
* A true singleton of the chosen bit computes exactly the term at \(E_vX^v\) with denominator \(n+1\), up to the frozen parameter difference. A free actor computes the \(E_vX\) term with denominator \(n\) unless the residual support in the block changes or an occurrence becomes globally unique. Per repeated residual label, at most one position is its sole local carrier and at most two are on a doubleton. Thus \(3c\) is safe, and clipping charges \(O(cM/d)\).
* If \(n<\delta d\), \(g_J\le n\), so a bounded change cannot reach the positive-weight threshold \(4\delta d\). The helper test vanishes. At \(n\ge\delta d\) the observed cutoff at \(\delta d/2\) is harmless. Keeping the same bounded rates on other views makes simultaneous count tests possible without claiming a signed estimate there.
* The unsigned rate is common separately on \(F,S\) and bounds four times the signed magnitude after choosing its fixed multiplier. At an eligible box the signed mass contributes \((-1)^{\tau_u}a_{v,u}\). Both boxes count on \(F\), just the true bit on \(S\). These signs are exactly those needed to cancel the parity part of the primary fluctuation. Skipping \(O(K)\) already used lines costs \(O(KM/d)\), and rounding costs \(O(\sqrt{Mz}+z)=O(z^{9/4}+z)=o(L)\).

## Projection, simultaneous estimates and ordinary drift

An exterior anonymous pair is certainly matched. Its labels occur nowhere else, so formal names suffice for the scan and the support count. The support \(T_J\) detects every label to be blanked because of the later block \(J\). A label surviving this blockwise exterior test in \(A<J\) cannot first be covered beyond \(A\). Thus \(X_J\) determines the true discard indicators, private counts, original role bits and eligibility in \(A\). The total \(b\) and \(\mathbf g\) must enter the centered arrays as separate parameters.

A small obstruction shows why the conservative replacement in lines 1572–1587 matters. Put one actor \(v=\{1,2\}\) in the earlier block and the three tags
\[
                 \{1,2\},\quad\{1,3\},\quad\{2,4\}
\]
in \(J\). Compare this order in \(J\) with the one placing \(\{1,2\}\) last. There are two extra absent labels. The projections \(X_J\), true \(b=1\), both components of \(\mathbf g\), and the apparent missing count \(h'=2\) at \(v\) coincide. After blanking \(v\), the matching size is one in the first order and two in the second. With the new cutoff \(C=4\) the two apparent primary indices are \(-1,0\). The projected array cannot substitute the real \(b'\) into that formula. This example concerns the index itself, before multiplying by the availability gate.

The true procedure avoids this issue. The prefix symmetric difference is at most two, so a matched actor with \(i_v\) private labels has \(-1\le b'-b\le1-i_v\). The conservative replacement \(b-\mathbf1_{v\in B}\) is exact on survivors and private pairs, and otherwise only lowers the index on already uncredited matches. Sharing the random threshold and target gives containment of the choices. The count bound with \(b+1\) includes the extra primary actions when debiting skipped later corrections.

The availability bound \(f_J-2e\le g_J\le f_J\) uses \(2b_J+s_J+e\) as an upper bound on \(|T_J|\). For the opposite inequality, each unmatched locally unique pair presents a covered label distinct from the internal matched tags and from the other locally unique pairs. Erasing one tag changes at most two support bits, its own pair indicator and at most two other pair indicators. This gives the five-unit bound. With \(b\ge\beta d\), at least two blocks have \(b_A\ge\beta d/(2g_0)\), since one block of size \(\beta d/8\) and the others below that threshold cannot account for all matches. With \(e\le2\kappa d\) and \(\max_A(b_A-f_A)\le T\), the later such block funds the earlier one's availability. The earlier one has at least \(\beta d/(3g_0)\) private pairs for sufficiently small \(\kappa\).

The probability checks are as follows.

| Test | Reason the claimed bound is available |
| --- | --- |
| Fixed array, fixed parameters | Distinct seats give independent keys. The total variance is \(O(K)\), or \(O(zL)\) when \(x\le3z\). Thus \(M=C_M\sqrt{Kz}\) works and the smaller error is \(O(z\sqrt L+z)=o(L)\). |
| Bounded change of parameters | With \(b\) fixed, a bounded change in \(\mathbf g\) moves only \(O(1)\) seats across assignment boundaries since \(W_A>\delta d\) when active. Other probabilities move by \(O(K/d^2)\). At the boundary of activation all active probabilities are \(O(K/d^2)\). The sharper \(O(z)\) error follows. Varying \(b\) changes each threshold by \(O(L/d)\), giving variance \(O(L)\) for the centered difference. |
| Pair sum | Exterior replacements preserve the internal support. Distinct unordered erased pairs leave distinct \(T_J\) and hence disjoint key sets. Group the two orders and then group by seat. The groups are bounded and have total variance \(O(d^2K)\). Bernstein gives exponent \(\Omega(d^{1.8}/K)\), which absorbs \(4^D\). One event for the union has the same polynomial set of keys. |
| Additional-guess drift | In the key \((J,w,(X[v])[w])\) the final set of private pairs contains the initial set and \(v,w\), with growth at most six. Since \(v\) was outside the initial set, at most six choices of \(v\) contribute at this \(w\) and key. The denominator is at least \(\delta d/2\). Hoeffding on \(O(d^2)\) independent centered groups of size \(O(1/d)\) gives \(O(\sqrt z)\) for either test weight. |
| Dependency | For a reversed insertion, restore the old tag and bits and at most two further newly anonymous pairs. A previously anonymous pair never regains stored names in a projection. Restore at most two deleted internal labels. All inverse steps have polynomially many choices, and there are only a bounded number of steps and parameters. The estimates on full visible graphs in later rounds use one omitted tag. No inversion needs the hidden interior incidence graph of a projection. |

Writing \(Q_v=E_v(1+(-1)^{t_v+\tau_{u_v}})/2\) gives the two negative arrays in the primary fluctuation formula. For \(a_A\ge\delta d/2\), summing the extra signed probabilities over the actual private pairs cancels the fraction \(\chi(x)\) of the checksum array, since each inserted projection is exact and the common denominator is \(a_A\). For smaller \(a_A\) that array vanishes for large \(d\). The drift estimate pays for the other seats, including the loss of their previous credit. The donor correction cancels the corresponding fraction of the parity array. When \(\chi<1\) the remaining fluctuation is \(o(L)\).

After replacement of \(a_A(X_J[v])\) by \(a_A\), which costs \(O(K/d)\), both survivor rates are constant within their respective block and class. Combining the unsigned rates with the retained original lower bounds loses \(f_Ap_A(i_F)/4\) on the free seats, and no corresponding rate term on singleton seats. The matched seats return \(b_Ap_A(i_F)/4\) plus the private-pair increment, less the nonprivate debit at most \(eL/(4d)\). The total adverse block term is
\[
 O(K/d)(m+a+r+h+c+g_0T)=o(L+r+h+c)
\]
because \(KT/d=z\), \(a\le r\), and \(g_0\) is fixed. At \(h\le L/2\) the funded block alone gains \(\beta L/(12g_0)\) from private pairs. At \(h>L/2\) the \(h/4\) term suffices. The correction debit \(O(cM/d)\) is \(o(c)\) uniformly. The choices \(\delta\ll\beta/g_0\), \(\kappa\ll\delta\), then large \(d\), give room for the remaining terms.

## Imbalance switch and the two new mixed levels

For a contiguous block the difference of the two prefix match counts is at most one at each end. At most two labels change global privacy and at most two change final coverage. This bounds the change of \(s_J\) by four and hence that of \(\Delta_J=|J|-2b_J-s_J\) by eight. Evaluating the switch with the true \(\Delta_J\) in place of the observed one costs at most
\(O(A_0LRH/t)=O(A_0z^{42}/d)=o(1)\) in the full sum, where \(t=T/(4g_0)\) here.

The original threshold uses \(j=b+h\) and \(x=\min(h,j-C+1)\). The conservative ordinary indices are \(\min(h-2,j-C)\) on \(F\), one higher on \(S\), and \(x\) on \(B_2\). For the revised threshold write \(l=b+2h\), \(k=l-C\), \(x=\min(h,k+1)\), \(y=\min(h,k_+)\). The following table uses \(k\ge-1\).

| Actor | \(b'-b\) | \(l_v-l\) | Conservative ordinary index | Apparent imbalance argument |
| --- | --- | --- | --- | --- |
| \(F\) | \(0\) | \(0\) | \(i_F=\min(h-2,k-2)\) | \(y\) |
| \(S\) | \(0\) | \(2\) | \(i_S=\min(h-1,k)\) | \([y+1,y+2]\) |
| \(B_0\) | \([-1,1]\) | \([-1,1]\) | \(\min(h-2,k-3)\) | \([y-1,y+1]\) |
| \(B_1\) | \([-1,0]\) | \([1,2]\) | \(\min(h-1,k-1)\) | \([y,y+2]\) |
| \(B_2\) | \(-1\) | \(3\) | \(x\) | \([y+1,y+3]\) |

These give \(x-i_F\in\{2,3\}\), \(i_S-i_F\in\{1,2\}\), and ordinary apparent error at most four. The enlarged primary index with \(b+1\) is at most \(x+2\). The gate replacement therefore costs \(O(M/z)=o(L)\). Two ideal singleton erasures give exactly \(\min(h+2,k+5)\) regardless of the pair. In the donor's unsigned rate, \(4t+5\) bounds the growth in \(2t\) steps with \(t=\lceil10\log_2 z\rceil\). This is a distinct use of \(t\) from the imbalance width.

For the switch, take \(P_*=\sum_Jp_J(y+3)\). In the decomposition with coefficients \(1-P_*,P_*-P_v,P_v\), the second coefficient is nonnegative and constant per survivor class in each block. On \(S\) the rate multiplying \(1/4\) cancels. On \(F\) the variable rate leaves \(-P_v/4\). On \(B\) keep \(+P_v/4\) and discard the nonnegative retained middle term. Thus the extra sum in (I3) still has summands
\[
 p_J(y)(\Delta_J-\ell)
 +a_{-J}(p_J(y+1)-p_J(y))
 -n_{-J}(p_J(y)-p_J(y-1)).
\]
In particular the two-sided statistic \(y\), with the positive part at zero, preserves the required increment at \(l=C-1\). There the three apparent values on \(F,S,B_2\) are \(0,1,2\). Substitution of \(x\) directly into this switch would allow changes on free seats at \(l=C\).

At \(l=C-1,C\), \(x\le1\), the free primary rate and the free imbalance rate vanish, and the signed corrections are off. In the mean comparison the middle coefficient on \(F\) is exactly \(P_*\) everywhere. The aggregate \(f/2-c/16-O(1)\) is therefore sufficient. Its deficit plus the singleton debit \(c/8\) is \(3c/16\), leaving \(c/16\) in the original total. At \(l=C-2\) all survivors have \(l_v\le C\), so none takes a sparse or imbalance change. A private pair may take an extra action there without losing any credited default.

For \(r+h+c>H/2\), the remaining slack is at least \((r+h+c)/16-O(L^2+1)\), above the \(O(LR^2)=O(z^{23})\) simultaneous change count for large \(d\). In the complementary range \(\ell=o(t)\) and \(b\ge C-1-2h\ge\beta_0d\). With \(e\le2\kappa d\) the counts outside a block and the nonprivate matched counts meet the stated bounds with \(\rho=\beta_0/2\) after decreasing \(\kappa\).

When \(u_J(y)<R/2\) convexity supplies at least \((\rho d/2)(p_J(y+1)-p_J(y))\). For \(u_J(y)>0\), the increment pays the deviation \(O(\sqrt{A_0Lz}(u_J(y)+3))\), and at zero this deviation costs \(O(z^2)\). For \(u_J(y)\ge R/2\), the first positive term is of order at least \(A_0LR^2t/d\), which dominates \(A_0LR\), \(L^2\) and the deviation. If a block has \(b_A-f_A>T\), another has \(\Delta_J>3t\) and hence \(\tau_J=0\). This guarantees the needed increment even at \(y=0\), after fixing \(A_0\) sufficiently large. In the balanced case use the sparse total directly and \(P_*(K_x+L+1)=o(1)\).

## Use at the later switches

* The old changes protected at 3619–3646 consist of the primary, extra ordinary, signed and imbalance changes, all confined to \(l_v>C\). Their combined size \(O(z^{23})\) is polylogarithmic on every graph. For large \(e\) this uses the count tests with bounded, clipped probabilities only. The separate singleton debit is \(c/8+O(z^{23})\). The old matched credit at \(l_v=C\) is zero, and every positive matched credit at \(l_v>C\) is protected. This is precisely what the later thinning argument needs.
* At the two mixed levels the free total is a single hypothetical entry before the interval color substitution. The lower test can skip drawing a free switch altogether there. At \(l=C\) debit \(E_0\) once. In the final zero-private switch debit only substitutions still present, via their own count test (2725–2734 and 3800–3811). A second full debit after the last switch would give the wrong comparison.
* At \(l\ge C-1\) the interval color cannot replace a true \(S\) action. The separate singleton test of 3774–3796 may therefore be included with the polynomial list of outcomes. Its protection error is polylogarithmic and its stochastic debit \(O(\sqrt{d\log d})\), giving \(s/4-c/8-2\epsilon d-o(d)\). This supplies (B1) without requiring individual unknown low-side free credits.
* For (B5) the erased hypothetical free total may be bounded above using \(f/2+O(d/K+1)\), plus the separate support-change test. Comparing with the guaranteed free entry costs at most the additional \(\alpha c/16\) and the specified errors. The singleton representative argument on the small side requires the inclusive \(H_0\) fix above. Then the available \(c/4\) covers \(3c/16+c/16\), and the term \(\alpha b_0/2\) in (B3) exceeds the fixed linear losses throughout that switch's range.
* The preliminary count translation is \(b_{\rm low}=a+b\), \(a_{\rm low}=r\). After the early exit, \(a,r\) are bounded and at \(l\le C_{\rm match}-2\) the supported low programs satisfy \(a+b\le3\beta_0d+O_m(1)\). At the mixed levels with bounded \(h\), \(b\) grows linearly, excluding the preferred bounded-discard rule. At larger \(h\) the ordinary cofactor supplies the free balance. The parity sums at the common columns continue to use the entire stipulated lists even when actions are changed later.

## Independent finite checks

I recomputed an actor's temporary cut, inversion parity and eligibility from its omitted-seat list. For each class separately let \(N_{u,t}\) count the eligible actors in that class. Taking \(\sum_{u=0}^1\min(N_{u,0},N_{u,1})\) tests the worst of all four choices of the two successful parities.

* At lengths one through eight I extended each prefix by a blank, an existing label or the next new label. I permuted the order of all present labels and ran every bit assignment. The 26,441 patterns gave 71,726,868 ordered profiles and 569,920,128 individual decisions. The worst observed free debit \(f/2-\text{wins}\) was four. The worst singleton debit \(s/4-e/8-\text{wins}\) was \(11/8\), attained on \(1,2,3,4,5,5,6,7\) with only label 6 having bit one. The eligible singleton counts are \((1,0,0,1)\), so choosing \((\tau_0,\tau_1)=(1,0)\) gives zero singleton wins. This attains the strengthened singleton constant above.
* The free lower bound is vacuous at these short lengths. I therefore also sampled 9,000 profiles of lengths 17–82 with at most 28 named labels. Across 444,792 decisions the largest observed debits were four and \(9/8\), respectively.
* A separate search favoring large free debits found this 28-seat test, with zero denoting a blank, all label bits zero and the usual label order.
  \[
       4,1,0,0,6,7,3,0,4,7,2,0,3,0,5,6,2,6,2,0,7,3,0,2,5,2,2,1 .
  \]
  All seats are free. The counts \((N_{0,0},N_{0,1},N_{1,0},N_{1,1})=(3,11,5,9)\) give just eight wins when \(\tau_0=\tau_1=0\). This needs a debit of at least six for this rule. I verified the counts again by sorting the visible seats directly and finding the permutation sign by transpositions.
* On five ordered seats with four labels, each tag has eleven possibilities including the empty tag. I ran all 161,051 graphs and 805,255 single deletions. I compared the greedy coverage, the count changes by actor type, the imbalance on every contiguous interval, and availability on every interval containing the deletion. For \(l-C=-1,\ldots,5\) I recomputed both apparent indices and checked the conservative inequalities. I also tested the erased record's retained labels on free actors and \(B_1\) actors of shift one, and the \(U\) identity for \(B_1\) of shift two. This last calculation identifies a placeholder with an empty label set, so it does not independently check placeholder flags.
* In every split into an earlier prefix and a last block \(J\), I keyed by the earlier tags with private pairs anonymized and the support of \(J\). The earlier actor types and \(h\) were constant for each key. The 644,204 instances gave 183,655 keys. I repeated the numerical tests on 20,000 sampled seven-seat graphs with eight labels. The largest changes in \(g_J\) and \(f_J-b_J\) observed in either run were two and four.

These checks supplement the arguments above. They do not establish the large-\(d\) estimates.
