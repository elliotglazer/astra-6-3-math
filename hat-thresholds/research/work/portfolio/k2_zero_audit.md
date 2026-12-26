# Audit of the zero-private changes in the finite two-position construction

I checked [the manuscript](../run_coding_K2.tex), lines 2163–2818 and 3822–4056, against the matching transition, the interval selector and the grant constraints. Line references refer to the 8154-line draft with “At larger missing counts” at line 2513.

**Verdict.** There is one repairable boundary gap in the old singleton erasure argument. With the inclusive convention below I find the two switches compatible with the stated low and high matching estimates. This review treats the separate nomination, load and matching lemmas as inputs and checks what is needed from them.

## 1. The boundary repair

At lines 2510–19, 2541, 2568–81 and 2676–94, the cutoff for the basal law uses the true missing count of the resource. The cutoff for appending blocks uses the apparent missing count of an actor. These differ by one at every true singleton. Read literally, the sentence “At larger missing counts” leaves true \(h=H_0\) in the chunk-pair law. Yet \(j=h+1>H_0\), so an actor at that level takes just its own physical block. Two singleton actors in the same label chunk can be in different physical blocks and have different switch indices. A successful grant can then be erased with the representative seat unswitched. A bound tested at one representative cannot be used for such erasures. This is a gap in the deterministic deduction from the tests, even if the switch marginals at the two seats agree.

**Proposed wording at 2510–19.** Choose an integer \(H_0\) above every editable, packet, preferred and designated true missing count, with at least two levels to spare. For every resource with true missing count \(h\ge H_0\), including equality, use the single alternating sign in label order. At 2541 say “For resources with \(h<H_0\)” and at 6928–30 repeat these same two ranges. Leave \(j\le H_0\) at 2568 unchanged. For true singleton seats on the low side, \(h<H_0\) then implies \(j\le H_0\). At \(h=H_0\) free actors may still append blocks, which causes no problem in their separate test.

This change puts only fixed resources into the alternating law. No editable entries, quota, label cost or extra random key is introduced. A second possible repair is to extend the block rule through \(j\le H_0+1\) and increase both \(k'\) and the exception bound. The inclusive convention above is simpler.

## 2. Deletion and visibility

The first scan removes \(a\) actors and \(2a+r\) labels. Induct on its choices after blanking any actor that survives it. Each selected actor remains available, with unchanged incremental size and priority relative to all other candidates. All remaining actors therefore agree on the public frame, including the order and the initial covered labels and masks. Use separate fixed finite tables for each relevant public combinatorial frame. Subsequent blanking for a random key takes place **inside this reduced frame** and never reruns the preliminary scan with the entire key group absent. Masks enter column operations. They are unnecessary in a graph key, which retains tags and the bits of labels still present.

The reduced counts satisfy
\[
 N=4q+m-a,\quad D=4q-2a-r,\quad
 f+s+b=N,\quad 2b+s+c=D-h .
\]
Consequently \(f/2+s/4=Q-m/2+(r+h+c)/4\). For \(r\ge2m+40\), subtracting \(c/8+10\) still leaves \(Q\). In the other branch the nomination inputs are \(a+b\) discarded positions and excess \(r\). The matching variable \(l=b+2h\) counts only pair-scan discards.

Blanking retains a seat with empty tag. For two pair scans initially differing by one blank, at every prefix the symmetric difference of covered labels has size at most two. At a later edge selected in just one scan, at least one newly covered endpoint cancels an old difference, so the size cannot increase. Hence \(|\Delta b|\le1\). Only the two labels on the erased tag can change their globally private status. A pair of private labels is always selected, since no earlier actor can cover either. Thus only the erased actor and at most two surviving carriers can change \(b_2\). For the private-label set \(P\),
\[
 b_0=b-|P\cap W|+b_2,\qquad
 |\Delta b_0|\le 1+(2+2)+3=8 .
\]
This works also at a fixed prefix using global privacy. Telescoping gives \(8|J|\) for any blanked group, including one selected adaptively from the actor's view.

| Actual class | Apparent missing count | Possible apparent level \(l_v\) |
|---|---:|---:|
| \(F\) | \(h\) | \(l\) |
| \(S\) | \(h+1\) | \(l+2\) |
| \(B_0\) | \(h\) | \(l-1,l,l+1\) |
| \(B_1\) | \(h+1\) | \(l+1,l+2\) |
| \(B_2\) | \(h+2\) | \(l+3\) |

For survivors the original pair scan is unchanged. For \(B_1\) one old covered endpoint stays missing permanently, so the number matched cannot increase. For \(B_2\) neither endpoint returns and the other matches are identical. Removing a surviving singleton may make a covered contact private, but only at a matched carrier. It leaves the other surviving singleton labels unchanged. Removing a free actor can promote a residual label to singleton only at multiplicity two. A residual label has at most one occurrence per actor and a survivor has at most one such label. These distinctions justify both the record calculation and the later exception counts.

## 3. Sparse support operation

For each actor, compute the group \(J\ni v\) and \(j\) on its own blanked view. The eligibility check \(l_v<C\) is local. The random index is the triple consisting of \(J,j\) and the reduced graph with all of \(J\) blanked. Previously visible bits disappear if their last occurrence is blanked. The comparison \(\bar b_0\ge T_j\) is a function of this triple. Use an independent activation and independent balanced pattern at each index, with the odd-size tie broken fairly. Nonmembers cannot read an index as their own, so at most \(k\) actors use any one index. An arbitrary actor need not infer which other actors use it.

The group calculation at lines 2320–93 is sufficient. Outside the first two occurrences of each repeated residual label, blanking a free actor preserves marker identities and the full free list with the acting position treated as blank. The ordinary cofactor alternates on the resulting nonmarker order. The missing set and tournament fix a potential exceptional packet before gate openings. Use its aligned pairs or quartets on the full ordered free list. Groups meeting a marker, endpoint or fixed packet cut can be excepted. Joining opposite complete groups preserves balance and also balances either designated prefix outside the two ends and the bounded central strip. All exceptional positions, including the partners of disrupted groups, lie in a single graph-determined set of size \(C_1(c+1)\), with \(k\le8\). No designation flag is needed to select them. On a good group the actors see the same support, eligibility and switch key, and the activated parity pattern gives exactly half its size regardless of the support checksum.

For one graph and a fixed public frame, filling at most eight blank tags and their newly visible bits gives \(O(d^{16})\) extensions per key, since a tag and the at most two bits have \(O(d^2)\) possibilities. There are at most \(2d\) keys in a graph, so the dependency degree is \(O(d^{17})\). With \(u=\lceil(\eta c+1024)/8\rceil\ge128\), the exceptional activation bound is
\[
 \left(\frac{e C_1(c+1)}{u d^{1/3}}\right)^u
 \le d^{-u/4}\le d^{-32}
\]
for sufficiently large \(d\), uniformly in \(c\). In the gain range all \(B_0\) actors have \(l_v\le C-1\) and \(\bar b_0\ge T_h\). Test each of the two successful parities separately. For either test, the expected gain is at least \(\nu d^{2/3}/8\). Contributions grouped by key are independent, bounded by \(k\), and their total variance is at most \(k\) times the mean. The gain floor \(\nu d^{2/3}/16\) and total change ceiling \(4d^{2/3}\) have exponentially small failure probabilities by Bernstein. The local lemma therefore fixes the table simultaneously. The proof uses only comparisons to \(C\), so it is uniform for \(C=C_{\rm match}(d)\).

## 4. Interface with matching and loads

| True level | Survivor comparison before the last switch |
|---|---|
| \(l\le C-3\) | Both classes use the low table, with sparse support changes possible on either class. |
| \(l=C-2\) | \(F\) remains low with sparse changes. \(S\) sees \(l_v=C\), so at most one selected interval takes ordinary colors. No sparse support change occurs on \(S\). |
| \(l=C-1\) | \(F\) supplies its external aggregate after sparse changes. \(S\) is in the large-matching rule. |
| \(l=C\) | \(F\) supplies the hypothetical low aggregate before the \(E_0\) substitutions. There is no sparse support change on \(F\). \(S\) is in the large-matching rule. |
| \(l>C\) | Every survivor is on the large-matching side. |

Matched seats still on low lines receive no credit from the high transition. Sparse support gains at \(B_0\) enter only (B2). Positive high-side protected credits cannot be overwritten by the earlier sparse change since they use \(l_v>C\). They can be erased by the last switch, where the high-side polynomial credit tests apply. All comparisons keep the original lists, parities, denominators and grant programs, even when some actors ultimately choose another action.

At \(C-2\) the singleton record and apparent missing set determine the one eligible interval. A nonprivate extra contact of a singleton is covered by a match and does not alter the retained record. The octet estimate on the interval costs \((1/4-1/64)h+O(1)\). The former winning count on the complementary intervals is balanced to \(O(1)\), by ordinary alternation or the two endpoint cuts in packet groupings, and its grants have a bounded quota shortfall. This gives the second line of (B2) before debiting \(D_S\). In its range \(b\ge b_0\) is linear, precluding the bounded-discard preferred rule. The selected interval must already have been removed in the grant program, before its quotas and edits are computed. One pool loses at most \(3d/G\) labels and two overlapping pools at most \(6d/G\). Taking \(G\) after the fixed positive gate density preserves at least half the original linear pool bound.

At \(C-1,C\) the high transition has no random switch on \(F\). Its separate singleton test supplies \(s/4-c/8-2\epsilon d-o(d)\) on \(S\), and its other credited vectors have polynomially many possibilities. At \(C\) compare to the hypothetical free nominations, then debit only the substitutions that survive the last switch. The subset of \(E_0\) is fixed by the graph and earlier finite tables. Its retained count is bounded by
\[
 (1-\alpha)E_0+\omega\alpha E_0+O_K(R_\alpha).
\]
This is the needed scaling for the old aggregate after the \(E_0\) debit.

## 5. Dense switch and simultaneous tests

Partition physical seats into blocks of size at most \(K\) and label intervals into chunks of size at most \(K\), without splitting clusters. The union \(J\) of the actor's block and all required apparent singleton blocks has size at most \(k'=K(1+H_0K)\). With the boundary repair, in the chunk regime a true singleton at \(i\) sees \(U\cup\{i\}\). Its own block replaces the omitted singleton, so the union is identical for all singleton actors in a chunk. A free actor sees \(U\). Only doubleton promotions in a chunk met by \(U\) can change this union relative to its physical block's common choice, accounting for at most \(2H_0K\) actors. A representative must be chosen among the nonexceptional actors, with empty remaining groups omitted.

For a complementary chunk \(I\), the old winning nominations satisfy \(w_I\le s_I/2+O(1)\). The paired movable and nonmovable lists have at most two boundary splits each. The heavy-resource edit bound in lines 5521–95, together with the bounded other edits, gives at most \(w_I/2+\theta K+O(1)\) old granted winners. Therefore use the weight \(s_I/4+\theta K+O(1)\) at a single representative. The sum exceeds the guaranteed pre-switch comparison on the complementary intervals by at most \(O(\theta d+d/K+1)\), using their combined quota floor. This step needs a lower bound on the aggregate, even when the chosen flags reassign many grants. On an ordinary interval test its four checksum patterns directly.

At \(h\ge H_0\) the common alternating sign and the winning parity produce at most four old credit patterns, before the ordinary checksum. Its product representation uses an independent private bit at every participating label of each program. A queried address reconstructs its own program, and distinct programs have fresh factors. Conditional on all other rows each such sign is a fresh row bit times a fixed factor. Each observer of a resource is outside the participating labels. The large lists have to be exposed as fixed resources before applying the bounded-size dependence argument to the remaining closed flags, as required at lines 6925–40. No assertion of joint independence among the grants of the same alternating list is needed.

For free actors, test the ordinary and designated patterns. In a false packet use a physical-block representative carrying \(f_I/2+O(1)\), absorbing the bounded endpoint and promotion exceptions. Test the indicator of sparse changes in each relevant privacy class as well, which charges at most \(\alpha O(d^{2/3})+O_K(R_\alpha)\) on the zero-private class. The actual grant flags and packet signs need never be enumerated.

Fix all earlier finite tables and the new private-parts rule before drawing the last switches. For class \(i\) put \(p_i=q_{h+i}(b_0)\), so \(p_0=\alpha\ge p_1=\beta\ge p_2\). With \(e^{8k'\delta}-1\le\omega\), the \(8k'\) variation in \(b_0\) changes the probability by at most \(\omega p_i+2d^{-4}\), including the initial jump and final clipping. Group any one fixed class's test weights by the entire blanked key. There is a single independent trial per key, which may serve several actors or classes. The combined weight per key is bounded in terms of fixed parameters and the sum of variances is \(O_K(1+\alpha d)\). Bernstein with a sufficiently large fixed constant times
\[
 R_\alpha=\log d+\sqrt{(1+\alpha d)\log d}
\]
beats every needed inverse polynomial. Each key occurs in \(O_K(d^{2k'})\) graph extensions, so a polynomial family of tests per graph is allowed. Test all checksum choices of the earlier rules, including the \(2^{O(\log d)}\) private-parts patterns. Do not condition on a favorable checksum or a choice of flags. These tests require independence across keys only, never across seats belonging to a key.

## 6. Budget check

Writing \(Y\) for the stated lower comparison, the cost of the aggregate free-seat bound is \(\alpha c/16\), up to the additive and probability errors. The errors from the chunk and block weights can be made at most \(\nu d/400\) before multiplication by \(\alpha\), by first shrinking \(\theta\) and then increasing \(K\). The indicator totals of order \(d^{2/3}\) are sublinear. The probability errors use at most \(20\omega\alpha d\) in any one comparison. Thus (B5) follows in the form
\[
 (1-\alpha)Y+(\alpha-\beta)(Y_1+Y_2)
  +\alpha Z_0+\beta Z_1-\alpha(c/16+\nu d/100)
  -O_K(R_\alpha)-D_S .
\]
Here the two-private retention is bounded below using \(1-\beta\) and the sparse singleton losses are debited in full. Using \(Y_1+Y_2\ge s/4-3c/16-(1/4-\sigma)h-2\epsilon d-o(d)\), the \(c\) terms cancel since \(1/4-3/16-1/16=0\). The coefficient remaining on \(h\) is at least \(\alpha\sigma\). The gain \(\alpha b_0/2\ge\alpha(\nu d/8-O(1))\) pays the linear errors and leaves at least \(\nu\alpha d/16\). This gives (B6).

* For \(b_0>\nu d\) every key saturates for large \(d\), and (B3) alone suffices. Below \(\nu d/4-8k'\) both interventions are absent.
* In (B1), \(O_K(R_\alpha)\) is at most any fixed positive multiple of \(\alpha d\) plus \(O_K(\log d)\). The interpolated old margin \((1-\alpha)\Omega((\log d)^3)\) and the new linear margin absorb it uniformly.
* In (B2), a positive last-switch probability anywhere implies \(b_0\ge T_h+8k\) by the offset \(16(k+k')\). Hence the old margin already includes \(\nu d^{2/3}/16+\sigma h-O(1)\). If \(D_S>0\), then \(b_0\ge T_{h+1}-8k\). A full threshold step \(10\log d/\delta\) forces \(\alpha=1\) for large \(d\). Otherwise \(h\ge \nu d/(4W_*)-1\gg d^{2/3}\), so the combined \(\sigma h\) terms pay \(D_S\le4d^{2/3}\), including when no final switch can occur.
* Without a last switch or sparse singleton debit, the exceptional free losses consume at most \(c/16+1024\). The remaining \(3c/16\) and \(h/64\) permit fixed cutoffs independent of the later dense block size. The fixed low surplus and designation budgets must include this loss on the bounded supported programs. The preferred bounded-discard case has bounded \(b_0\), so neither change reaches it.

The zero-private comparison consequently introduces no further absolute loss beyond the stated two-unit allowance of the separate preferred case, once the cutoff is repaired.
