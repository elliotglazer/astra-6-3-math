# Matching-transition audit

I read the 8,152-line source of [run_coding_K2.tex](../run_coding_K2.tex) ending with the proof of the stronger endpoint. The line numbers below refer to that snapshot, with the matching record section starting at 2819. I did not edit the source.

## Verdict

I found one boundary convention that should be made explicit. The rule for the first count using the alternating grant sign must agree with the missing count on the **actor's view** in the final switch. With the convention below I found no further mathematical obstruction in the matching transitions, the new label selector or their interface with the ordinary-guess construction. The changes to the sparse indices and to the donor calculation preserve their error estimates.

My primary scope was lines 2819–4056. I traced the missing-count exits through 178–677, 1884–2818, the hypotheses and changes in 841–1883, the chunk condition at 5521–5595, and the corresponding finite-state conventions at 6800–7028. This is a finite-rule audit. It assumes the private-row estimates, the mask theorem and the forcing lemmas.

## Repairs and clarifications

**1. Resolve the equality case at H₀.** Lines 2510–2539, 2568–2581, 2676–2701 and 6925–6936 distinguish bounded and large missing counts. The text says “at larger missing counts” just after introducing H₀. If that is read as h > H₀, the argument at h = H₀ lacks the shared index for singleton credit estimates. A true singleton sees j = h + 1. The block enlargement is used only for j ≤ H₀. At h = H₀ the additional blocks would therefore be absent, while independent grant pairs on the winning list could still require control of a nonpolynomial family of credit patterns. The representative-seat estimate for a label chunk requires a common index on that chunk.

A sufficient replacement at 2510–2518 is

> Choose H₀ at least three larger than every editable, packet, preferred and designation cutoff. Use the bounded-count pairing and chunk estimates for true resource size h < H₀. Whenever h ≥ H₀, use one independent alternating sign on the winning list of each fixed program.

Use the same inequalities at 6929. For h < H₀ the singleton sees h + 1 ≤ H₀, as needed. For h ≥ H₀ its credits use the polynomial family from the ordinary nomination, the one alternating sign and the possible ordinary-checksum substitution. The free actors at h = H₀ can still use the enlarged index. The resources in question remain fixed in the lower experiment. This requires no change to k′, the quotas, or the fixed constants.

**2. Distinguish the two cutoff letters.** Lines 2971–2989 and 3005–3035 permit an optional cutoff on |T| strictly below β/2. The later τ in lines 3242–3245 equals 4β, so it cannot also serve as that optional cutoff. The proof actually uses the pre-cutoff color count (3387–3390), then applies the cutoff on U. This is valid. To avoid confusion, use τ₀ for the optional |T| cutoff and state at 3248 that only the unrestricted tests of the color lemma are needed. The label variant proves its own unrestricted tests.

**3. Specify the hole in a record.** The two sentences at 2843 and 2994–2996 should be retained together. A notation such as Rᵥ(X) for the actual observed record makes the convention unambiguous. It is the result of blanking v, computing S, and replacing both S and v by placeholders. An ordinary retained empty tag is distinct from a placeholder. In particular if v already carries the empty tag, Rᵥ(X) need not equal R(X). This distinction ensures the bounded multiplicity of the free-actor keys. The record LLL may impose tests only on attainable full records, with independent choices on all predicted key strings, including any unattained strings. The record uses raw tags, with no gate, sign, or mask indices.

**4. Minor counting points.** At 3283, 3860 and 3870–3875 the different meanings of a and b give the right identity after translation. It would help to state once that the low notation (b,a) is (a + b,r) in the scan notation. In the three-label variant (7897–7912), placing the extra label alone can leave two short clusters if the original pair list already has a short terminal cluster. Either place the label with that short cluster, leaving it unpaired, or allow two exceptional short clusters. This has only a bounded effect on the pool estimate and no effect on the transitions.

## Reconstruction of the matching record

Let W be the labels covered by the scan and let l = b + 2h. The apparent changes on blanking v are

| True role | Change in h | Change in b | Change in l |
|---|---:|---:|---:|
| F | 0 | 0 | 0 |
| S | 1 | 0 | 2 |
| B₀ | 0 | −1, 0 or 1 | −1, 0 or 1 |
| B₁ | 1 | −1 or 0 | 1 or 2 |
| B₂ | 2 | −1 | 3 |

The symmetric difference of the two occupied sets has size at most two at every prefix. On a matched actor with i private labels, those i labels remain in the old set alone, so the terminal increase in the size of the matching is at most 1 − i. This proves the required sharper bound for B₁.

At B₁, one private discrepancy is frozen and the other discrepancy follows one alternating chain. If the last changed decision loses a match, or there is no decision after v, no old S can have been matched. Matching an old S introduces a private discrepancy and stops the chain at a gain. Thus for change +1 in l, the simulation on the old retained tags is exact. A unique uncovered label in the simulation cannot be concealed on an old S, since its carrier would then add both it and the carrier's private label. This proves the erasure test. If the nonprivate endpoint occurred only at concealed S seats apart from v, its first later carrier would take it in the new matching, giving the wrong terminal type. Hence v belongs to T.

On every candidate in T the same scan erases v and at most one other position. An old unmatched erasure requires a unique remaining carrier of the nonprivate endpoint. An old matched erasure needs an earlier new match taking that endpoint. Both cases cannot occur together. The first erased old matched seat is v, which identifies the candidate from its prediction at fixed original record. For F there are at most two further erased seats, and at most three proposing seats can have a common predicted key. All inverse degrees used here are polynomial. Interior changes affect no apparent private-pair status except through subsequently erased endpoint occurrences. The bounds of six and ten in 3169–3174 are safe.

At change +2 on B₁ the chain ends in a gain. A lost old match after v shares an endpoint with its preceding new match, which had to be retained since an old S would end the chain there. A gain from old F can lose only one of its repeated endpoint incidences on the record. A terminal gain from old S shares an endpoint with a retained lost match unless it is the first gain. In this last case the new gain is apparently private exactly when v was. These are precisely the cases needed for Uᵥ = U. This equality cannot be replaced by an arbitrary constant error at the first mixed level.

## Label intervals and switch estimates

On full records V is exactly the union of missing labels and singleton labels. At a true S the observed missing set is M ∪ {i}. Thus Π(N) = a(R) singles out the whole interval of residue a(R) − Π(M), provided the common cutoff holds. No one needs to recover i from N for that instruction. The octet coloring on one interval can be combined with all other intervals by XOR because each unchanged interval contributes a fixed translation.

For v in T the unique endpoint disappears from the predicted record. For any M ⊆ V, the proposed set M ∪ {xᵥ} is therefore a subset of V at the predicted record, even when the prediction will not be used. The independent residue and translation give success probability 1/(4G). The keys remain distinct independently of M. The mean is at least βd/(8G) and the failure probability at the threshold βd/(16G) is at most exp(−βd/(64G)). The M union has entropy at most ζd log(6/ζ). Taking ζ log(6/ζ) < β/(128G) and grouping all these tests into one event per record preserves polynomial dependency. At a free actor the correct residue is Π(M) for every such actor. The free bound uses only G single-residue tests.

For l = C − 1 and p > 0, the branch U > t_{h+1} + 20 ensures that the +1 candidates pass the actual cutoff even if U falls by ten. When this branch fails, e > κd. If c < κd/4, at least κd/2 one-private matches remain, and at most U ≤ τd + 20 can be +1 candidates. Thus there are enough +2 candidates. In the color branch the two discarded classes cost less than 2ρ* d, whereas the simultaneous color count was 4ρ* d. When h > ζd one need not use this count at all. The free probabilities and debit are zero at this mixed level, and (1 − p)(YΣ − Q) + ph/4 ≥ h/16 − K pays 4εpd and the sublinear terms for ε ≤ ζ/10⁴.

For l ≥ C the +1 case on B₁ loses at most ten units of U but saves twenty in the threshold, so its switch probability is at least p up to the e error. The +2 case has the exact U identity above. In the early h range the t-step has size L + 100. A changing free P term or a nonzero ordinary free debit implies p = 1 and U ≥ τd/2 − 6. The error (24/L + 4/G)d is less than τd/1000.

In the terminal range the square-root discrepancy is at most 46/L. After summing and using N ≤ 2d, the displayed 200d√p/L + 5000d/L² bound follows. The first summand is at most τpd/1000 + 10⁷d/(τL²). With L ≥ 10¹²/τ², G ≥ 10⁹L/τ and h ≥ τd/(3L), the residual terms including 4d/G fit inside h/1000. Hence the error cannot consume the terminal h/16 term. For l = C − 1 no terminal error of this kind is needed.

The retained mass in (3) uses q ≤ p on F and p on S, up to the stated errors. Protected lines can cost O(pK) in the mean, since the comparison uses only a thinned probability p on one-private matches even when their actual probability is larger. At l = C debit E₀ once from the hypothetical free total. At the final B₀ switch the debit is charged only on the substitutions still present, as in 2725–2734. This is essential when only an aggregate F credit is available. The separate S estimate uses no unknown free pattern and the interval cannot change an S at l ≥ C − 1.

## Sparse-rule interface

The ordinary primary argument must retain the conservative value b − 1 on all matched seats. The new scalar on an observed line is min(h′ − 2, b′ + 2h′ − C − 2). On F,S and private pairs the conservative indices are respectively min(h − 2, l − C − 2), min(h − 1, l − C) and x = min(h,l − C + 1). On B₀ and B₁ the conservative value is no smaller than the F index minus one. Actual additions over the conservative table occur only at discarded actors. The F offset from x is two or three. The S rate is constant within a block, which is all the mean cancellation requires.

The worst enlarged index with b + 1 everywhere is at most x + 2. The apparent index is within four of x. Thus the ordinary perturbation estimate costs at most O(M/log d) from the gate, with M of order (log d)^{7/2}, still o((log d)³). The projection needs the same external graph and interior support. Neither the key multiplicities nor the variance bounds increase. In the donor calculation deleting a singleton raises x by one or two, with the same total change for any pair of such deletions at a fixed graph. Hence the factor is common in the two-deletion test. The proposed enlarged gate covers 2t steps and vanishes at the mixed levels.

For the imbalance adjustment y = min(h,(l − C)₊) is between x − 1 and x. The apparent y increments on S and on private pairs are in [1,2] and [1,3]. Other discards can decrease it by at most one. Convexity on the unsaturated part of the square gives the same lower comparison by one-step differences. The variance estimate with y + 3 costs O((log d)²) per block when the current square is zero. It remains absorbable by the ordinary derivative or the full imbalance surplus otherwise. At l = C − 1,C all free probabilities vanish. The external free deficit c/16 + O(1) is compatible with the original c/8 singleton deficit, leaving c/16. At l = C − 2 only singleton positions can be changed among survivors, exactly on the one interval. At smaller l no survivor changes. Extra activity on matched seats at those lower levels can be credited zero.

## Parameter order and other exits

1. Freeze the absolute octet and endpoint losses and the sparse-support exception allowance first. Increase the low thresholds in their stated order. The printed values near 229 are the starting nomination lemma values. They do not by themselves absorb the later fixed costs. At the lower interval boundary the residual h coefficient is 1/64, and after the free debit the residual c coefficient is 3/16. For bounded h the matching count there grows linearly, so no preferred small-discard program meets the selector. For h beyond the low cutoffs the ordinary cofactor is sufficient. If r ≥ 2m + 40, then m/2 + r/4 − 10 ≥ m and the first-scan exit already pays Q.
2. Choose the gate fraction and fixed low pools using the weakened lower bounds. With the tournament fixed, the low condition on a + b follows from a + b ≤ 3β₀d + Oₘ(1), so β₀ can be taken sufficiently small. Next fix g₀, δ and then κ for the sparse construction with β = β₀. Its κ can be arbitrarily smaller than β₀. The later β = τ/4 is a different parameter. For h ≤ (log d)²⁴/2 the lower estimate b ≥ C − 1 − 2h implies b ≥ β₀d for large d. When r + h + c exceeds that threshold, (r + h + c)/16 dominates O((log d)²³) changes.
3. Now choose the fixed L of 3242, then G large enough for both the numerical inequality and the two-interval pool loss 6d/G. One can round interval boundaries between fourteen-label clusters at an additive constant cost to sizes, because G is fixed before d. Set ν = τ/(10⁸G), then choose ζ and decrease ε to meet both the large-h bound and 2ε < 10⁻⁵ν. The per-chunk edit fraction, physical block sizes and rounding constants can follow. The larger auxiliary quota in the chunk interpolation enters only its internal proof. The initial menu bounds need no enlargement.
4. The support threshold T_j rises by W* until saturation. If singleton support losses occur and the step is full, b₀ ≥ T_{h+1} − 8k forces α = 1 because W* = 10 log d/δ. Otherwise h ≥ νd/(4W*) − 1 dominates d^{2/3}. Hence the last h exit in 2807–2817 covers the whole partial step as well as saturation. The same argument works with the H₀ convention above.

## Independent finite checks

I enumerated 523,792 canonical tag sequences with six positions and up to six labels, allowing tags of size zero, one or two. The recursion permits old labels and the next one or two unused names at each step, introducing names in order of first appearance. Simultaneous introductions may duplicate an isomorphism class. For each sequence I rescanned after blanking each position and checked the role changes, identification of S and free records, the prediction at every +1 B₁, the exact +2 U identity, the F and T multiplicity and erasure bounds, and distinctness of the predicted keys on T. No check failed. I also checked 150,000 random twelve-seat, twelve-label sequences.

I tested all eight possibilities for role and greedy count change in the table above over 0 ≤ h ≤ 200 and −1 ≤ l − C < 500. All 805,608 tests of the two indices, the visible cutoffs and their increments passed. The observed maximum ordinary deviation was four and the maximum imbalance increment was three. I independently read the 255 octet entries and checked all 256 masks against the five displayed rows. The smallest mean slack over nonempty sizes in (O) is 3/16. These computations supplement the arguments above.

