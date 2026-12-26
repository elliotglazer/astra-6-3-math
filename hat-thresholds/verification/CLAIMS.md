# Claim and application inventory

This ledger follows the [manuscript](../manuscript/hat-thresholds.pdf). The source links lead to the relevant statement or proof block. Each entry gives its inputs, the checks linking them to the assertion, and the immediate uses recorded in this inventory. Foundational conventions apply throughout. See [sources](SOURCES.md), [computations](COMPUTATIONS.md), [findings](FINDINGS.md) and the [assembled review](REVIEW.md).

## The spectrum and the obstruction

[I01](#i01) · [I02](#i02) · [I03](#i03) · [I04](#i04) · [I05](#i05) · [I06](#i06) · [I07](#i07) · [I08](#i08) · [I09](#i09) · [I10](#i10) · [I11](#i11) · [I12](#i12) · [I13](#i13) · [I14](#i14) · [I15](#i15) · [I16](#i16) · [I17](#i17)

### I01

[§1 (p. 1)](../manuscript/hat-thresholds.tex#L77) · [Eq. 1.1 (p. 2)](../manuscript/hat-thresholds.tex#L134) · [Eq. 1.2 (p. 2)](../manuscript/hat-thresholds.tex#L178)

Inputs include ZFC.

Strategies act on ordered visible tuples and output a partial function of exactly the required size. With scores in a finite chain the extrema exist. Distinct parity targets at fixed positions realize one point per block of $2^h$, so the minimum team size exists. On the $2^n$ orientations of any single deal, paired by the hidden stack at each seat, at most half score there. This bounds the mean even for a finite list. Removal fixes one stack for all surviving players and loses at most its point. These facts settle $h=1$ and identify unit score increments with first attainment.

Used in [G13](#g13), [G20](#g20), [I04](#i04), [I10](#i10), [I17](#i17).

### I02

[Result 2.1 (p. 4)](../manuscript/hat-thresholds.tex#L264)

Inputs include ZFC.

Each candidate upper function defines a closed set of columns by intersecting closed inequalities. The finite-depth cylinder covers decrease to those sets. Differences for successive finite unions give positive means on the clopen algebra. Enlarging the covering sets with summable error and using a finite subcover shows that the masses sum to one. This step prevents loss of mass at infinity. The sum of the weighted centered upper functions converges uniformly and dominates zero. Positivity on any cylinder contradicts the zero means of partial sums.

Used in [I03](#i03).

### I03

[Result 2.1 (p. 4)](../manuscript/hat-thresholds.tex#L264)

Inputs include [I02](#i02).

Equality in the positive mean gives equality off a clopen set of zero mass for each selected index and each fixed row. Taking the union of two such exceptions at a time gives the displayed distance formula. Its right side tends to zero by uniform control of the tail. A finite range and at most $b$ coordinates imply uniform separation by the minimum nonzero value difference times $2^{-2b}$, with the constant family immediate. Local constancy and compactness give a finite partition. The remaining double average is on finitely many bits and gives equality at every point. No step averages an arbitrary strategy as a function of its inputs.

Used in [I04](#i04).

### I04

[Result 2.2 (p. 5)](../manuscript/hat-thresholds.tex#L333)

Inputs include [I01](#i01), [I03](#i03).

With $2w+1$ seats and two predictions, the last $2w-1$ seats contribute at most $w-1/2$ on average. The first two fractions have finite range, at most $2L$ coordinates per section, and fair mean $1/4$ in the hidden coordinate. Center with opposite signs. Equality forces the third player to score on one orientation at every view. Giving that stack opposite parity at the selected positions defeats both orientations, including at $w=1$. Truncation and idle players give all $h\ge2$.

Used in [I05](#i05), [I10](#i10).

### I05

[Result 2.3 (p. 5)](../manuscript/hat-thresholds.tex#L363)

Inputs include [I04](#i04).

An inclusive initial segment of the CH order embeds in the naturals. Both maxima survive omission of any actual survivor, even with tied stacks, by the seat order. Inverting the second cutoff gives a common finite set containing the survivors. Repetition is of a whole column vector, so each stack is constant on the chosen positions, with the constant allowed to vary by stack. Copy and complement guarantee a point per pair.

Used in [I10](#i10).

### I06

[Result 2.4 (p. 6)](../manuscript/hat-thresholds.tex#L397)

Inputs include [A13](#a13), [A12](#a12).

Below a fixed condition countably many labels suffice for each ordered view, since maximal antichains are countable. Take the finite union over orders and omitted seats. To get $N$ free labels, choose one outside the forbidden sets on $\aleph_{N-1}$ labels and use induction with this label fixed. The base avoids a single countable set. The antichains now miss the entire row of the responding player.

Used in [I07](#i07).

### I07

[Result 2.4 (p. 6)](../manuscript/hat-thresholds.tex#L397)

Inputs include [I06](#i06).

Decisions for the finitely many parameter tuples must coexist. Within one visit enumerate defaults on exactly the previously recorded positions. Fresh bits on a row are fixed only at its current parameter value. They remain fixed for this visit and do not affect any earlier condition. Later fill queried positions with no exceptions. Predictions are invariant under changing the hidden row because the antichain member giving the decision is contained in every such variant. For each row at most $h$ values override a queried bit, giving total error $Nh/a<2^{-h}$. Integrality rules out every trial beating the benchmark.

Used in [I10](#i10).

### I08

[Result 2.5 (p. 7)](../manuscript/hat-thresholds.tex#L481)

Inputs include [A13](#a13), [A11](#a11).

At a finite successor index CH gives $\lambda^\omega=\lambda$. Two conditions can be made compatible by flipping finitely many bits, so integer claims are decided at the top. A name enumerating at most $\lambda$ reals is covered by a ground support of that size. In the full extension choose an old strategy for each inclusive initial segment. Finite deals in that segment were already in its subextension. Omitting the greatest stack, with seat ties, gives one extra player as an upper bound.

Used in [I09](#i09), [I10](#i10).

### I09

[Result 2.5 (p. 7)](../manuscript/hat-thresholds.tex#L481)

Inputs include [I08](#i08).

Close $\lambda$ labels through $\omega_1$ stages under output supports for all tuples of nice names. At each step there are at most $\lambda$ such tuples. Every final name already occurs earlier by countability of its support. In the subextension evaluate the chosen antichains. Any failure of functional agreement or of the score on a particular finite tuple persists to the larger extension. This reflects the strategy on all subextension stacks and gives monotonicity.

Used in [I10](#i10).

### I10

[Result 1.1 (p. 1)](../manuscript/hat-thresholds.tex#L112) · [Result 2.5 (p. 7)](../manuscript/hat-thresholds.tex#L481)

Inputs include [I01](#i01), [I04](#i04), [I05](#i05), [I07](#i07), [I08](#i08), [I09](#i09), [A10](#a10), [A13](#a13).

The CH preparation adds no reals. The first Cohen extension preserves CH. At index $N=2^hw-1$ the fair score at $N$ is $w-1$ after rounding down. The steps between these endpoints skip no integer. For standard $h,w$ this proves a finite disjunction, so consistency of the ground theory suffices to pick a consistent disjunct. The Boolean translation gives the desired single sentence. No simultaneous prescription is asserted.

Used in [G23](#g23).

### I11

[Result 3.2 (p. 8)](../manuscript/hat-thresholds.tex#L580) · [Result 3.3 (p. 8)](../manuscript/hat-thresholds.tex#L592)

Inputs include [A01](#a01).

A uniform positive gap exists since the finite list's score range is finite. Choosing independent binary maps, Hoeffding and the displayed union bound handle every bit and word on distinct colors, including the vacuous case $q<k$. After fixing the other maps, the local positions and bits are fixed. Repetitions gain at most $1/2-2^{-k}$ above the baseline with the same slack. Listing all pairs and all joint choices gives the claimed positive fraction with length polynomial in $1+\log q$.

Used in [I12](#i12), [I17](#i17).

### I12

[Result 3.4 (p. 8)](../manuscript/hat-thresholds.tex#L640)

Inputs include [I11](#i11).

Each group encodes all inner entries on one part by color or failure. A matching pair of words agrees at every successful coordinate, and the number there is at least $\gamma_1 L_1$. Union uses distinct parts. A box can compute the two inner lists without its coloring and the outer pairs without its group. The product length remains polynomial in $1+\log q$ since $\log q'=PL_1\log(q+1)$. Doubling then truncation reaches any fixed length.

Used in [I13](#i13), [I17](#i17).

### I13

[Result 3.5 (p. 10)](../manuscript/hat-thresholds.tex#L725)

Inputs include [I12](#i12).

Nonzero distinct vectors distinguish all pairs. Removing a pair changes each syndrome by an element of its own binary line. Good entries pass everywhere, and any nonzero syndrome restricts acceptance to one pair. Both partners know the box list and the omitted syndromes from outside the pair. On good entries the recovered differences test only the first sum bit, giving exactly one point at opposite targets and zero or two at equal targets.

Used in [I14](#i14).

### I14

[Result 3.5 (p. 10)](../manuscript/hat-thresholds.tex#L725)

Inputs include [I13](#i13), [A01](#a01).

For any prescribed $U$ pairs the chance of a thin box in one assignment is at most $1/16$. Independence across $T$ assignments gives failure at most $2^{-T}$, summable over at most $m^U$ sets. Hence at most $U-1$ pairs have too few good entries, and the accepted bad fractions sum to at most $p$. Reduction modulo the retained length costs at most a factor two since $N\ge TL$. The loss table handles empty lists and is determined by this side's full deal. The size $N$ is polylogarithmic and at least $2pL$.

Used in [I15](#i15).

### I15

[Result 3.6 (p. 10)](../manuscript/hat-thresholds.tex#L784) · [Eq. 3.1 (p. 10)](../manuscript/hat-thresholds.tex#L800)

Inputs include [I14](#i14).

On each side the extra partition has $p$ boxes with $cN^2(N-1)$ distinct pair roles apiece. It fits eventually with the parameters fixed before $m$. At least one box wins. A mistaken pair accepts a bad entry. There are at most $pL$ such pairs, each enabled only once. Thus the loss table plus twice their count has mean at most $c$, and uses no input from the other side.

Used in [I16](#i16).

### I16

[Result 3.6 (p. 10)](../manuscript/hat-thresholds.tex#L784) · [Eq. 3.2 (p. 11)](../manuscript/hat-thresholds.tex#L854)

Inputs include [I15](#i15).

Total surplus covers total deficit. Integer unit allocation sends at most $c$ from each source. Every active transfer has nonzero direction $s+t$. The omitted sum is one of its endpoints exactly when the full index is. Equal targets give two points on receipt and none on sending if the pair has found the first good entry. Only enabled mistaken pairs can invalidate the accounting. Two units cover the entire possible error even in a losing box. Each side sees the other side's unmodified table and index, avoiding circular definitions. One winning box gives the intended receipt and each other box costs at most $c$. Summing cancels the tables at their actual arguments.

Used in [I17](#i17).

### I17

[Result 3.1 (p. 7)](../manuscript/hat-thresholds.tex#L551) · [Result 3.7 (p. 12)](../manuscript/hat-thresholds.tex#L944) · [Result 1.3 (p. 2)](../manuscript/hat-thresholds.tex#L149)

Inputs include [I01](#i01), [I11](#i11), [I12](#i12), [I16](#i16).

Without a witness, singleton lists and parity teams give equality with the rounded fair value. With a witness, ignore at most three extra seats and absorb finitely many small teams. The alternatives conflict at large $n$ for $h=2$. Minimality at $n-1$ and the upper bound at $n+R$ imply $R\le n-2w\le2C_h-1$. This is an internal bound for each fixed $h$. The separate external scheme for all standard lengths is finitely consistent by the prescribed-run theorem.

Used in [G23](#g23).

## Finite construction

[F01](#f01) · [F02](#f02) · [F03](#f03) · [F04](#f04) · [F05](#f05) · [F06](#f06) · [F07](#f07) · [F08](#f08) · [F09](#f09) · [F10](#f10) · [F11](#f11) · [F12](#f12) · [F13](#f13) · [F14](#f14) · [F15](#f15) · [F16](#f16) · [F17](#f17) · [F18](#f18) · [F19](#f19) · [F20](#f20) · [F21](#f21) · [F22](#f22) · [F23](#f23) · [F24](#f24) · [F25](#f25) · [F26](#f26) · [F27](#f27) · [F28](#f28) · [F29](#f29) · [F30](#f30) · [F31](#f31) · [F32](#f32) · [F33](#f33) · [F34](#f34) · [F35](#f35) · [F36](#f36) · [F37](#f37) · [F38](#f38) · [F39](#f39) · [F40](#f40) · [F41](#f41) · [F42](#f42) · [F43](#f43) · [F44](#f44) · [F45](#f45) · [F46](#f46) · [F47](#f47) · [F48](#f48) · [F49](#f49) · [F50](#f50) · [F51](#f51) · [F52](#f52)

### F01

[§4.2 (p. 13)](../manuscript/hat-thresholds.tex#L1048) · [§5 (p. 15)](../manuscript/hat-thresholds.tex#L1217)

Inputs include ZFC.

Blanking a survivor preserves the first maximizer at every step, including tie priorities. In the second scan that actor never added a pair. Discarded labels are public to survivors. Counting matched, singleton, repeated and absent labels gives both balances. The local $b,a,t$ in §5 are $a+b,r,s$ of §4.

Used in [F02](#f02), [F11](#f11), [F17](#f17), [F19](#f19), [F50](#f50).

### F02

[Result 5.1 (p. 16)](../manuscript/hat-thresholds.tex#L1289)

Inputs include [F01](#f01).

Inversion parity after deleting an unmarked seat differs by its two ranks modulo two. At a marked pair either deletion moves the remaining marker to the same singleton position or promotes the same third member. The two additional permutation signs agree. Alternation gives the global discrepancies and at most three on a block of singletons, including displaced pivot mates.

Used in [F03](#f03), [F04](#f04), [F05](#f05), [F09](#f09), [F30](#f30).

### F03

[Result 5.1 (p. 16)](../manuscript/hat-thresholds.tex#L1289)

Inputs include [F02](#f02).

An open candidate must point to every other missing label and is unique. A genuine singleton reconstructs its true profile. Each packet guesses opposite parities on its twins without using the omitted sign. For the four and three packets respectively the XOR of the winning bits equals total parity. Complementation preserves the first XOR and reverses the second, forcing a common winner on a shared full cluster.

Used in [F04](#f04), [F05](#f05), [F07](#f07), [G15](#g15).

### F04

[Result 5.1 (p. 16)](../manuscript/hat-thresholds.tex#L1289)

Inputs include [F02](#f02), [F03](#f03).

At closed missing sets only genuine singleton exceptions occur. At the preferred parity every free actor wins and at most $2b+a+h+c$ labels lack mates. Treat displaced pivot mates as a pair, using ordinary alternation at $h=H-1$. Otherwise a closed mate is correct or the two open mates are opposite. This gives the weighted surplus.

Used in [F06](#f06).

### F05

[Result 5.1 (p. 16)](../manuscript/hat-thresholds.tex#L1289)

Inputs include [F02](#f02), [F03](#f03).

A false open candidate can move at free seats or on entire eligible blocks of singletons. Charge at most $2(C+1)$ doubleton actors. Pair ranks with the first on the specified side or group them by fours. Away from fixed markers the moving rank cycles at free seats. For singletons the marker union is fixed and the insertion rank cycles. Excluding endpoints, boundaries and eight positions near each other insertion costs a bounded amount independent of $q$ and the bits.

Used in [F06](#f06), [F30](#f30), [F34](#f34), [G15](#g15).

### F06

[Result 5.1 (p. 16)](../manuscript/hat-thresholds.tex#L1289)

Inputs include [F04](#f04), [F05](#f05).

One reversal can lose half a point from the pivot pair. For the larger discard range the apparent free rank and size miss at most one partner, so the cutoff with increments zero or one misses its target by at most one. A different missing set loses at most one singleton. At $h=H$ or $c=C+1$ distinguish closed from open, charging open boundary profiles to (J). Outside (J) the slack absorbs even the larger cutoff loss when $c>C$.

Used in [F07](#f07), [F28](#f28), [F30](#f30).

### F07

[§5 (p. 15)](../manuscript/hat-thresholds.tex#L1217)

Inputs include [F03](#f03), [F06](#f06).

Pair movable and remaining winners separately before any change. The even first list leaves at most one unpaired winner overall. A predecessor change affects a closed singleton outside the movable list. Thus the preferred demotions and bounded promotions have the stated rounding losses. Omit the last possible singleton when its grant has no suitable face.

Used in [F08](#f08), [F32](#f32), [M21](#m21).

### F08

[§5 (p. 15)](../manuscript/hat-thresholds.tex#L1217)

Inputs include [F07](#f07), [A01](#a01).

A winning address including the predicted sign at a fixed true label recovers the program. At an open observer all child nominations need at most its gate and predecessors, and the movable list uses common predecessors only. At closed observers movable winners are independent of the hidden bit. A tournament covers every union of two bounded missing sets by a predecessor block. Concentration on the finitely many blocks precedes deletion of possible bad clusters, giving simultaneous linear lists and intersections after trimming. Fix the block count before the gate probability and the small-discard threshold last.

Used in [F27](#f27), [F52](#f52), [G15](#g15), [M22](#m22).

### F09

[Result 6.1 (p. 21)](../manuscript/hat-thresholds.tex#L1731)

Inputs include [F02](#f02).

Temporarily inserting a singleton leaves the genuine singleton's cut unchanged. Eligibility is exactly the side picked by the total label XOR. Each side has weight at least half minus three, and singleton bit classes alternate by the permutation minor calculation. Free seats have a common XOR and can be counted separately by side at the two target parities.

Used in [F10](#f10).

### F10

[Result 6.1 (p. 21)](../manuscript/hat-thresholds.tex#L1731)

Inputs include [F09](#f09).

Pure pairs gain three at both positions, heavy markers gain three at the hole and one at the third occurrence. Compare the three displayed cuts. Common surviving slots give opposite pairs. Crossing heavy triples remove consecutive pairs from the reference list. Zero-weight holes raise half-weight by two and split into two end segments and at most three gaps, including the equality cases. Distinct remaining marker prefix weights give at most $7/2$ further loss and eight in all.

Used in [F19](#f19), [F50](#f50).

### F11

[Result 7.1 (p. 24)](../manuscript/hat-thresholds.tex#L1951)

Inputs include [F01](#f01).

A later edge taken on just one side uses a differing endpoint. Blanking thus changes at most two covered labels per prefix, two discards per block and four singleton labels. Tracking privacy bounds apparent $j$ by $j+1$ and gives the stated offsets of $x$, including the one-private case.

Used in [F12](#f12), [F20](#f20), [F29](#f29), [F33](#f33), [F37](#f37).

### F12

[Result 7.1 (p. 24)](../manuscript/hat-thresholds.tex#L1951)

Inputs include [F11](#f11).

Replacing visible imbalances by true values in the clipped square costs $O(A_0LRH/t)=o(1)$ overall. The common upper probability allows use of the block deficits. Singleton terms cancel, private pairs gain a forward difference and other discards cost at most a backward difference. At $j=C-1$ free actions never switch, so their aggregate credit suffices.

Used in [F13](#f13).

### F13

[Result 7.1 (p. 24)](../manuscript/hat-thresholds.tex#L1951)

Inputs include [F12](#f12), [A01](#a01), [A02](#a02).

Choices are independent by seat and omitted graph. Fix the graph, original vector and ordinary syndrome. Variance is bounded by total switch probability. Polynomially many completions per line allow the local lemma with sufficiently high tail exponent for both score and switch counts. The syndrome multiplies list size by at most four.

Used in [F14](#f14).

### F14

[Result 7.1 (p. 24)](../manuscript/hat-thresholds.tex#L1951)

Inputs include [F13](#f13).

Large $r+h+c$ pays for all switches since $LR^2=o(H)$. Otherwise the label surplus is $o(t)$. Below half saturation convexity and private pairs pay rounding, except $O((\log d)^2)$ at zero. At higher rates $LR^2t/d$ dominates $LR+L^2$. Failure of the balanced case forces a block with zero cutoff, whose forward difference also pays at $x=0$ upon fixing $A_0$ large enough.

Used in [F25](#f25).

### F15

[Result 8.1 (p. 27)](../manuscript/hat-thresholds.tex#L2166)

Inputs include ZFC.

Separate the two averages into identity, negative contact differences and singleton moves. Multiplying the truncated inverse in order gives (D2). Label erasure preserves eligibility, and contact erasures commute with it and the coefficients. A nonzero difference needs support a union of full carrier sets. With $n$ linear, few contacts and length at most $2t=o(d)$, the geometric majorant gives the local sup bound, also for perturbations.

Used in [F16](#f16).

### F16

[Result 8.1 (p. 27)](../manuscript/hat-thresholds.tex#L2166)

Inputs include [F15](#f15).

The two moves select distinct original singleton labels. Pairs outside the tuple support have identical coefficients. Apply (D1) on the remaining subset for each contact deletion. Pairs meeting the support cost at most $4rdM$ before normalization. Division by at least $n^2$ and the double geometric sum give the displayed error.

Used in [F17](#f17).

### F17

[§8 (p. 26)](../manuscript/hat-thresholds.tex#L2140)

Inputs include [F16](#f16), [F01](#f01).

Erasing survivors' contacts preserves the matching and absence count. Erasing two of their singleton labels raises that count by two, giving a common cutoff for the pair sum. The observed free count gives exactly the required denominators except at at most $3c$ positions, charged by clipping. Freeze the other observed parameters and use the local sup estimate. The availability cutoff makes all contributions vanish for small blocks.

Used in [F18](#f18).

### F18

[§8 (p. 26)](../manuscript/hat-thresholds.tex#L2140)

Inputs include [F17](#f17), [A01](#a01), [A02](#a02).

The enlarged cutoff covers all deletions in the inverse. Each signed correction is bounded by a quarter of the rate so the four probabilities are nonnegative and sum to that rate. Free actors score in either box and singleton actors in the bit-selected box, giving (D4) including lost ordinary lines. Independent choices per omitted graph have total variance $O(M)$ and polynomial dependency, hence simultaneous error $o(L)$ and $O(M)$ changes.

Used in [F23](#f23).

### F19

[Eq. 9.1 (p. 31)](../manuscript/hat-thresholds.tex#L2531) · [Eq. 9.2 (p. 31)](../manuscript/hat-thresholds.tex#L2590)

Inputs include [F01](#f01), [F10](#f10).

Blanking a cross-block label in the role calculation leaves the global singleton class unchanged. Anonymized private pairs always discard. A later block's support suffices to recover earlier roles because any unresolved occurrence confined to an earlier block cannot be matched later. Distinct covered labels on the extra locally unique pairs give $g_J\le f_J$. Repeats cost at most $2e$ in reverse. Block sizes force two large blocks, so under balance the earlier one gets full weight.

Used in [F20](#f20), [F24](#f24).

### F20

[Eq. 9.3 (p. 32)](../manuscript/hat-thresholds.tex#L2608) · [Eq. 9.6 (p. 32)](../manuscript/hat-thresholds.tex#L2667)

Inputs include [F11](#f11), [F19](#f19).

Assignment in a block uses only later blocks. Inserting a private pair is exact at true private pairs and increases their count by at most three. The conservative discard count agrees on survivors and private pairs. Additional actual choices sacrifice no original credit. Expanding the parity indicator over signs separates ordinary and high fluctuations with both minus signs in (9.6). The scalar parameters need no reconstruction of the later matching.

Used in [F21](#f21).

### F21

[Eq. 9.7 (p. 33)](../manuscript/hat-thresholds.tex#L2691) · [Eq. 9.8 (p. 33)](../manuscript/hat-thresholds.tex#L2699)

Inputs include [F20](#f20), [A01](#a01), [A02](#a02).

Thresholds indexed by projection and seat couple neighboring parameters. With fixed $b$ only boundedly many assignment boundaries move a bounded distance, and the sum of other probability changes is $O(K/d)$. Varying $b$ gives variance $O(L)$. Unordered pairs of erased labels retain distinct supports, giving a tail exponent of order $d^{1.8}/K$ before taking all subsets in one event. Drift groups contain at most six preimages with coefficients $O(1/d)$. Both full weight vectors are fixed before sampling. Reversing boundedly many erasures has polynomial cost in the projected space, so the local lemma applies.

Used in [F22](#f22), [F23](#f23).

### F22

[Eq. 9.9 (p. 34)](../manuscript/hat-thresholds.tex#L2775)

Inputs include [F21](#f21), [A01](#a01), [A02](#a02).

A uniform offset covers negative increments. Replacing observed counts and skipping primary lines costs $o(L)$ in total. On private pairs the denominator cancels their count or the array is zero. Elsewhere use unit weights at the winning target and original credits at all four targets. With primary tables fixed, independent secondary choices have variance $O(M)$ and polynomial dependency. Both count and score round within $o(L)$.

Used in [F23](#f23).

### F23

[Result 9.1 (p. 30)](../manuscript/hat-thresholds.tex#L2493) · [Eq. 9.6 (p. 32)](../manuscript/hat-thresholds.tex#L2667)

Inputs include [F18](#f18), [F21](#f21), [F22](#f22).

Contacts are repeated labels and every ideal singleton occurs only in the helper block. The double deletion estimate applies at fixed parameters, and a true survivor knows $b$. The sharper perturbation bound gives $O(\log d)$ throughout the inverse. Both signed corrections now cancel the same fraction of (9.6). When that fraction is below one the remainder is $o(L)$. Neither correction acts close to the cutoff.

Used in [F24](#f24), [F45](#f45).

### F24

[Result 9.1 (p. 30)](../manuscript/hat-thresholds.tex#L2493)

Inputs include [F19](#f19), [F23](#f23).

Original credits retain positive coefficients. The unsigned helper rates cancel the nominal means within each class. Total imbalance costs $O(K/d)$ times total slack plus $O(KT/d)$ per block. For small $h$ the earlier large block gains at least $\beta L/(12g_0)$, otherwise use the absence surplus. Small enough $\kappa$ absorbs the failed private pairs. At $j=C-1$ the free rate is zero and the single aggregate bound suffices.

Used in [F25](#f25), [F45](#f45).

### F25

[§9 (p. 30)](../manuscript/hat-thresholds.tex#L2431)

Inputs include [F14](#f14), [F24](#f24).

Sixteen outcomes suffice before the switch. The separate deficits and override count supply (I1), and the balanced estimate supplies (I2). If slack is small then $b\ge\beta d$ and subtracting repeats and one block still leaves at least $\beta d/2$ private pairs. This gives the unconditional large-matching estimate for few repeats with all visible subthreshold actions intact.

Used in [F46](#f46).

### F26

[Result 10.1 (p. 36)](../manuscript/hat-thresholds.tex#L2937)

Inputs include [A01](#a01), [A02](#a02).

The printed digits give all differences on the eight-cube. See computation C01. Inserting into an empty octet gives two of each target. Different incremented words have independent shifts. Even counting full octets as zero, the mean for every nonempty layer beats the required term by at least $1/8$. Exponential tails beat degree $4t^2$ for long words. Bounded lengths and one incomplete octet cost an absolute constant.

Used in [F48](#f48).

### F27

[§11 (p. 37)](../manuscript/hat-thresholds.tex#L3035)

Inputs include [F08](#f08), [F48](#f48).

At the lower mixed level only singletons among the survivors can reach the selector. Their common record leaves one candidate interval, recovered from the residue, cutoff and true label. Compute grants on remaining winners before demotions. Hypothetical indicator values retain address recovery. The two-list loss is at most $6d/G$, chosen smaller than half the available intersection.

Used in [F28](#f28), [F32](#f32), [M21](#m21).

### F28

[§11 (p. 37)](../manuscript/hat-thresholds.tex#L3035)

Inputs include [F06](#f06), [F27](#f27).

Endpoints between clusters preserve genuine cancellations. False candidates lose only the extra boundary groups. Since $\theta<1/4$, increase absence and preliminary cutoffs, free tilt, discard cutoff and repeat cutoff in order. At the mixed level with bounded $h$, $f$ grows, making the tilt available. The free bound on the next two levels is uniform.

Used in [F31](#f31), [F49](#f49), [F50](#f50), [M22](#m22).

### F29

[Result 12.1 (p. 40)](../manuscript/hat-thresholds.tex#L3268)

Inputs include [F11](#f11), [A01](#a01), [A02](#a02).

Zero-private discards change by at most eight per blank. Use one random pattern per blanked group, indexed also by apparent absence count. Good free groups act together and keep half. A binomial tail controls exceptional activations and Bernstein controls both parity counts and the total. With $k=8$ one graph-dependent exceptional set costs 1024 plus the linear allowance, since exponent 32 beats degree 17.

Used in [F30](#f30).

### F30

[§12 (p. 39)](../manuscript/hat-thresholds.tex#L3209)

Inputs include [F02](#f02), [F05](#f05), [F06](#f06), [F29](#f29).

Consecutive nonmarkers alternate. For potential packets use side-aligned pairs or quartets of free ranks, then join opposite ends for the designated tilt. Groups meeting markers, fixed cuts, ends or a bounded middle interval form one exceptional set determined before gates or bits. Remaining groups balance for every applicable nomination. In the preferred bounded range the change cannot activate.

Used in [F31](#f31), [F49](#f49), [M22](#m22).

### F31

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F28](#f28), [F30](#f30), [F49](#f49).

Use (B1) above the transition including the external aggregate on the two mixed levels. Count no support credit on matched seats there. Below it use (B2) before singleton support changes, counting zero-private gains. A linear matching excludes bounded-discard preference. Including the sparse losses leaves coefficients $3/16$ on repeats and at least $1/64$ on absences. Pay fixed losses before setting the low cutoffs.

Used in [F34](#f34).

### F32

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F07](#f07), [F27](#f27).

For $h\ge H_0$ even at equality, one alternating grant sign per program leaves boundedly many singleton patterns. Its product representation uses independent private signs at different addresses of any one label. For smaller $h$ pair winners in chunk order separately within each list. Apart from two ends per list, only the permitted chunk edits can raise the count above half.

Used in [F33](#f33), [M21](#m21).

### F33

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F11](#f11), [F32](#f32).

Joining the physical blocks meeting chunks of apparently missing labels restores the deleted singleton's block. Thus every singleton chunk shares one index. Free actors share it within physical blocks except for at most $2H_0K$ doubleton positions. Blanking at most $k'$ seats changes the statistic by at most $8k'$, giving the relative error in (B4) plus the $2d^{-4}$ jump.

Used in [F34](#f34).

### F34

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F05](#f05), [F31](#f31), [F33](#f33), [A01](#a01), [A02](#a02).

Switches grouped by index have bounded contribution and total variance $O_K(1+\alpha d)$. Test representatives of chunks or blocks with deterministic credit ceilings. The aggregate lower bounds leave only end and edit costs. Test support changes and the upper mixed substitution debit separately. Polynomial completions and polynomially many tests permit simultaneous rounding without hidden signs.

Used in [F35](#f35).

### F35

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F34](#f34), [F40](#f40).

Retention is at least $1-\beta$ on both positive privacy classes and $1-\alpha$ on the zero class up to tested errors. Use (B3) separately on zero and one. Repeat debits total $c/4$. Choose chunk error, size, then slope so the surplus leaves $\nu\alpha d/16$. The logarithmic remainder fits (B1). A nonzero final rate in (B2) already entails a sparse gain.

Used in [F36](#f36).

### F36

[§13 (p. 42)](../manuscript/hat-thresholds.tex#L3446)

Inputs include [F35](#f35).

A singleton support change forces the next absence threshold within $8k$. Either a full logarithmic increment makes the last rate one, or $h$ dominates $d^{2/3}$, paying all such changes. Above $\nu d$ use only the fresh rule. Below the first threshold minus the blanking allowance both switches are inactive.

Used in [F50](#f50).

### F37

[Result 14.1 (p. 46)](../manuscript/hat-thresholds.tex#L3905)

Inputs include [F11](#f11).

Retain raw tags except for singleton survivors. Use a distinct placeholder also at the hole. Deleting a match with one private label moves one endpoint along an alternating sequence. A newly matched old singleton stops it. In the lower apparent case none changes and hidden actors cannot carry a new uncovered unique label, giving exact prediction.

Used in [F38](#f38), [F41](#f41).

### F38

[Result 14.1 (p. 46)](../manuscript/hat-thresholds.tex#L3905)

Inputs include [F37](#f37), [A01](#a01), [A02](#a02).

Even without exact prediction, only the hole and at most one more tag are erased. The earliest erased match identifies the candidate. Interior exchanges have repeated endpoints. Thus the candidate count changes by at most ten, leaving room for the cutoff. Polynomial inverse multiplicity and exponential tails allow simultaneous batch choices.

Used in [F39](#f39).

### F39

[Result 14.2 (p. 48)](../manuscript/hat-thresholds.tex#L4059)

Inputs include [F38](#f38).

Independent uniform rotations give all four lower tests. In a common batch the singleton placeholders cycle through the colors. A free-seat deletion preserves the matching, erases at most three tags and changes at most six statuses. Grouping by key has multiplicity at most three, retaining exponential tails. Polynomial dependencies still suffice when $d/(G\log d)$ diverges.

Used in [F41](#f41), [F43](#f43), [F48](#f48).

### F40

[Result 14.3 (p. 49)](../manuscript/hat-thresholds.tex#L4138)

Inputs include [A01](#a01), [A02](#a02).

Logarithmically many partitions separate both possible external carriers on all but a $2\epsilon$ fraction for each actor. The center is obtained outside its part. List membership of every other seat is visible. For every joint parity pattern independent choices per line give the required mean on the prescribed weighted tests. There are polynomially many patterns and completions. The simultaneous estimate supplies the separate privacy class credits as well.

Used in [F35](#f35), [F44](#f44).

### F41

[Result 14.4 (p. 50)](../manuscript/hat-thresholds.tex#L4220)

Inputs include [F37](#f37), [F39](#f39).

Count apparent private pairs on retained tags. In the equal-size replacement case all interior exchanges share endpoints. A terminal singleton becoming a match can give an apparent pair only on the first exchange and precisely when the deleted match was one. Thus $U$ is unchanged there. At the other deletions the earlier erasure counts give errors of six or ten.

Used in [F42](#f42).

### F42

[Result 14.5 (p. 51)](../manuscript/hat-thresholds.tex#L4332)

Inputs include [F41](#f41).

All singleton survivors have the common reference rate up to the two-label error in $e$. The offset of twenty covers the decrease of ten at a one-private match. Below the absence floor regime any free-seat threshold error forces full singleton rate. In the terminal regime compare square roots before squaring. The fixed width and batch count bound the loss by the displayed small multiples of $pd$ and $h$ plus a constant.

Used in [F43](#f43).

### F43

[Result 14.5 (p. 51)](../manuscript/hat-thresholds.tex#L4332)

Inputs include [F39](#f39), [F42](#f42).

A positive rate requires a large statistic or many repetitions. Few zero-private matches then force a linear residual surplus or a linear one-private reserve. At the first mixed level the lower apparent cases either pass the observed cutoff for the color test or number at most the small statistic. This leaves enough higher cases.

Used in [F44](#f44).

### F44

[Result 14.5 (p. 51)](../manuscript/hat-thresholds.tex#L4332)

Inputs include [F40](#f40), [F43](#f43), [A01](#a01), [A02](#a02).

Fix old credits and protection, new credits and checksum. Count new wins on unprotected one-private matches at a common smaller rate. Protected survivors cost the rate times their count plus comparison errors. Independent switches have variance $O(pd+E_F+1)$ and polynomially many tests and neighbors. The reserve times $p$ and old surplus times $1-p$ absorb rounding, using absence slack in the terminal range. Full rate needs no old total.

Used in [F48](#f48).

### F45

[§14.6 (p. 53)](../manuscript/hat-thresholds.tex#L4538)

Inputs include [F23](#f23), [F24](#f24).

With the doubled absence statistic the three primary indices have the stated gaps. Projection keys, deletion pairs and drift weights persist. Each ideal deletion raises the cutoff argument by at most two so the enlarged rate covers the inverse. Both mixed levels have zero free primary rate and vanishing corrections. The additional free debit leaves a positive repeat surplus.

Used in [F46](#f46).

### F46

[§14.6 (p. 53)](../manuscript/hat-thresholds.tex#L4538)

Inputs include [F25](#f25), [F45](#f45).

The imbalance index $y$ differs from $x$ by at most one. Free and singleton rates remain constant per block, and the forward and backward difference bounds persist with the upper rate at $y+3$. With the relaxed deficit the large-slack margin is still at least a sixteenth up to logarithmic errors. The small-slack case still has a linear matching.

Used in [F47](#f47).

### F47

[§14.6 (p. 53)](../manuscript/hat-thresholds.tex#L4538)

Inputs include [F46](#f46).

Include count tests even for large $e$. Protect every override, including an unchanged guess produced by the override. They form a fixed polylogarithmic set on a graph, all strictly above the visible cutoff. Assign zero to every other match. Conditional on the external aggregate, the two parities and ordinary checksum give the joint descriptions and bounds required by the transition.

Used in [F49](#f49).

### F48

[Result 14.6 (p. 56)](../manuscript/hat-thresholds.tex#L4750)

Inputs include [F26](#f26), [F39](#f39), [F44](#f44).

The missing set plus omitted singleton labels is exactly $V(R)$. XOR of interval colorings leaves a common translation at unaffected intervals. For each record combine all missing sets of size at most $\zeta d$ in a single event. Their entropy exponent fits the lower tail by choice of $\zeta$ and the set of keys is unchanged. Larger missing sets pay all losses directly at the first mixed level. Reevaluate $\nu$ and the color reserve at the final $G$.

Used in [F27](#f27), [F49](#f49).

### F49

[§14.7 (p. 55)](../manuscript/hat-thresholds.tex#L4708)

Inputs include [F47](#f47), [F48](#f48), [F28](#f28), [F30](#f30).

With the external free bound and support loss, include a separate singleton test in the same rounding. It adds a sublinear debit for that test only. At the upper mixed level keep the hypothetical free entry and charge each ordinary substitution only when retained by the final switch. Their set is fixed by the graph.

Used in [F31](#f31), [F50](#f50).

### F50

[§15 (p. 57)](../manuscript/hat-thresholds.tex#L4883)

Inputs include [F01](#f01), [F10](#f10), [F28](#f28), [F36](#f36), [F49](#f49).

Excess of at least $2m+40$ pays for the common-column estimate directly. Otherwise use the low result through the interval level, aggregate free bounds on both mixed levels and the high estimates thereafter. Large zero-private counts use the last switch. Only preferred bounded-discard programs can cost the final two points. Neither support change touches them. This assumes the specified grants and chunk bounds.

Used in [F51](#f51).

### F51

[§15 (p. 57)](../manuscript/hat-thresholds.tex#L4883)

Inputs include [F50](#f50).

Include preliminary public masks in every center. Remove the matched set for the survivor list, retain it for the part rule, and use full support for zero-private actors. Correct completion recovers the intended word. A displayed residual mask forces equality for free actors. First-bit queries need at most one further label. Distinct purposes separate equal words and ordinary actions share a checksum. Guesses never change the parity list.

Used in [F52](#f52), [M20](#m20).

### F52

[§15 (p. 57)](../manuscript/hat-thresholds.tex#L4883)

Inputs include [F08](#f08), [F51](#f51).

Choose low cutoffs and the block tournament before the gate probability. Reserve half the pool, then choose the discard fraction and sparse parameters. Increase the interval count to cover even two deleted intervals. Set privacy errors and final switch constants after this. The threshold on $d$ can depend on them all. Purposes and programs precede mask or slot counts.

Used in [G14](#g14), [M23](#m23).

## Bounds for other choices of positions

[W01](#w01) · [W02](#w02) · [W03](#w03) · [W04](#w04) · [W05](#w05) · [W06](#w06) · [W07](#w07) · [W08](#w08) · [W09](#w09) · [W10](#w10) · [W11](#w11) · [W12](#w12) · [W13](#w13) · [W14](#w14) · [W15](#w15) · [W16](#w16) · [W17](#w17) · [W18](#w18) · [W19](#w19) · [W20](#w20) · [W21](#w21) · [W22](#w22) · [W23](#w23) · [W24](#w24)

### W01

[Result 16.1 (p. 60)](../manuscript/hat-thresholds.tex#L5127)

Inputs include [A06](#a06).

Even moments of a linear sign sum are bounded by pairings. A random bipartition separates each quadratic pair with probability one half. Two linear bounds on opposite sides give the stated polynomial norm. Take the dual on each positive atom, choose an even exponent just above its log inverse mass, and average using concavity including zero.

Used in [W02](#w02).

### W02

[Result 16.2 (p. 60)](../manuscript/hat-thresholds.tex#L5161)

Inputs include [W01](#w01), [A06](#a06).

The union on a product grid contains every maximizing witness within capacity. Conditional on all other samples, different copies give independent messages with at most $D^{s^{k-1}}$ values. The test on a line is common after conditioning. Bounding the exponential maximum by the sum of centered hyperbolic cosines uses total conditional energy, independent of row length. A two-bit event has three nonconstant terms with coefficient magnitude one quarter.

Used in [W09](#w09).

### W03

[Result 17.2 (p. 61)](../manuscript/hat-thresholds.tex#L5257) · [Result 17.1 (p. 61)](../manuscript/hat-thresholds.tex#L5241)

Inputs include [A06](#a06).

Splitting off a thinned sign uses $6p\le2\sqrt p$ in the mixed term. Assign each nonconstant coefficient to a largest reader, costing at most $k^2$ energy per reader. The separate random assignment of variables is legal as $kp\le1$. Disjoint blocks and the fourth moment bound give the three expected energies, with each support retained with probability $p^{|S|}$ in a specified eligible block.

Used in [W04](#w04).

### W04

[Result 17.1 (p. 61)](../manuscript/hat-thresholds.tex#L5241)

Inputs include [W03](#w03).

Normalized squared densities are nonnegative of mean one. The linear decrement uses the exact inner product on each block. For small projected square norm the product remainder is controlled by orthogonality, and for large norm by its first moment. Each nonempty support survives at most $k$ projections. The displayed step size leaves half the decrement. Encoding bounded power-of-two states preserves readership and multiplies degrees by at most the bit length.

Used in [W06](#w06).

### W05

[Result 18.1 (p. 63)](../manuscript/hat-thresholds.tex#L5383)

Inputs include ZFC.

Restore oversized requirements at cost at most $k$ per group. Average active mass over disjoint open probability intervals. A minimal high region outside the chosen gap ignores free rows and has density at most $\rho/\theta$ along fixed rows by the smaller conditional probability. Expected region count is at most $2^kP/\theta$.

Used in [W06](#w06), [W10](#w10).

### W06

[Result 18.1 (p. 63)](../manuscript/hat-thresholds.tex#L5383)

Inputs include [W04](#w04), [W05](#w05).

Grids contain the tuple. At most $Ls^k$ blocks per prescription fit after rounding. A positive expected constrained minimum bounds the expected gap by $kP$ through one repair per active group. Each sign has at most $k$ readers, supplying (3) at bit degree $mK$.

Used in [W07](#w07), [W10](#w10).

### W07

[Result 18.1 (p. 63)](../manuscript/hat-thresholds.tex#L5383)

Inputs include [W06](#w06).

Coordinate minima contain all relevant readers. Retain classes with upper cone size at most $K$. Inclusion-exclusion on three-element chains gives a linear bound in each player's active count. Orthogonality gives a square-root bound. Pick adjacent cutoffs by expected mass to control intermediate and large counts.

Used in [W08](#w08), [W10](#w10).

### W08

[Result 18.1 (p. 63)](../manuscript/hat-thresholds.tex#L5383)

Inputs include [W07](#w07), [A06](#a06).

Fix prescriptions during third differences. A two-bit test misses one own-row flip. Every nonzero flip tuple averages one changed row at correlation at most one half in magnitude. Fourth moment induction and duality give (6). Sum over all prescribed values before using joint energy to allow adaptation.

Used in [W09](#w09), [W11](#w11).

### W09

[Result 18.1 (p. 63)](../manuscript/hat-thresholds.tex#L5383)

Inputs include [W08](#w08), [W02](#w02).

Invert retained classes before bounding free terms. Active upper cones ignore the free player's samples. Conditional messages are independent by copy with permutation invariant union. The absolute expectation costs at most $r_w\gamma_s$, independent of the cutoff. Choose grid, then cutoff sequence, then lower probability endpoint. Restoring ignored and oversized requirements fits the budget.

Used in [W11](#w11), [W13](#w13).

### W10

[Result 19.1 (p. 67)](../manuscript/hat-thresholds.tex#L5738)

Inputs include [W05](#w05), [W06](#w06), [W07](#w07).

Incomparable active subsets differ at a player fixed in one and free in the other. Their overlap costs a sparse factor. Every ordered grid pair has a resampling law including identical points, giving (1). Count all active indices for the cutoff but expand only chosen decorations. A term has at most $2^{kK}$ decorations and occurs once per choice.

Used in [W11](#w11).

### W11

[Result 19.1 (p. 67)](../manuscript/hat-thresholds.tex#L5738)

Inputs include [W08](#w08), [W09](#w09), [W10](#w10).

Chosen fixed rows still have sparse events. In each free sum select the first qualifying active subset anew. Only multiply active groups can change, with boundedly many vectors, flips and readers. Qualifying decisions now ignore the free samples. The message alphabet has four symbols per setting. Maximize the conflict coefficient over the finite threshold sequence.

Used in [W12](#w12), [W13](#w13), [W17](#w17).

### W12

[Result 19.2 (p. 69)](../manuscript/hat-thresholds.tex#L5896)

Inputs include [W11](#w11).

First fix all candidate colors for the test inequality. Then fix tuples and other colors only. The group's forbidden sets omit its own two colors, so the two hits have product probability even on coincident tuples. The cap pays one factor with at most $2^k$ resampling sets.

Used in [W13](#w13).

### W13

[Result 20.1 (p. 69)](../manuscript/hat-thresholds.tex#L5949)

Inputs include [W09](#w09), [W11](#w11), [W12](#w12), [A06](#a06).

Even-moment coefficient comparison gives the degree bound by splitting one sign. The message mass tail controls energy, and the coefficient sum controls the grid test. For fixed rows use $r+1$ differences among $r+2$ classes. Interpolation at noise one half gives a positive power of the sparse density including the direct exponent-one case. Other steps use centering and common range.

Used in [W16](#w16).

### W14

[§21 (p. 70)](../manuscript/hat-thresholds.tex#L6056)

Inputs include ZFC.

At an open observer fix gates, parity data, observed tables and other base rows to fix addresses. Hidden seeds are separate. Distinct flags at the label have independent reference values since pairs use distinct labels. Fair first or fallback coordinates kill unmatched terms. A single bias cancels under reversal with invariant observations. Two biases leave just a product of uniform size bounds.

Used in [M24](#m24), [W15](#w15).

### W15

[§21 (p. 70)](../manuscript/hat-thresholds.tex#L6056)

Inputs include [W14](#w14).

Use raw requests before eligibility. Hitting an edit at an open resource costs a reciprocal pool factor and requires an open requester pointing to a set containing an open label. Remove pool conditioning for the gate estimate. Raw requests ignore outgoing gates, giving the additional $kp$ bound. Charge bad pools separately.

Used in [M24](#m24), [W18](#w18).

### W16

[§21 (p. 70)](../manuscript/hat-thresholds.tex#L6056)

Inputs include [W13](#w13).

Fresh endpoint products realize pairs or alternating lists. Fix tapes with row-dependent outcomes still random. A closed observer sees no own private factor. Distinct first sources or multipliers make the position product nonconstant. The centered indicator has degree at most four, coefficient sum in absolute value at most three quarters and range of length one.

Used in [M24](#m24), [W17](#w17).

### W17

[§21 (p. 70)](../manuscript/hat-thresholds.tex#L6056)

Inputs include [W11](#w11), [W16](#w16).

Common preprocessing collapses repeated requests and removes constants and contradictions before using any closed menu seed. At light resources $|D_B|\le\rho d$ and their sum is at most $2d$. Each promotion can change at most one probe. Condition for the test theorem on the tapes, then average two independent tapes at two row tuples. At least one third of the pool remains denied. Thus the one-hit and opposite-hit bounds give (L) even if the heavy sets change. Fix the information error before the load cutoff.

Used in [G17](#g17), [W18](#w18), [W19](#w19).

### W18

[§21 (p. 70)](../manuscript/hat-thresholds.tex#L6056)

Inputs include [W15](#w15), [W17](#w17).

Use a minimizer of (L) first. Later changes cost only actual observers at closed resources. Compare open scores to references with the fixed promotions retained, charging light menu hits once. The heavy estimate must be uniform in the selectors inside expectation. This proves the last inequality conditional on (H) without interchanging minimization and expectation.

Used in [M25](#m25).

### W19

[Result 22.1 (p. 75)](../manuscript/hat-thresholds.tex#L6436)

Inputs include [W17](#w17).

Recondition on original base rows, fixed alternating lists, gates and resources containing an open observer. Leave unexposed closed signs outside that list convention. Each surviving open probe asks for at most two specified flags. Heavy status and pure counts precede the hidden choice. At most $2/\rho$ resources are heavy. Intersection and the two deficits in (H1) force uniqueness and exclude any second heavy resource in that case.

Used in [W20](#w20), [W23](#w23).

### W20

[Result 22.1 (p. 75)](../manuscript/hat-thresholds.tex#L6436)

Inputs include [W19](#w19), [A01](#a01).

Away from (H1) compare unshifted signs first. Each queried entry incurs bounded total expected shift cost over both comparisons. Each probe needs at most one preliminary substitution. Distinct remaining flags at one label are independent. Each basal sign reaches at most two probes, giving a dependency graph of degree at most two. Three color classes and at most $2d$ touched buckets give (H2) through (H5).

Used in [W21](#w21).

### W21

[Result 22.1 (p. 75)](../manuscript/hat-thresholds.tex#L6436)

Inputs include [W20](#w20), [A03](#a03).

Match positive probes to capacities for denials and grant all other entries. Labels are not shared between probes, so demands involving a denial fail. The worst deficiency uses every positive probe supported on its bucket set. Counting unused entries gives (H7), and a maximizing set has bounded size since each bucket costs a linear number of denials.

Used in [W22](#w22).

### W22

[Result 22.1 (p. 75)](../manuscript/hat-thresholds.tex#L6436)

Inputs include [W21](#w21).

The empty deficiency set uses the surviving probe count. With two buckets each common label gives an unused entry or a distinct double request. For one bucket use (H4) if many entries are not pure and (H5) otherwise. The resulting linear saving absorbs all observer, shift and exceptional costs simultaneously over selectors.

Used in [G18](#g18), [W24](#w24).

### W23

[Result 22.1 (p. 75)](../manuscript/hat-thresholds.tex#L6436)

Inputs include [W19](#w19).

At (H1) there are linearly many granted pure probes. Other buckets have enough unqueried denials for refilling. A favored second-kind program saves $h$. A first-kind reversal saves $2\lceil h/2\rceil$. If already favored leave the whole resource alone and count both possible menus on other queried entries. Shrink $\delta$ after $\rho$. No conditional bound on observer scores is assumed.

Used in [G18](#g18), [W24](#w24).

### W24

[§22.1 (p. 77)](../manuscript/hat-thresholds.tex#L6617)

Inputs include [W22](#w22), [W23](#w23).

Group differing flags by probe, putting unqueried ones singly. Each variable changes at most five affine counts with unit coefficients. With fewer retained rows than fractional variables a null move reaches an endpoint. Dropped rows lose at most five. The stronger auxiliary quota pays this loss after interpolation and the remaining linear saving suffices. The chunk constant is independent of the interpolation fraction.

Used in [G18](#g18), [M23](#m23), [M25](#m25).

## Matching and the uniform estimates

[M01](#m01) · [M02](#m02) · [M03](#m03) · [M04](#m04) · [M05](#m05) · [M06](#m06) · [M07](#m07) · [M08](#m08) · [M09](#m09) · [M10](#m10) · [M11](#m11) · [M12](#m12) · [M13](#m13) · [M14](#m14) · [M15](#m15) · [M16](#m16) · [M17](#m17) · [M18](#m18) · [M19](#m19) · [M20](#m20) · [M21](#m21) · [M22](#m22) · [M23](#m23) · [M24](#m24) · [M25](#m25)

### M01

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [A05](#a05), [A07](#a07).

Use one free ultrafilter for the finitely many rows. Approximate the bounded supremum over fixed prefixes and moving sets of individually bounded size, including the empty set. Adjoining any disjoint moving set keeps that form. The chain rule gives (M1), then prior fairness and binary entropy give (M2) on finite prefixes and in the cylinder limit.

Used in [M02](#m02), [M09](#m09).

### M02

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [M01](#m01), [A06](#a06).

Distinct moving sets modulo the ultrafilter give conditionally orthogonal characters on each fixed prefix for almost all indices in the ultrafilter. Check finite sums first and then increase the prefix. Bessel's bound leaves only finitely many moving sets exceeding each fixed norm tolerance across the enlarged palette.

Used in [M03](#m03), [M05](#m05).

### M03

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [M02](#m02).

Choose the denominator floor after enlarging the palette. Invert after truncating, so cylinder convergence gives weak convergence of the weighted indicators. Equal enlarged colors imply the specified pairs agree. Taking the last history, gap, then first history limits gives prefix mass error at most $N\rho$, with only one nonzero summand.

Used in [M04](#m04), [M05](#m05), [M09](#m09).

### M04

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [M03](#m03).

A weakly null bounded prefix sequence supplies arbitrarily many nearly orthogonal terms. Choose the same later cut and history by finite intersection. Independence of prefix and tail makes the average with separate bounded tail tests small in norm. Its common multiplier must be the same for all chosen prefixes. Apply to the sign of the marginal density error and use the residual mass bound.

Used in [M06](#m06), [M10](#m10).

### M05

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [M02](#m02), [M03](#m03).

In the innermost limit a bounded moving test splits into a fixed part after the cut and a disjoint moving part. A nonempty fixed part kills the cylinder approximation uniformly by the finite exception bound. Otherwise pass to a finite list first, then take weak prefix limits. This keeps the entropy error independent of the enlarged palette.

Used in [M06](#m06), [M11](#m11).

### M06

[Result 23.1 (p. 78)](../manuscript/hat-thresholds.tex#L6709)

Inputs include [M04](#m04), [M05](#m05).

The same ordered limits bound the second moment by the enlarged palette size. The agreement event has mass two to the negative number of pairs and leaves the retained bits independent. Conditional Jensen cancels the enlargement including zero pairs. Normalize with slack and intersect finitely many large sets of triples to meet all row requirements and the starting bound.

Used in [M07](#m07).

### M07

[Result 24.1 (p. 81)](../manuscript/hat-thresholds.tex#L6966) · [Result 24.2 (p. 82)](../manuscript/hat-thresholds.tex#L7008)

Inputs include [A04](#a04), [A05](#a05), [A06](#a06), [M06](#m06).

For probability weights couple the heaviest $L$ coordinates by Fourier inversion and maximal coupling, truncating for short rows. Remaining squared weights sum to at most $1/L$. Entropy bounds squared biases by half the log second moment. Minimax gives one coupling. Fix $L$ using the original palette, then moment tolerance. Restore duplicates and complete histories conditionally.

Used in [M08](#m08), [M13](#m13).

### M08

[§24 (p. 81)](../manuscript/hat-thresholds.tex#L6964)

Inputs include [M07](#m07).

Simulate each history from its ideal row with separate private randomness. Dyadic approximation converges including partial resamplings. The same extra sign preserves error and makes a duplicate pair's product nonconstant. Fixed-state requests use other rows. Sum errors over all players and states before the adaptive minimum. This gives absolute error.

This conclusion is recorded in its own right.

### M09

[Result 25.1 (p. 82)](../manuscript/hat-thresholds.tex#L7082)

Inputs include [M01](#m01), [M03](#m03).

Adjoin prescribed moving positions first. Each selected word has its fair weak mass. Weight positive intervals by enlarged color equality with denominator and negative ones by the normalized opposite word. Reverse limits leave mass between $1-N\rho$ and one even for empty selections.

Used in [M10](#m10).

### M10

[Result 25.1 (p. 82)](../manuscript/hat-thresholds.tex#L7082)

Inputs include [M04](#m04), [M09](#m09).

Conditioning through a cut replaces later matches by powers of weak mass for (N1). Remove earlier factors in reverse by the common multiplier argument. Denominators converge after truncation. Remaining weights are at most one by the word identity, so the mass estimate controls each interval.

Used in [M11](#m11).

### M11

[Result 25.1 (p. 82)](../manuscript/hat-thresholds.tex#L7082)

Inputs include [M05](#m05), [M10](#m10).

Take the last interval of a reduced tail character. Negative or post-selection positions give zero. In positive intervals earlier factors have limiting weight at most one. Uniform finite approximation as for (M7) gives (N2) with arbitrary first-interval tests, controlling mean absolute conditional bias for each fixed tail set.

Used in [M12](#m12).

### M12

[Result 25.1 (p. 82)](../manuscript/hat-thresholds.tex#L7082)

Inputs include [M11](#m11), [A05](#a05).

Signed identifications leave the original first and reduced tail product law. Their log probability cancels negative factors and the selected-word part of positive entropy. Choose the floor after the word length. A normalized common submeasure of the first marginal preserves support and multiplies nonnegative averages by less than two.

Used in [M13](#m13).

### M13

[Result 25.1 (p. 82)](../manuscript/hat-thresholds.tex#L7082)

Inputs include [M07](#m07), [M12](#m12).

Choose heavy coordinates independently of first history. Conditional coupling and minimax give one coupling per pattern with the ideal tail fair given that history. Glue over one common first interval and one ideal tail. Signed copies inherit representative errors. Union over patterns per position, never over row length. Fix moment order from the original palette and pattern count first.

Used in [G09](#g09).

### M14

[Result 26.1 (p. 87)](../manuscript/hat-thresholds.tex#L7519)

Inputs include [A06](#a06).

A failing cut test adds subface indicators, increasing conditional energy by at least squared tolerance. The number of faces bounds total energy. For replacement count initial smaller colors before refinement. Fixing outside coordinates makes other factors proper-subface functions. Integrating level sets gives the product-test estimate.

Used in [M15](#m15).

### M15

[Result 26.1 (p. 87)](../manuscript/hat-thresholds.tex#L7519)

Inputs include [M14](#m14), [A05](#a05).

Each refined subface atom is a product test. Replace state draws by independent targets, completing null classes arbitrarily. Choose discrepancy after bounding refined alphabets. Earlier kernels contract variation errors from the lower step. Singleton colors are independent. Upward simulation uses only subfaces of the requested face.

Used in [M17](#m17).

### M16

[Result 26.2 (p. 88)](../manuscript/hat-thresholds.tex#L7618)

Inputs include ZFC.

Reuse one randomly offset source map across all masks per label. At fixed tuple and cube point requests use only other labels. Four sources give at most six possible collisions. Repair locally preserving repetitions. Equality types, offsets, lookups and marks on the visible cube give a bounded color independent of positions and masks. Initial error is at most $2\delta+6/L$.

Used in [M17](#m17).

### M17

[Result 26.2 (p. 88)](../manuscript/hat-thresholds.tex#L7618)

Inputs include [M15](#m15), [M16](#m16), [A01](#a01).

Fix edge probability before tolerance and mask count. Independent entries give tails beating the subface count. A foreign line differs from incident completions. Different missing coordinates use disjoint entries. Binomial bounds suffice for polynomially many tests.

Used in [M18](#m18).

### M18

[Result 26.2 (p. 88)](../manuscript/hat-thresholds.tex#L7618)

Inputs include [M17](#m17), [A05](#a05).

Every product state has positive mass. Conditional deletion colors are close to simulated ones using exactly factors with $i\in M$. Couple all states with one seed. The hidden mask is uniform on incident completions given the visible tuple. Exclude foreign and singleton hits over all states and cube points. Conditional success at least half gives twice the original marginal as a dominating law.

Used in [M19](#m19).

### M19

[Result 26.2 (p. 88)](../manuscript/hat-thresholds.tex#L7618)

Inputs include [M18](#m18).

Condition representative draws separately for each substitution. Apply domination before averaging at each original tuple. Sum over players and allowed states for (P2) without a mask-count factor. Take the maximum before comparing minima. Distinct local addresses within each family are still required for distinct private factors.

Used in [G12](#g12), [M20](#m20).

### M20

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [F51](#f51), [M19](#m19).

One-bit factors are separate private coordinates. Use only one later column per such family. The low operation uses one later column per apparent missing set, visible line and key. At a displayed residual label force agreement at its mask. At an unseen label remove it from the apparent set, recovering its factor and exact line. Distinct triples give distinct local addresses.

Used in [G07](#g07), [M21](#m21).

### M21

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [M20](#m20), [F07](#f07), [F27](#f27), [F32](#f32).

Inserting the label and predicted bit recovers the program without any hidden covered contact. Include all hypothetical selector data. Each entry is in at most one list and unused entries are fresh. A designation leaves lists in place and changes at most one predecessor singleton. Pair in chunk order below $H_0$ and alternate from equality onward.

Used in [M22](#m22).

### M22

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [M21](#m21), [F08](#f08), [F28](#f28), [F30](#f30).

After interval deletion, pool size and intersection keep coefficient $1/(600n)$ times the gate rate. Preferred bounded programs absorb demotion, rounding and any predecessor loss within two points. A favored larger program uses free tilt to absorb $h$. Outside support retain $3c/16$ and $h/64$. The remaining supported losses are bounded before setting the gate rate.

Used in [G16](#g16), [M23](#m23), [M24](#m24).

### M23

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [M22](#m22), [F52](#f52), [W24](#w24).

Good gates exist and bounded edits suffice for all quotas. The allowed finite states contain table answers and actual flags only. The balanced heavy procedure respects the required chunk bounds. These data therefore supply the grants assumed for every credited deal. The resulting pointwise target uses no reserved-seat credit.

Used in [G11](#g11), [M25](#m25).

### M24

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [M22](#m22), [W14](#w14), [W15](#w15), [W16](#w16).

Generate answers at every key regardless of realized one-bit factors. Open observations use only the observer's gate and predecessors. At closed resources movable winners and shift magnitudes precede hidden directions and all basal draws. Other pairings may depend on the direction. One-bit factors are independent of tables. Their reuse across families has distinct first sources.

Used in [G17](#g17), [M25](#m25).

### M25

[§27 (p. 92)](../manuscript/hat-thresholds.tex#L7919)

Inputs include [M23](#m23), [M24](#m24), [W18](#w18), [W24](#w24).

Use original gates for visibility. Charge bad gates separately. Both load estimates use the same templates and classification. Set each error and the fixed-resource term at most $1/64$, choosing the gate rate before the light cutoff and chunk interpolation. Minimize also over one-bit factors for $d/4+1/8$ uniformly in cube length.

Used in [G12](#g12), [G20](#g20).

## Forcing and the endpoint

[G01](#g01) · [G02](#g02) · [G03](#g03) · [G04](#g04) · [G05](#g05) · [G06](#g06) · [G07](#g07) · [G08](#g08) · [G09](#g09) · [G10](#g10) · [G11](#g11) · [G12](#g12) · [G13](#g13) · [G14](#g14) · [G15](#g15) · [G16](#g16) · [G17](#g17) · [G18](#g18) · [G19](#g19) · [G20](#g20) · [G21](#g21) · [G22](#g22) · [G23](#g23)

### G01

[§28 (p. 96)](../manuscript/hat-thresholds.tex#L8233)

Inputs include [A10](#a10), [A11](#a11), [A12](#a12).

Vertices are ground symbols at cuts, distinct even on equal values. Repeated columns give two equal bits per stack. Pair copy and complement outside the first new seat or one pivot per side in a merge. Nonpivots see the pivots with fresh views. Thin roots and countably many entries for ccc, use finite support and decide records inductively.

Used in [G02](#g02), [G03](#g03).

### G02

[§28 (p. 96)](../manuscript/hat-thresholds.tex#L8233)

Inputs include [G01](#g01).

Countable antichains and regularity bound each stack name. Lift it to rank $\omega\cdot\rho+j$, distinct by seat even on repeats. All but the unique maximum see the same omitted player and use one table at its stage, total on this list by density.

Used in [G13](#g13), [G20](#g20).

### G03

[§29 (p. 97)](../manuscript/hat-thresholds.tex#L8333) · [Eq. 29.1 (p. 97)](../manuscript/hat-thresholds.tex#L8360)

Inputs include [G01](#g01), [A09](#a09).

Include antichain families as parameters. Index announcements by seat and other labels alone. Countability puts members in the required hulls. Intersections give least tags. The starting condition has support below the first label and later active stages have nonempty tags.

Used in [G04](#g04), [G22](#g22).

### G04

[Result 29.1 (p. 97)](../manuscript/hat-thresholds.tex#L8379)

Inputs include [G03](#g03), [A11](#a11).

Restrict stages and tables. By induction the bit readings agree from preceding cuts. A contrary verdict about a restricted table would lift, contradicting legality. Lift a strengthening by first merging earlier records, then using two pivots for profiles mixing imported and exterior vertices. This gives reductions, preserving incompatibility and the designated readings on each omission.

Used in [G05](#g05), [G12](#g12).

### G05

[Result 30.1 (p. 98)](../manuscript/hat-thresholds.tex#L8448)

Inputs include [G04](#g04).

Import new data at tag faces on a prescribed box or star. A fresh profile has a new vertex and lies outside the subcomplex, witnessed together by at most three seats. Every other seat sees the first such witness set, and the membership tests persist at its tag. The earlier diagram gives common repeated columns. Lift each individual reading there before filling at least $2w$ nonwitness seats. Finite supports handle limits.

Used in [G06](#g06), [G07](#g07).

### G06

[§31 (p. 99)](../manuscript/hat-thresholds.tex#L8506) · [Result 31.1 (p. 100)](../manuscript/hat-thresholds.tex#L8609)

Inputs include [G05](#g05).

Split every slot over all descendants. In the star only one outside mask may get prescribed bits. Pad it and use independent bits elsewhere. A new mixed profile needs a new central vertex and one beyond the prescription. Nonpivots see the exterior slot. Decide repeated columns per exterior mask and lift at the earlier cut.

Used in [G07](#g07), [G08](#g08).

### G07

[Result 31.2 (p. 100)](../manuscript/hat-thresholds.tex#L8649)

Inputs include [G05](#g05), [G06](#g06), [M20](#m20).

Lift earlier parts first. Pad prescribed box coordinates and use fair bits elsewhere. The star clause imports no fresh designated bits. Three witnesses display at least two labels, since the common nonempty stage tag alone would put the profile in the prescription. Every needed view sees the first witnesses. Decide ordinary readings in earlier boxes, preserving them on descendants.

Used in [G08](#g08), [G14](#g14).

### G08

[Result 31.2 (p. 100)](../manuscript/hat-thresholds.tex#L8649)

Inputs include [G06](#g06), [G07](#g07).

List all possible indices before choosing first columns. A trial pass decides one new column at all occurrences. Index seeds by every newly frozen designated position, including dummy bits. Slots at a mask share a path. A tag adds at most one outside label, so each color uses that path alone on a fixed finite vector of original slots.

Used in [G09](#g09).

### G09

[Result 31.2 (p. 100)](../manuscript/hat-thresholds.tex#L8649)

Inputs include [G08](#g08), [M13](#m13).

Concatenate masks per label before simultaneous matching. Use all plus signs for the deterministic center. Retain a finite prefix. At a mask take prescribed signs for completed lines, plus at a required singleton, independent coins otherwise. Required agreements hold on the support. Moving sets are common across masks but path laws may differ.

Used in [G10](#g10).

### G10

[Result 31.2 (p. 100)](../manuscript/hat-thresholds.tex#L8649)

Inputs include [G09](#g09).

Append the same law independently over every old slot of a mask. Ideal sources have the same product law at each fallback pattern. Exclude at most the exceptional pass mask and one singleton test mask per position. A copy uses the latent source, so physical first-position exceptions do not propagate. This preserves (P1) without accumulating errors.

Used in [G11](#g11).

### G11

[Result 31.2 (p. 100)](../manuscript/hat-thresholds.tex#L8649)

Inputs include [G10](#g10), [M23](#m23).

Pad the retained star, install its words coherently on singleton faces and above, and fill other center masks with fair seeds. Now lift the padded prescription at the earlier cut without adding prescribed bits. Read the rule at view tags. Extend proper-face masks to an accepted tuple to check credits. Recursion uses earlier cuts and retains finitely many trials.

Used in [G12](#g12), [G14](#g14).

### G12

[§32 (p. 103)](../manuscript/hat-thresholds.tex#L8867) · [Eq. 32.1 (p. 103)](../manuscript/hat-thresholds.tex#L8871)

Inputs include [G04](#g04), [G11](#g11), [M19](#m19), [M25](#m25).

Fix states, cube and tolerance, then masks. Decide each visible mask box on every current slot, lifting with the player omitted. Decisions persist. Freeze remaining bits fairly. Templates use the same responses across states. The two errors give expected minimum strictly below $d/4+1/4$, hence a single full condition forcing at most $q$ successes.

Used in [G13](#g13), [G20](#g20).

### G13

[Result 4.1 (p. 13)](../manuscript/hat-thresholds.tex#L976) · [§32 (p. 103)](../manuscript/hat-thresholds.tex#L8867) · [Result 1.2 (p. 2)](../manuscript/hat-thresholds.tex#L140)

Inputs include [G02](#g02), [G12](#g12), [I01](#i01), [A10](#a10).

Disjoint four-seat teams give the reverse bound. Adding the stage-selection player gives the other endpoint. At most four flat steps split the increases into at most five strings. Take $m=5(R+1)+2$. Every increase is first attainment, proving the prescribed-run theorem. The largest standard length in each finite fragment gives the consistency assertion in the introduction.

Used in [G23](#g23).

### G14

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950)

Inputs include [G07](#g07), [G11](#g11), [F52](#f52).

Take the actual $4q+3$ labels. A single outside witness and a new vertex show at least two labels. If two exterior slots are needed, a common stage label is central and supplies the third. Pad to three seats choosing the first qualifying triple. The two-label fallback is entirely central. Removing three leaves the same $4q$ labels and $4q+m$ actors for the finite estimates.

Used in [G15](#g15), [G20](#g20).

### G15

[§33 (p. 104)](../manuscript/hat-thresholds.tex#L8943)

Inputs include [G14](#g14), [F03](#f03), [F05](#f05), [F08](#f08).

Re-pair the at most four remaining loose labels and ignore them in the cluster key. Intact mates get the same key and opposite bits. Moved labels never occupy a full eligible cluster. Allow two short clusters and three pivot deletions. Whole-cluster and false-insertion balances persist, with fixed endpoint costs. Raise the absence cutoff to an odd integer before later constants.

Used in [G16](#g16).

### G16

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950)

Inputs include [G15](#g15), [M22](#m22).

Split even absence counts equally. At odd size excess, repetition or a better unmatched count gives the extra half. In the tight case a missing label's singleton mate lies inside the preferred rule by odd cutoff. It has the same key and no packet exception. Its bit decides the split independently of parity bits. Integrality absorbs rounding.

Used in [G17](#g17).

### G17

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950)

Inputs include [G16](#g16), [M24](#m24), [W17](#w17).

At editable addresses the label's full cluster is absent from the shift key. Every observed key for those pivots contains it. The possible reversal bits jointly remain independent of observations given gates. For two addresses fix also the parity vector and other base rows, then use independent bucket randomness. Outgoing gates stay hidden. Closed tests and menus work at fixed parity vector.

Used in [G18](#g18).

### G18

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950)

Inputs include [G17](#g17), [W22](#w22), [W23](#w23), [W24](#w24).

At fixed vector linear saving and chunk rounding persist. In (H1) use the already-favored comparison or save exactly $h$ by reversing or designating. Reversal takes half plus $r$ to half minus $h-r$. Other buckets refill without touching probes.

Used in [G19](#g19).

### G19

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950)

Inputs include [G18](#g18).

In (H1) all proper predecessors are light. Fix $\rho<\gamma p/8$ before $\delta$. Each indicated bucket retains $\gamma pd/2-O(1)-\rho d$ or more unqueried denials. Promote one to cover the possible lost closed singleton outside the movable list. Observers are already charged, the chunk cost is one and no surviving open probe uses it. At $h=0$ there is no predecessor.

Used in [G20](#g20).

### G20

[Result 33.1 (p. 104)](../manuscript/hat-thresholds.tex#L8950) · [Eq. 1.3 (p. 2)](../manuscript/hat-thresholds.tex#L197) · [Result 1.2 (p. 2)](../manuscript/hat-thresholds.tex#L140)

Inputs include [G02](#g02), [G12](#g12), [G14](#g14), [G19](#g19), [M25](#m25), [I01](#i01).

Apply the lower experiment with the modified quotas. The ideal error is at most one eighth and the transfer error strictly less than one eighth. At $d=4q+3$ the expected minimum is strictly below $q+1$. The integer obstruction and parity teams give equality at $q$. The larger guarantee now loses no points. At most one flat step splits at least $m$ increases, so $m=2R+1$ suffices.

Used in [G21](#g21), [G23](#g23).

### G21

[Result 33.2 (p. 107)](../manuscript/hat-thresholds.tex#L9248) · [Result 33.3 (p. 107)](../manuscript/hat-thresholds.tex#L9275)

Inputs include [G20](#g20).

Any earlier saving would persist after adding four-seat teams up to $q+1$, contradicting the smaller endpoint. From $4q+4$ count the unique possible delay among the next $m-1$ increases. Use $s=m$ when none occurs. For $m=2$ and $q=t-2$ the first improvement is at $t$. For $2R+1$ split at $s>R$ to locate one of the two prescribed strings.

Used in [G22](#g22), [G23](#g23).

### G22

[Result 33.4 (p. 107)](../manuscript/hat-thresholds.tex#L9296)

Inputs include [G21](#g21), [G03](#g03), [A08](#a08), [A12](#a12).

Fix $\Lambda=(2^{\beth_\omega})^+$ in the ground. Use the whole iteration as a hull parameter, bounds below $\Lambda$ and the finite partition theorem on an initial block of the required size. Bounded countable sequences give $\Lambda^{\aleph_0}=\Lambda$. Count antichain names at each cut before forming the next vertex set. The resulting continuum bound is attained by distinct stage Cohen stacks. This common cardinal imposes no common extension.

Used in [G23](#g23).

### G23

[§1 (p. 1)](../manuscript/hat-thresholds.tex#L77) · [Result 1.1 (p. 1)](../manuscript/hat-thresholds.tex#L112) · [Result 1.2 (p. 2)](../manuscript/hat-thresholds.tex#L140) · [Result 1.3 (p. 2)](../manuscript/hat-thresholds.tex#L149)

Inputs include [I10](#i10), [I17](#i17), [G13](#g13), [G20](#g20), [G21](#g21), [G22](#g22).

The title and abstract concern arbitrary strategies on countable binary stacks. The single sentences are characterized one at a time. The two-guess constructions allow different extensions for each finite length. The internal bound at fixed guess length and consistency of the external scheme over standard numerals have different quantifiers. No choice of the exact delay position is asserted.

This conclusion is recorded in its own right.

## Preparatory results

[A01](#a01) · [A02](#a02) · [A03](#a03) · [A04](#a04) · [A05](#a05) · [A06](#a06) · [A07](#a07) · [A08](#a08) · [A09](#a09) · [A10](#a10) · [A11](#a11) · [A12](#a12) · [A13](#a13)

### A01

[No. A (p. 109)](../manuscript/hat-thresholds.tex#L9340) · [Result A.1 (p. 109)](../manuscript/hat-thresholds.tex#L9352) · [Result A.2 (p. 109)](../manuscript/hat-thresholds.tex#L9414) · [Eq. A.1 (p. 110)](../manuscript/hat-thresholds.tex#L9439)

Inputs include ZFC.

The exponential bound uses independence only after grouping by shared input. The tilted variance is at most one quarter the squared range. For Bernstein, higher moments use variance times powers of a bound on the centered variable. A deviation from a fixed value by at most A on probability p gives variance at most A squared times p and centered size at most twice A. Nonnegative sums give multiplicative tails. A color class has disjoint inputs. The union and binomial bounds count all possible witnesses.

Used in [A02](#a02), [F08](#f08), [F13](#f13), [F18](#f18), [F21](#f21), [F22](#f22), [F26](#f26), [F29](#f29), [F34](#f34), [F38](#f38), [F40](#f40), [F44](#f44), [I11](#i11), [I14](#i14), [M17](#m17), [W20](#w20).

### A02

[Result A.3 (p. 110)](../manuscript/hat-thresholds.tex#L9447)

Inputs include [A01](#a01).

With disjoint input sets a bad event is independent of the entire Boolean algebra on nonneighbors. Induction through the neighboring events gives the conditional bound and positive avoidance. At degree zero use the independent product. If each event uses at most a inputs occurring at most b times, the degree bound is a times b minus a. Polynomial degree and a larger fixed exponent for the failure probability suffice even for exponentially many events.

Used in [F13](#f13), [F18](#f18), [F21](#f21), [F22](#f22), [F26](#f26), [F29](#f29), [F34](#f34), [F38](#f38), [F40](#f40), [F44](#f44).

### A03

[Result A.4 (p. 110)](../manuscript/hat-thresholds.tex#L9484)

Inputs include ZFC.

For any chosen buckets the requests confined there give a necessary deficit. From all unassigned requests in a largest partial assignment search alternating edges. A nonfull reached bucket would give an improvement. The reached buckets are therefore full with all their assigned requests reached too. All unassigned requests, including those with no choices, are counted, giving equality for integer capacities.

Used in [W21](#w21).

### A04

[Result A.5 (p. 110)](../manuscript/hat-thresholds.tex#L9511)

Inputs include ZFC.

Nonempty finite coupling polytopes with prescribed marginals are compact and convex. In the conditional version prescribe both joint laws with the same history marginal. Conditional products prove feasibility. Minimize the sum of squared positive excesses and differentiate towards any other law. Positive excesses normalized to sum one would contradict the weighted hypothesis. This produces a single law for all costs, even when the verifying couplings depended on the weights.

Used in [M07](#m07).

### A05

[Result A.6 (p. 111)](../manuscript/hat-thresholds.tex#L9552) · [Result A.7 (p. 111)](../manuscript/hat-thresholds.tex#L9590) · [Result A.8 (p. 112)](../manuscript/hat-thresholds.tex#L9639)

Inputs include [A06](#a06).

Put the common mass on the diagonal and couple the residuals to realize total variation. Conditioning on an event of comparison mass w costs at most twice the input distance divided by w when both masses are positive. The entropy chain identities follow by factorization on positive atoms. Binary curvature gives twice squared bias in probability and hence the square-root information bound for a fair sign. For a nonnegative weight supported on an event of mass q, its density there is q times the weight divided by its mean. Conditional Jensen gives both the second moment and entropy estimates after any observation.

Used in [M01](#m01), [M07](#m07), [M12](#m12), [M15](#m15), [M18](#m18).

### A06

[§A.4 (p. 112)](../manuscript/hat-thresholds.tex#L9658) · [Result A.9 (p. 112)](../manuscript/hat-thresholds.tex#L9677)

Inputs include ZFC.

On finite spaces convexity and two-factor normalization give Jensen, Hölder, duality and Cauchy–Schwarz. Atomwise averaging is orthogonal projection. The sign monomials are an orthonormal basis by independence and dimension. Dropping coordinates kills precisely the monomials involving a dropped coordinate. The nonconstant coefficients of a density give the stated variation estimate with factor one half.

Used in [A05](#a05), [A07](#a07), [M02](#m02), [M07](#m07), [M14](#m14), [W01](#w01), [W02](#w02), [W03](#w03), [W08](#w08), [W13](#w13).

### A07

[Result A.10 (p. 113)](../manuscript/hat-thresholds.tex#L9723)

Inputs include [A06](#a06).

In ZFC extend the cofinite family by successive decisions. On each fixed history length use atomwise ultralimits to get compatible finite projections. Increasing squared norms are bounded, giving a Cauchy sequence. Its limit in the completion represents the weak limit by density of prefix tests, and the uniform bound passes by truncation. Projections to increasing prefixes converge in norm. A bounded weak factor can be multiplied by a bounded strongly converging one by Cauchy–Schwarz, without exchanging the two limit orders.

Used in [M01](#m01).

### A08

[No. B (p. 113)](../manuscript/hat-thresholds.tex#L9768) · [Result B.1 (p. 113)](../manuscript/hat-thresholds.tex#L9783)

Inputs include ZFC.

The order by maximum coordinate bounds infinite squares by induction. Given the arity n relation at the successor of kappa, select minima and split by colors over all previous n-tuples. At most two to kappa nodes occur on all levels below kappa-plus. A never selected point determines an end-homogeneous branch of that length. The induced n-ary coloring there gives the next step. The arity one count starts the induction.

Used in [A09](#a09), [A13](#a13), [G22](#g22).

### A09

[Result B.2 (p. 114)](../manuscript/hat-thresholds.tex#L9830) · [Eq. B.1 (p. 114)](../manuscript/hat-thresholds.tex#L9839)

Inputs include [A08](#a08).

Close all proper faces of size d minus one under common witness functions. Recursively space labels above the earlier countable hulls. The first forbidden color would recover the omitted label at a fixed enumeration place while it varies. In the second color, replacing labels right to left keeps one common ordinal unchanged while the lower bound passes it. Intersections of the resulting good hulls are elementary with exact intersection tags. The empty intersection gives the whole structure. Countable elements have all their members in the model by an internal enumeration.

Used in [G03](#g03).

### A10

[No. C (p. 115)](../manuscript/hat-thresholds.tex#L9898) · [§C.1 (p. 115)](../manuscript/hat-thresholds.tex#L9910) · [Result C.1 (p. 116)](../manuscript/hat-thresholds.tex#L9977) · [Result C.2 (p. 116)](../manuscript/hat-thresholds.tex#L9999)

Inputs include ZFC.

Double perpendicular closure gives the complete algebra densely representing the preorder. Rank induction gives equality, substitution and bounded quantifiers. Disjoint mixing gives witnesses, using least ranks for a set of choices. Separation, collection, power set names, least-rank foundation and a ground well-order verify the axiom instances. Translation of finite deductions needs no transitive ground model.

Used in [A11](#a11), [A12](#a12), [A13](#a13), [G01](#g01), [G13](#g13), [I10](#i10).

### A11

[§C.2 (p. 117)](../manuscript/hat-thresholds.tex#L10059) · [Result C.3 (p. 117)](../manuscript/hat-thresholds.tex#L10098)

Inputs include [A10](#a10).

Regular inclusions preserve incompatibility and maximal antichains. Closing a downward closed set does not change the join of its image. Lifting gives the analogous assertion for a projection. The embeddings commute with bounded formulas by recursion. Old strategies still work on the set of old stacks because all finite tuples are old. No assertion is made on new inputs.

Used in [A12](#a12), [A13](#a13), [G01](#g01), [G04](#g04), [I08](#i08).

### A12

[Result C.4 (p. 118)](../manuscript/hat-thresholds.tex#L10166) · [Result C.5 (p. 118)](../manuscript/hat-thresholds.tex#L10211)

Inputs include [A10](#a10), [A11](#a11).

Countable antichains give ground range covers and nice bit codes, with defaults off a condition. Strengthening a prefix retains the suffix and lifts any extension. A successor antichain would be countably covered by its selected indices, although every index can enter. At limits take compatible prefixes above the finite root of a delta system and unite disjoint tails. A real name at a cut of uncountable cofinality has bounded support and the same deciding antichains are maximal at the smaller cut.

Used in [A13](#a13), [G01](#g01), [G22](#g22), [I06](#i06).

### A13

[§C.4 (p. 119)](../manuscript/hat-thresholds.tex#L10257) · [Result C.6 (p. 119)](../manuscript/hat-thresholds.tex#L10275) · [Result C.7 (p. 119)](../manuscript/hat-thresholds.tex#L10298)

Inputs include [A08](#a08), [A10](#a10), [A11](#a11), [A12](#a12).

Restriction to coordinates factors the order. A fresh bit separates a new row from every fixed earlier stack. Countably many coordinates per entry of a named list give a common ground support. Flipping finitely many bits suffices for homogeneity with checked parameters. The countably closed initial collapse adds no countable ordinal sequences, so arranges CH. At positive finite indices induction on the successor cardinal bounds the number of countable names and the distinct rows give the reverse inequality.

Used in [I06](#i06), [I08](#i08), [I10](#i10).
