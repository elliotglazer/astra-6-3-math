# PG. Measurable limits and elementary rank segments

**Conclusion.** I find both assertions of ChML:main justified, as well as the separate ChUS:main and its stationary agreement assertion. I read all of §37 and the supplement, including their use of §36. The supplement has a different choice model from the simultaneous realization construction. Neither proof uses the other.

I checked the pertinent comparison, hierarchy, diagram and stage arguments against their stated interfaces. I assume the earlier results on wellfoundedness and lifting of diagrams (D:iteration), the choice background and uniform choice construction (D:parameter and D:choice), and the construction and tail-measure results of §36. I did not independently reprove all these earlier theorems. My earlier work includes the generic filter construction ChG and reviews of the term presentation and §36. I also considered the one-shift version of the fixed reflecting stage argument before this reading. ChG and the consistency upper bound are unnecessary here.

## PG1. Changing the spacing hypothesis

In D.tex 538–651 the decisive test is at 595–603. In each current transitive structure let $e$ be the domain of the distinguished records and $u$ its regressive labeling. One needs $u$ **in that structure**. A high starting rank contains the original function, and its image by the elementary maps is defined on the entire image domain, including any new elements at a limit. Restricting to a cut preserves the property. No simultaneous choice of labels in two different structures is required.

For a move at $\delta$, the record extension sees the same ordinal sets, functions and bounds relevant to spacing. If $e\cap\delta$ has measure one, normality gives a measure-one subset $s$ of constant label. Now $\sup(s\cap\xi)<\xi$ for $\xi\in s$, so a second use of normality makes this supremum constant, say $\rho$, on a measure-one set. Take $\rho<\xi<\zeta$ there. The supremum for $\zeta$ is at least $\xi$. This also tests the difficult case where the whole domain below the move is unbounded. Regressivity alone, without the fiber condition, would leave this argument incomplete.

By the seed calculation of D.tex 290–311 and (R3), the old $\delta$ disappears from the moving domain. It is absent on a padding side by the discrepancy rule. Earlier slots, power sets and sign tests are protected, including through limits by earlier representatives. Hence the disagreements strictly increase. The stationary repetition argument only needs this increase, the representatives of the disagreements and the opposite membership decisions at a double move. In particular, there is no need to press down on an entire labeling.

For D:unanimity the comparison of two copies and the lift to the higher rank use exactly those sign tests. A union of record families on the same domain has that domain. The cut on the larger side keeps every record at a retained slot. The labeling never enters a queried predicate. D:hierarchy then reconstructs a vector of traces on the internal power sets, using one record at a time. The trace at a slot agrees simultaneously on the checked set of old arguments by density of decisions. Thus normality and completeness apply to the internal functions and sequences. With empty base, the definition order gives Choice. The later use of spacing in D.tex 964–972 concerns exclusion of extra measures, which §37 does not require. This verifies the modification for a **set** of slots.

## PG2. Derivative indices and cuts

For each ordinal $\xi$ the test $\xi\in X_\alpha$ uses only $X\cap(\xi+1)$. At a successor every predecessor queried is below the point under test, and limits take intersections. This proves coherence for arbitrary set bounds and supplies one uniform formula in the two ordinal arguments. In particular $T_*$ can be used in another invocation of ChLow:limits.

The first paragraph of the proof of ChLow:limits works for each fixed unbounded class definition relativized to $B$, with its set parameters. The ambient sequence witnessing a limit point need not belong to $B$. Unboundedness below that ordinal is the same in both universes. For a uniform family of unbounded classes, taking least higher points on the current ordinal square, bounding those values strictly, then iterating through $\omega$ gives an arbitrarily high closure point in $B$. At any nonzero limit of closure points each pair of arguments already lies below one of them. These particular closed classes suffice, without a quantifier over arbitrary class predicates.

If $\alpha$ first witnesses boundedness, then $\alpha>0$. Take arbitrarily high $T$-points above $\alpha$ closed for all earlier indices. Each is a limit of members of every earlier derivative. Induction, starting with membership in $T$, puts it in $T_\alpha$, a contradiction. Applying the closure calculation to all indices gives membership through $\delta$ for a $T$-point $\delta$ passing it, since all indices below $\delta$ are covered. This proves unboundedness of $T_*$. A $T$-point $\Lambda$ approached by $T_*$ is itself in $T_*$ by the same induction, using the tail above each index.

At a point $\xi$ of $T$ outside $T_*$, first failure occurs at a successor $\beta+1\le\xi$. Earlier points of that label lie in $T_\beta\cap\xi$, which is bounded. Right addition of two preserves strict order and stays below the limit cardinal $\xi$ for $\beta<\xi$. The other labels separate the isolated members of $T_*$ and the endpoint. In particular the proof does not try to assign one spaced label to all of $T_*\cap\Lambda$.

For the transfer to the measurables $M$ of the one inner model $N$, the induction is restricted to $\alpha\le\xi\in d$. At $\alpha=\beta+1$ insist on $\zeta>\max(b,\beta)$ when taking the least point of $T_\beta$ below $\xi$ above a proposed bound $b$. This ensures both that $\zeta$ misses $T_{\beta+1}$ and that $\beta+1\le\zeta$, so it misses $T_*$ and is among the selected points. The induction is therefore applicable both to $\zeta$ and to $\xi$ at $\beta$. Limits include the diagonal $\alpha=\xi$. The second family of points is cofinal by the same least-point argument. All these bounds are ordinal statements with $M$ interpreted in $N$.

The first cut is at the measurable $\Lambda$ of $N$. The second is strictly higher, at an inaccessible of $B$ still inaccessible in $N$ by downward preservation of the absence of short cofinal maps and large injections into bounded power sets. The upper cut contains $\Lambda$ and its measure. Both cuts preserve every lower measurability test by the finite rank bounds for measures, subsets and short sequences. Derivatives at each smaller point consequently agree through its diagonal index. Inaccessible ranks satisfy the recursive axiom set by the single set-satisfaction assertion in §36. The argument makes no inference of higher Mitchell order.

## PG3. A common stage in the supplement

The relevant syntax is explicit in Diagram.tex 124–176. The history matrix with both arguments free transports an actual history. Exact pairing transports function values as well as finite assignments. Set satisfaction then handles **all** formula numbers even though only a fixed finite family is transported on the full class of collapsed values. The truth of a particular instance is tested by membership of its coded pair, and the image of that pair exists also for false instances. This does not require full elementarity on the class or any surjectivity. Applying clause 4 to a name for an ordinal below $h_a$, its reindexed name and the name for $h_a$ on a joint compression proves fixation below $h_a$ whenever the indices through $a$ are fixed.

The initial choice of $D$ is important. The empty real and default start in D:choice give a parameter-free definition over $C$ by relativization to $\operatorname{HOD}^C$. The chosen measurable between each pair of successive distinguished values makes $\lambda$ a limit of $D$-measurables. The inaccessible cut in $D$ follows as in §36. The tail-class parameter used to obtain this inaccessibility need not be fixed by a shift.

Every increasing ordinal stream of the ambient universe occurs in $C$. The supremum and entry tests in a sufficiently high transitive stage therefore give continuity of each $j_n$ at the suprema used here, including that of the reflecting stages themselves. Formula-by-formula reflection uses the least stages with available witnesses, and the countably many image bounds form a set by uniform evaluation of names. At their recursively enlarged limit $\eta$, continuity gives $j_n(\eta)\le\eta$, while an increasing ordinal map dominates the identity. The reflected definition and uniqueness of $(W,S)$ at the fixed $\lambda$, with $S$ the set satisfaction table, now give $j_n(W)=W$ and $j_n(S)=S$. As above, testing coded pairs in $S$ yields full elementarity for the restrictions. No definability of the shifts in $D$ is used.

## PG4. Critical orbits, ranks and lists

The interval lengths may increase strictly, leaving unused offsets. Each $e_n$ still misses the entire half-open interval $I_n$, and $e_{n+1}$ agrees with $e_n$ off $I_n$, including its right endpoint and the supremum of the intervals. Hence $e_{n+1}e_n=e_n^2$. Composition on a single representing name proves the same identity on values and thus on $W$. The distinguished value $z(n)$ moves under $k_n$ and is fixed, with every smaller ordinal, by $k_{n+1}$. In particular $c_n\le z(n)<c_{n+1}$. Strict increase gives
$$
k_{n+1}(k_n(c_n))=k_n^2(c_n)>k_n(c_n),
\qquad k_n(c_n)\ge c_{n+1}>z(n).
$$
The inequality suffices. Applying $k_n$ repeatedly puts its $(m+1)$-st iterate of $c_n$ strictly above $z(n+m)$. Any fixed ordinal in $[c_n,\lambda)$ would bound the whole orbit. The fixed ordinals below $\lambda$ are precisely those below $c_n$.

A short cofinal map into $c_n$ in $W$ would retain all its entries and domain while its image is cofinal in a larger ordinal. The same contradiction for a surjection from a smaller ordinal's power set works because the domain and all its members are fixed. This gives strong inaccessibility in $W$. By rank induction $V_{c_n}^W$ is fixed pointwise. For a true existential with parameters there, the least rank of a witness is uniquely defined in $W$ and fixed. That rank is below $c_n$. The least-rank formula is obtained uniformly on codes. The witness criterion thus proves full elementarity for the two sets and transfers unbounded measurability below $c_n$.

For a list in $W$, the candidate $X=k_n(\vec A)(c_n)$ belongs to $W$ and satisfies $k_n(X)\cap c_n=X$. Hence $c_n$ is in the image of the agreement set. It also belongs to the image of every internal club by closure, since the old club is pointwise fixed. Reflection of nonempty intersection proves stationarity for the clubs of $W$. External cofinality supplies the witnesses to the single unboundedness statement in $W$. Neither the cofinal list nor even one shift restriction can lie in $D$, where the height is regular and iteration of that restriction would supply a countable cofinal sequence. The calculation gives no common internal measures on the critical points.

## Inputs

SHA-256 digests of the versions used follow.

| Text | SHA-256 |
| --- | --- |
| Chang.tex | 92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9 |
| D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| Diagram.tex | 95e50d269ca245bd3e88a42c435fe75b5d20c011381c2cbda98f34911119acdd |
| Limits.tex | 7f4f335be20c552615788ac75cdc762799d1477fe9b5c48f2210d100255e8ccc |
| Lower.tex | 11566dfb77cb460d7f219a5cec72b2063b9a56f46ca63850e6c252f3776f8b84 |
| ChU-segments.md | e4646330c93d7fe157eb86a0990290ce9faa75c377d4196c477854bfc2150392 |
