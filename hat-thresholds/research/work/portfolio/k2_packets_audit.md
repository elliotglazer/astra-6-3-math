# Audit of the parity packets and their grant interface

I checked [the K2 draft](../run_coding_K2.tex) at lines 178–677, 1884–2162, 3822–4056, 6800–7112 and 7831–8119, together with the crossing argument at 680–839, the sparse groups at 2320–2393, the record erasures and simultaneous choices at 2838–3067, 3148–3228 and 3648–3772, and the relevant parts of the heavy comparison. The snapshot's SHA-256 is `644E6132C030AABC6A2B209CED9B10CF7D7B3CC888328106AA0C29A9F05AB609`. This review takes the private-mask and lifting machinery as inputs. It does not certify the complete forcing argument.

**Verdict.** The packet and interval counts work with the visibility conventions below, the inclusive cutoff in the [zero-private audit](k2_zero_audit.md) and the bounded correction for two short clusters. I found one incorrect inference in the appendix at 8083–8086. A local light-load bound repairs it without changing either target score. The [separate heavy-resource review](k2_heavy_audit.md) independently identifies the same issue.

## The correction

The second inequality of (H1) counts surviving probes meeting a heavy editable flag. It bounds the probes at *other buckets of the same heavy resource*, but excludes probes that use only light resources. Thus it cannot bound all queried entries at a direct predecessor by $2\delta d$. A predecessor may have many such additional probes.

The following passage can replace the counting step at 8083–8086.

> Take $\rho<\gamma p/8$ when choosing the light threshold in (L). Under (H1), $M_*$ is the only heavy resource. Each proper direct predecessor $M_*\setminus\{i\}$ is therefore closed and light. Fewer than $\rho d$ surviving probes query its editable flags. Each probe belongs to a single label, and a bucket has at most one editable entry per label. Consequently fewer than $\rho d$ entries of any one such bucket are queried. In every provisional choice it has at least $l_B/2-O_L(1)\ge\gamma p d/2-O_L(1)$ denied entries. For sufficiently large $d$ we can promote one unqueried denial in every required bucket.

The inequality on $\rho$ is available after $p$ at 5236–5244. It does not require selecting $\delta$ earlier. Count probes surviving the original preprocessing, including any later made impossible by substituting a reference value. This prevents the extra grant from reviving any open hit. All changed predecessor observer sets are subsets of $M_*$. Their union adds no observer to the charge for changing $M_*$. The one extra edit per bucket fits an additive increase of one in the chunk bound. If $h=0$ the instruction is empty.

## Local information and common winners

**The two information models.** The actors in the upper rule read the *answer* in a finite table at their apparent missing set $A$. A lower test label $i$ can see the whole state on each face missing $i$. To justify lines 219–224, the precise gate restriction should be read conditionally. With any specified open $i\in A$, the answer in the main rule can depend only on the candidate gate, if any, besides the visible program. A blind decision tree allowed to query that single gate and nothing else could not in general decide whether $A$ is closed. Such a decision tree is unnecessary. The table is filled in advance and read at the whole visible face as in 6836–6845. The appendix replaces the common hidden-bit restriction by its key-specific independence statement.

**Deletion and lookup.** For a survivor, omitting the seat leaves each earlier selected tag available and changes no comparison that caused a selection. This covers both the introductory fixed-order first scan and the maximum-gain version at 3836–3843. The same argument works for the second scan. It supplies the center and its masks from visible actors and the witnesses. The residual set at a free actor is $M$, including a deleted doubleton member. For a singleton with label $i$ it is $M\cup\{i\}$. On filling the sole possible pointing candidate $j$, the acting seat is in the indicated packet regardless of its true type. The parity term for $A$ uses the opposite side to that seat, as does the term for $B$. All other packet decisions need no signs at all. The actor therefore never needs its hidden sign to select a total parity. Subtracting all other first signs predicts its own bit.

At a displayed repeated label the single-mask test supplies agreement. At an actual singleton label $i$, the line with $M=A\setminus\{i\}$ and the recorded key restores the whole program by inserting $i$ and the predicted first sign. The actor itself need not know $i$. The program should include the distinguished labels, both public discard counts, the excess and covered-label data needed by the low rule, the residual seats and first signs, and any applicable selector data. The covered contacts of the omitted singleton need not be reconstructed. Distinct winning programs cannot share a local address at the same label. For a fixed factor and label there is only one actual numerical line. This is the locality qualification needed at 6867–6871.

**Ordinary and genuine packets.** Deletion at full rank $r_v$ and original seat $v$ changes inversion parity by $r_v+v$. If a marker is deleted the two possible minors place the surviving marker in the same slot in the ordered list of all other actors. This remains true when a third occurrence becomes a marker. Hence the two cofactor outputs differ. Nonmarkers alternate in their terminal segment. On one interval the singleton discrepancy is at most one plus the number of displaced pivot mates, at most three in the body and five in the appendix.

At a full cluster using genuine packets the two seats in each packet recover the same completion and have opposite $\alpha$. For the winning $\alpha$ values, the XOR on $A,B,A',B'$ equals the XOR $P$ of all first signs. Each side's rank correction occurs twice, and the opposite-side sign sums partition the seats. On $Z_1,Z_2,Z_3$ the XOR is again $P$, since the three offsets sum to zero. Comparing two profiles, complementary four-bit strings have the same XOR, whereas complementary three-bit strings have opposite XOR. For different $P$ use the first group, for equal $P$ the second. This gives a common winning label for two closed supported programs even if the seat order, public parameters and signs differ. Only *pairwise* intersections are asserted. A closed designation cannot change this winner because the actor's apparent missing set includes an open member of the cluster. At the two nonclosed boundaries $h=H$ and $c=C+1$ the singleton seats use ordinary ranks and still give one winner per intact pair. No common-winner estimate between such boundary programs is required.

## False insertions and cuts

A spurious open candidate must lie in $M$ and point to every other element of $M$. There is at most one. Apart from doubleton deletions, the free eligibility condition is uniform. In the singleton case the candidate must also point to the omitted label. This selects a union of tournament blocks and excludes its own block. A genuine open predecessor of $M$ cannot be in this selected union because it points back to the candidate. Deleting a doubleton actor can lower the repeated count by one, costing at most $2(C+1)$ actors on the relevant boundary.

For free seats, filling the moving marker removes precisely that seat from the free list. In a consecutive pair starting at rank of parity $G$, the other seat has side $G$ after the deletion in either order. All seats therefore have the same side assignment in the two completions. The union underlying the rank sum is fixed. The moving marker advances one rank unless a fixed marker lies in the gap. The number of such bad gaps is bounded by the number of fixed markers, at most $5+3H$ for any packet. In an uninterrupted quartet its rank runs through all four residues. The insertions of the other missing labels use the same outside singleton list.

For singleton seats, filling the candidate removes exactly the moving label $i$ from the ordered list outside the cluster. Reinserting it alone gives its old rank. For a tested pair or quartet away from the other missing ranks, all other insertion ranks and their marker identities are independent of which member moved. The new markers associated to $i$ are the other members of that group. Together with the moving packet marker they give the same union of marked seats, so the rank sum is constant. In the pair comparison the side assignment is identical, and in a quartet all four residues occur. This works for arbitrary signs, including signs at seats where a later switch changes the action.

A cut at a block or interval endpoint spoils at most one tested pair or quartet per endpoint. The two interval endpoints add at most eight lost positions. The eight-position neighborhoods at other missing labels suffice because the furthest selected group member is three places from its insertion slot. In the analogous chunk estimate the same two-endpoint charge is independent of chunk length. No sum over the number $G$ of selectable intervals is needed. For the sparse free-seat groups, discarding groups meeting a residual marker, a potential fixed-marker gap or an incomplete end costs $O(c+1)$ for fixed thresholds. Pairing complete groups from opposite ends then also balances the tilt except at the fixed middle window. The exceptions are determined before the sign choices and before opening gates.


## Crossing estimate for common columns

Here $M=2s+e$ denotes half the weight, unrelated to the missing set. The singleton cut is unchanged. Eligibility is exactly the side given by the full XOR of the distinct label bits. That side has weight at least $M-3$ and contains at least $(M-3-2e)/4=s/2-e/4-3/4$ singleton seats. Two alternating bit classes cost at most one in total, giving the stated singleton bound with $11/8$ in place of $3/2$.

On free seats it suffices to compare against one successful parity on each side, since $u_v=r_v\oplus p$ there. I get the following loss account relative to $f/2$.

* Deleting one marker of a pure pair gains three units at both markers, half-total up three. A crossing pair keeps the cut and the other marker remains in group five. Crossing actors on each side alternate within group two, costing one over the two sides. For $w\le c$ or $W_v\ge M+3$ the pair uses one side, with the surviving singleton in the same slot. Each exceptional pair has first prefix $M,M+1$ or $M+2$.
* For a heavy label with first three occurrences $v,w,x$, deleting a marker adds three at the hole and one at $x$, half-total up two. If $w\le c_-$ the cut cannot be reached before $w$ even with the gain of three, and the prefixes coincide thereafter. If $v>c_+$ both cuts are $c_+$. These pairs give opposite predictions. For $v\le c_-<w$ the first marker is a left deletion at $c_-$. For $v\le c_+<w$ the later occurrences are right deletions at $c_+$, except that for a triple the two later occurrences put their surviving mate in the same slot of group two. This gives an opposite pair. Removing each such consecutive pair preserves alternation in group three. The crossing groups cost at most one over both sides. Each remaining heavy marker has prefix in $[M-1,M+1]$.
* Prefix weights at markers are all distinct. On the union of the exceptional prefix ranges, charge one per pure pair and one half per heavy marker, at most $7/2$ in all.
* At a zero-weight hole the gain is four with half-total up two. The prefixes at most $M-2$ use the positive-weight actors through $c_{M-2}$ on the left. This includes equality when the cut occurs at the hole. The prefixes at least $M+2$ use the right at $c_+$. After removing already counted heavy crossings these are an initial and a terminal segment of the respective group five. Each of the three intermediate prefixes forms one gap with the same other selected markers and singletons throughout. Five alternating segments cost at most $5/2$.

The sum is eight, including the end gaps. At zero total weight all actors have prefix zero and the single occupied gap suffices. The completion test at 3962–3984 uses the same two successful parities even if the intended completed words coincide, by separating the column purposes.

## Octets, erasure and simultaneous rotations

**Octets.** The digits at 1913–1917 yield exactly the displayed row minima through weight four. For a fixed size word $r$, the words $r+e_j$ are distinct whenever defined, even if entries of $r$ coincide. The means of the four nonzero lower-bound rows at positive weight are $7/4,5/4,1,1/4$. The surplus over $2-r_j/2+r_j/64$ is at least $3/16$ for every occupied octet including those with the zero bound. The lower tail is exponentially small in the number $t$ of occupied octets. The dependency bound $4t^2$ follows by following one of at most $t$ successor words back along at most $t$ possible predecessor edges with four choices of target color. Empty octets contribute two hits in every color. The unused tail costs at most $7/4$. Taking XOR across intervals just translates the color tested on a single interval. Thus the additive constant and the coefficient $1/4-1/64$ are independent of $G$.

**Records.** The hole is a placeholder even when the original tag was empty. Keep a retained empty tag distinct from the erased placeholder. At $v\in S$ blanking $v$ leaves every match intact. A secondary label on $v$ is covered on a retained match and any new private carrier of that label must be the matched actor. Consequently $R(X-v)=R(X)$ and $l_v=l+2$. At $v\in F$ all labels survive and the matching does not change. In the retained list only a label on $v$ can trigger a further erasure, and a newly unique label on an unmatched seat is uncovered. A hidden old singleton cannot carry such a label as its secondary label. This proves the single simultaneous pass is exact, erasing at most three tags including the hole. Both the observed count of $T$ and $U$ change by at most six and each record key from $F$ occurs at most three times.

For a one-private match with $l_v=l+1$, the altered scan after $v$ is empty or ends in the loss of an old match. A newly matched old singleton would stop the chain on an addition. Thus old singletons stay unmatched. The other endpoint of $v$ must be repeated on the retained list, since otherwise its first old singleton carrier would take the vacated match. A newly unique retained label on an unmatched actor cannot have a hidden carrier for the same reason. The prediction of $R_v$ is exact. For all $v\in T(R)$, even in hypothetical tests, the only other erasure can be the last lost match or the sole unmatched remaining carrier of the repeated endpoint. The latter precludes any new match taking that endpoint. The earliest erased old match is $v$, so these keys are distinct. Interior changes use endpoints shared with adjacent changes. The two ends, $v$ and at most four changed singleton statuses justify the allowance ten for each of $|T|$ and $U$, allowing also one for the matching size in $U$.

When $l_v=l+2$ for a one-private match the chain ends with a gain. Only the final gain can be an old singleton. All old losses after $v$ retain repeated endpoints, and the sole possible newly private free carrier of the vacated endpoint is itself the first gain. Thus the record removes $v$ and possibly adds the final gained tag. Common matches retain apparent private-pair status, old losses after $v$ and gains from the old free list cannot be apparent private pairs, and a final gain from an old singleton can be one only if it was the first gain. In that case it has this status precisely when $v$ did. Conversely if $v$ had that status then all other carriers of its nonprivate endpoint were hidden singleton actors and such a first gain occurs. Hence $U$ is unchanged.

**One table for all tests.** At $l=C_{\rm match}-2$ all true singleton actors use the same cutoff and record. Since $\Pi(M\cup\{i\})=\Pi(M)+\pi(i)$, the selected interval is $a(R)-\Pi(M)$ or none. No actor needs the identity of its unseen label. The program needs the actual selection for its movable list. It suffices to retain the residue and cutoff indicator.

For each record key draw an independent uniform pair in $\mathbb Z/G\times\mathbb F_2^2$. A fixed test on $T(R)$ has independent trials of probability $1/(4G)$, mean at least $\beta d/(8G)$ and half-mean lower-tail bound $\exp(-\beta d/(64G))$. Taking the union over four colors and at most $\exp(\zeta d\log(6/\zeta))$ sets still gives exponential decay with the choice at 3749–3750. The free tests have mean at most $2d/G$ per residue and independent groups of size at most three, sufficient at threshold $4d/G$. One bad event per record uses $O(d)$ keys, each arising by erasing at most three tags and hence occurring in polynomially many records. This gives the stated simultaneous choice. Remove changed positions before pairing the movable lists. For two programs the two interval removals cost at most $6d/G$ and the final trimmings at most two positions, so the fixed linear intersection bound survives the choices in 4036–4045.

## Quotas and the matching cutoffs

The nomination variables $(b,a)$ are $(a_{\rm scan}+b_{\rm pair},r_{\rm excess})$ at 3869–3882. Use $\ell=b_{\rm pair}+2h$. The fixed repetition cutoff $C$ and the growing matching cutoff $C_{\rm match}$ play different roles. The credited baseline is
\[
 f/2+t/4=q+m/2+(a+h+c)/4.
\]
The large preliminary-excess branch subtracts $c/8+10$ and still gives $Q=q+m$ when $a\ge 2m+40$. At $\ell=C_{\rm match}-2$, the interval debit $(1/4-1/64)h+O(1)$ and the free sparse debit $c/16+O(1)$ leave $h/64+3c/16$ from those two variables. With $h$ bounded at this level, $b_{\rm pair}\to\infty$ and preferred bounded-discard programs are absent. At the next two levels free actors supply $f/2-O(1)$ before sparse deductions and the separate ordinary substitutions.

At a closed $M$ with $h=H$ or $c=C+1$, the apparent count at a doubleton may allow a candidate test but no false open candidate can occur. When $c>C+1$ a deletion cannot reduce the count to $C$ and the bound $c\le m+b+a+h$ excludes the preferred range for $h\le H$. A large-discard designation then costs at most $B_*/2+2$. The choices in 2126–2151 absorb these costs by choosing $H,A$ first, the favorable tilt $B_*$ next, $D$ large for its saturated case and $C$ last. The same order works with the sparse debit, provided the absolute sparse error is independent of the later group exceptions as stipulated at 6986–6994.

Given $w$ nominal singleton winners and an even movable list of length $l_B$, grant at least $l_B/2+\Delta$ there and pair the other winners separately. The total is at least $\lfloor w/2\rfloor+\Delta$. A child change loses at most one and affects a closed label outside the movable list. In the body an original preferred bounded-discard program has $W\ge Q+(a+h+c)/2$. The possible half-unit loss after reversal and the possible one-unit child loss occur in different cases. Subtracting $\lceil h/2\rceil$ and allowing half a point for rounding gives at least $Q-2$. A favored large-discard program pays the demotion $h$ from the tilt. Inside support except for such favored programs, all losses have fixed bounds and can be covered by the fixed positive surplus quota.

For the final switch I use the convention identified in the [zero-private audit](k2_zero_audit.md). At 2510–2519 and 6928–6936 give true resources of size $h\ge H_0$ the single alternating sign, including equality. At $h<H_0$ a singleton sees $j=h+1\le H_0$ and hence takes the enlarged block rule. Otherwise a chunk of paired singleton winners can have different switch indices at the equality boundary. This convention affects only fixed resources.

## Stronger endpoint

**Cluster count.** At 7910–7911 the first $4q+2$ labels may already leave a terminal cluster of at most six pairs. The extra singleton can therefore produce *two* short clusters. Allow both, or append it to the existing short cluster with no twin, leaving at most thirteen labels there. At most three full clusters are lost to distinguished labels. The pool bound changes by a fixed additive constant. For the new pairs in $E_P$ use the moved order only for ordinary sorting, leaving the original order for packet ranks and interval cuts.

**Both quotas.** Put $K=2b+a+h+c$, and let $u$ be the number of singleton labels without singleton mates. Among the $4q$ nondistinguished labels, exactly $K$ are nonsingletons, including removed labels. Thus $K-u$ is twice the number of pairs with neither member singleton. On an intact pair the two child keys coincide because twins share a cluster or both new mates are ignored by $\mathcal D_P$. Opposite $\beta$ bits give exactly one win there, as do consecutive ordinary ranks at $h=H-1$. A genuine packet preserves this count. Hence at the respective favored parities
\[
 W_\pm\ \ge f+(t-u)/4
       =Q+(a+h+c)/2+(K-u)/4.
\]
For even $h$ this pays $h/2$ on each side. For odd $h$ with $a+c>0$ or $K-u\ge2$ it pays $\lceil h/2\rceil$ on either side. In the remaining odd case every missing $i$ has a singleton mate $j$. Take the first such $i$. As $H$ is odd, $h+1<H$. Adding $j$ leaves the key unchanged and cannot trigger a packet, since its cluster is incomplete, distinguished or short and $M$ is closed. Thus $j$ nominates $p_P(M)\oplus\beta_j$. Count the extra half-unit on the original side if $\beta_j=0$ and on the reversed side otherwise. This chooses $r$ and $h-r$ in (S1) without using any hidden bits. Each quota now gives an integer score at least $Q$. The extra predecessor promotion proved above covers the possible one-point loss.

**Independence.** For fixed gates, an editable flag at open $i$ belongs to a full singleton cluster, so $i\notin E_P$. Its controlling key at the true missing set lacks that cluster. Every observed key at an apparent set containing $i$, or at a child of that set, contains the cluster for this same $P$. Keys for other $P$ use independent bits. Eligibility and trimming of editable entries are fixed independently of these bits by the genuine packet rule. Thus the entire collection of possible controlling bits for $i$ is jointly hidden from its provisional information, sufficient for an adaptive single query. For two different editable flags of $i$, conditioning first on the vector leaves independent basal pairs and shifts across their distinct buckets. The product bias is $O_L((\gamma p d)^{-2})$. The heavy comparison also conditions on the whole vector, so $B_*$ need not be independent of it. No downstream gate is needed to form an observed table at $i$, since candidate gates and common predecessors involve only $i$ and its predecessors. Use the local fallbacks before imposing the good-gate restriction. No global re-selection conditional on good gates is needed for this independence argument.

## Finite checks

I ran the octet check at 1935–1946 on the printed digits. The row minima for weights $0$ through $4$ are exactly those printed. For $5$ through $8$ the actual minima are $(0,0,0,0),(2,0,0,0),(1,0,0,0),(0,0,0,0)$. The weaker zeroes in the draft suffice.

I also ran the Python checks below. They verify all $11^4=14{,}641$ four-seat graphs with empty, singleton or pair tags on four labels, including 51,190 relevant deletions. The two one-private level changes occur 4,968 and 3,168 times respectively. The moving-marker comparisons use exact XOR masks of all seat signs on sampled layouts. They covered 5,822 eligible pairs and quartets. The crossing tests cover all six-seat words on three labels or empty seats plus 400 longer samples, with one sampled bit assignment per profile and every pair of successful parities. The worst sampled losses relative to $f/2$ and $s/4-e/8$ were $3$ and $1$. The finite checks serve as diagnostics alongside the arguments above.

<details>
<summary>Reproducible checks using Python 3.10 or newer</summary>

```python
from itertools import product, combinations
from collections import Counter
from random import Random

# None denotes a placeholder. An empty tuple is a retained empty tag.
def examine(x):
    n = len(x)
    cnt = Counter((a for t in x if t is not None for a in t))
    U = set()
    B = set()
    for v, t in enumerate(x):
        if t is not None and len(t) == 2 and U.isdisjoint(t):
            B.add(v)
            U.update(t)
    p = [sum((cnt[a] == 1 for a in t)) if t is not None else 0 for t in x]
    B1 = {v for v in B if p[v] == 1}
    S = {v for v in range(n) if x[v] is not None and v not in B and p[v]}
    F = {v for v in range(n) if x[v] is not None and v not in B and (v not in S)}
    R = tuple((None if i in S else t for i, t in enumerate(x)))
    rr = Counter((a for t in R if t is not None for a in t))
    T = {v for v in B if sum((rr[a] == 1 for a in x[v])) == 1}
    b2 = sum((all((rr[a] == 1 for a in x[v])) for v in B))
    return (B, S, F, R, T, len(B) - b2, len(B) + 2 * (4 - len(cnt)), B1)

def omit(x, i):
    return x[:i] + (None,) + x[i + 1:]
alltags = [(), *((i,) for i in range(4)), *combinations(range(4), 2)]
num = Counter()
for x in product(alltags, repeat=4):
    B, S, F, R, T, U, l, B1 = examine(x)
    predicted = {}
    free = Counter()
    for i in S | B1 | T | F:
        B_, S_, F_, R_, T_, U_, l_, B1_ = examine(omit(x, i))
        num['deletions'] += 1
        if i in S:
            assert l_ == l + 2 and R_ == R and (U_ == U)
        if i in F:
            assert examine(omit(R, i))[3] == R_ and l_ == l and (abs(U_ - U) <= 6)
            free[R_] += 1
        if i in T:
            target = examine(omit(R, i))[3]
            changed = [j for j in range(len(x)) if target[j] != R[j]]
            assert len(changed) <= 2 and min(set(changed) & B) == i
            assert target not in predicted
            predicted[target] = i
        if i in B1:
            assert l_ in (l + 1, l + 2)
            if l_ == l + 1:
                assert i in T and predicted[R_] == i and (abs(U_ - U) <= 10)
            else:
                assert U_ == U
            num['B1+' + str(l_ - l)] += 1
    assert max(free.values(), default=0) <= 3
    num['graphs'] += 1
print(num)

# Compare the constant term and opposite-side sign mask at each filling.
rng = Random(72881)

def packet(C, F, S, miss, G):
    j = 0 if G == 0 else 2 if G == 1 else 8
    labels = sorted(S)
    cmarkers = set(C[G * 2:G * 2 + 2] + C[G * 2 + 4:G * 2 + 6]) if G < 2 else set(C[8:])
    rank = 0
    for a in miss:
        aug = sorted([*labels, a])
        i = aug.index(a)
        rank += i + 1
        select = [i + 1 if (i + 1) % 2 == G else i - 1] if G < 2 else range(i // 4 * 4, i // 4 * 4 + 4)
        for t in select:
            if 0 <= t < len(aug) and t != i:
                cmarkers.add(S[aug[t]])
    order = sorted(cmarkers | set(F))
    rho = sum((i + 1 for i, v in enumerate(order) if v in cmarkers))
    if G == 2:
        return ((rank + rho) % 4, 0, cmarkers)
    side = {v: int(i in (2, 3, 6, 7)) for i, v in enumerate(C)}
    side.update({v: i % 2 for i, v in enumerate(sorted(F), 1)})
    side.update({S[x]: i % 2 for i, x in enumerate(labels, 1)})
    mask = sum((1 << v for v, s in side.items() if s != G))
    assert not mask & 1 << C[j]
    return ((rank + rho) % 2, mask, cmarkers)
stats = Counter()
for trial in range(150):
    n = 75
    seats = list(range(n))
    rng.shuffle(seats)
    for G in range(3):
        j = 0 if G == 0 else 2 if G == 1 else 8
        C = seats[:13]
        F = sorted(seats[13:38])
        S = {x * 10: v for x, v in enumerate(seats[38:])}
        miss = [u * 10 + 4 for u in rng.sample(range(-2, 38), 1 + trial % 3)]
        k = 2 if G < 2 else 4
        offset = 1 if G == 0 else 0
        for pos in range(offset, len(F) - k + 1, k):
            block = F[pos:pos + k]
            vals = [packet(C[:j] + [v] + C[j:], [i for i in F if i != v], S, miss, G) for v in block]
            if any((block[0] < v < block[-1] for v in vals[0][2])):
                continue
            assert sorted((v[0] for v in vals)) == list(range(k)) and len(set((v[1] for v in vals))) == 1
            stats['free', G] += 1
        for pos in range(offset, len(S) - k + 1, k):
            block = sorted(S)[pos:pos + k]
            if any((abs(v - a) <= 80 for v in block for a in miss)):
                continue
            vals = [packet(C[:j] + [S[a]] + C[j:], F, {i: v for i, v in S.items() if i != a}, miss + [a], G) for a in block]
            assert sorted((v[0] for v in vals)) == list(range(k)) and len(set((v[1] for v in vals))) == 1
            stats['singleton', G] += 1
print(stats)

# Recompute the temporary cut and all five sorting groups at each seat.
rng = Random(92001)

def profile(W):
    occ = {}
    for i, x in enumerate(W):
        if x != -1:
            occ.setdefault(x, []).append(i)
    T = [0] * len(W)
    for vs in occ.values():
        for i in vs[:2]:
            T[i] = 4 if len(vs) == 1 else 1
    return (occ, T)

def cut(T, M):
    for i, t in enumerate(T):
        M -= t
        if M <= 0:
            return i
    return len(T) - 1

def test(W):
    occ, T = profile(W)
    n = len(W)
    M = sum(T) // 2
    C = [cut(T, m) if m > 0 else -1 for m in (M - 1, M, M + 2)]
    wm = []
    v = 0
    for x in T:
        wm.append(v)
        v += x
    sing = {v[0] for k, v in occ.items() if len(v) == 1}
    bits = {i: rng.randrange(2) for i in occ}
    p = sum(bits.values()) % 2
    t_v = []
    u_v = []
    for hole in range(n):
        Wp = W[:hole] + [-2] + W[hole + 1:]
        op, Tp = profile(Wp)
        c = cut(Tp, sum(Tp) // 2)
        r = int(hole > c)
        u = r ^ p ^ (bits[W[hole]] if hole in sing else 0)
        lab = {}
        for i, x in enumerate(Wp):
            if i == hole:
                continue
            ans = (5, i)
            if x != -1:
                group = op[x]
                if len(group) == 1 and (i > c) == r:
                    ans = (1, bits[x], x)
                if len(group) >= 2:
                    a, b = group[:2]
                    if a <= c < b:
                        if len(group) == 2 and (i > c) == r:
                            ans = (2, x)
                        if len(group) > 2 and (i > c) == r:
                            ans = (3, x, i)
                    if (a > c) == (b > c) == r and i in (a, b):
                        ans = (4, x, i)
            lab[i] = ans
        order = sorted(lab, key=lab.get)
        mask = 0
        inv = 0
        for x in order:
            inv += (mask >> x).bit_count()
            mask |= 1 << x
        t_v.append((hole + 1 + inv) % 2)
        u_v.append(u)
    for vs in occ.values():
        if len(vs) == 1:
            continue
        v, w = vs[:2]
        if len(vs) == 2 and (w <= C[1] or wm[v] >= M + 3):
            assert u_v[v] == u_v[w] and t_v[v] != t_v[w]
        if len(vs) >= 3 and (w <= C[0] or v > C[2]):
            assert u_v[v] == u_v[w] and t_v[v] != t_v[w]
        if len(vs) == 3 and v <= C[2] < w:
            assert u_v[w] == u_v[vs[2]] and t_v[w] != t_v[vs[2]]
    e = sum((len(vs) > 1 for vs in occ.values()))
    f = n - len(sing)
    s = len(sing)
    loss = []
    for goal in product(range(2), repeat=2):
        hit = [goal[u] == t for u, t in zip(u_v, t_v)]
        a = sum((hit[i] for i in range(n) if i not in sing))
        b = sum((hit[i] and bits[W[i]] == u_v[i] for i in sing))
        assert a >= f / 2 - 8 and b >= s / 4 - e / 8 - 1.5
        loss.append((f / 2 - a, s / 4 - e / 8 - b))
    return [max((v[j] for v in loss)) for j in range(2)]
samples = [test(list(W)) for W in product(range(-1, 3), repeat=6)]
for _ in range(400):
    n = rng.randrange(17, 72)
    b = rng.randrange(1, n)
    samples.append(test([rng.randrange(-1, b) for _ in range(n)]))
print(len(samples), [max((v[i] for v in samples)) for i in range(2)])
```

</details>
