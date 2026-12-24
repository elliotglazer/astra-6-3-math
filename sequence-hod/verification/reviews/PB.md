# PB. Realizing measurable limits simultaneously

**Verdict.** Both conclusions of ChML:main follow. I checked §37 in full, including the altered comparison hypothesis, use of the same records through the lifts, and construction of the two set models. The argument requires agreement on queries made by the hierarchy. It has no need for one generic extension realizing the records simultaneously.

This is a nonauthor reading of §37. I previously reviewed the reindexing argument in §36, wrote the supplementary argument ChUS:main and worked on the tableau forcing. I use ChLow:measure and its setting, D:record and D:iteration as established manuscript inputs. I checked the changed applications in D:compare, D:unanimity and D:hierarchy against their proofs. I do not reprove the iterability theorem or the diagram construction here. The supplementary result is discussed separately at the end.

| Reading | SHA-256 |
| --- | --- |
| Limits.tex | 7f4f335be20c552615788ac75cdc762799d1477fe9b5c48f2210d100255e8ccc |
| Lower.tex | 11566dfb77cb460d7f219a5cec72b2063b9a56f46ca63850e6c252f3776f8b84 |
| D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| ChU-segments.md | e4646330c93d7fe157eb86a0990290ce9faa75c377d4196c477854bfc2150392 |

## PB1. Which domain disappears at a move?

Limits lines 34–66, D lines 152–176, 230–263, 290–325 and 536–651.

Let $e$ be the current domain in a transitive comparison structure. The invariant is that this structure has a function $g$ on **all** of $e$ with $g(\xi)<\xi$ and with each fiber spaced. Transport the entire graph of the function by the iteration embeddings. Using only the pointwise images could leave some new slots uncovered. The property is first order and persists at direct limits by elementarity. Restricting to any set subdomain in the structure preserves it. An external partition of the now countable domain would be insufficient.

At an active $\delta\in e$, the measure of the record in the generic extension is a full normal measure there. The old bounds on each fiber below any of its members remain bounds. If $e\cap\delta$ were positive, normality applied to $g$ on it would give a positive fiber $s$. All its points are nonzero. For $\xi\in s$, $\sup(s\cap\xi)<\xi$. A positive set where these suprema all equal $\tau$ would have two points $\tau<\xi<\zeta$, since bounded sets are null. But then $\sup(s\cap\zeta)\ge\xi>\tau$. Hence $e\cap\delta$ is null. In the well-founded step the seed is $\delta$ and $\delta<p(\delta)$. Thus $\delta\in p(e)$ would give $\delta\in p(e\cap\delta)$, excluded by (R3).

The counterexample to guard against is a moving domain cofinal below $\delta$ whose image still contains $\delta$. Boundedness of $e\cap\delta$ can indeed fail in this application. The two regressions exclude positivity in exactly the measure being used. Neither requires absoluteness of stationarity between universes. A padding side has a larger next point.

Below the move, domain membership, power sets at earlier slots and their possible-sign tests persist. The first two follow from the critical point and lower rank calculation. The last follows by transporting the family in the formula for possible signs, even when individual names have high rank. At limits use the representatives of elements in the protected ranks. Thus first discrepancies strictly increase. The termination proof still applies. In the outer choice extension each countable limit stage represents the disagreement ordinal, and in a double move the common test subset, from earlier stages on both sides. Pressing down and countability give two stages with the same representatives and orientation. In a one-sided move the original disagreement ordinal is raised on just one side and fixed on the other through the later stage. In a double move the opposed answers at the original seed persist in the two images of the common subset. These contradict the demands of the common later representatives. D:iteration allows all the given records, without a spacing hypothesis.

## PB2. The cut in the unanimity proof

Limits lines 65–73, D lines 653–737 and 823–835.

In $B$ keep all least-rank records at each point of $d$. This set exists by Separation at each least successful rank followed by Replacement over $d$. The construction works for any specified family with this domain. For a proposed witness of two signs at level $\rho$, an inaccessible root rank may contain the family $F$, the labeling $f$, and the recursion through $\rho$ with its tables. D:record supplies the same decisions there for these records. There is no need to recompute least ranks after changing models.

Compare two copies carrying the same family, choosing the terminal orientation with $i(d)$ an initial segment of $j(d)$. The terminal singletons agree on common subsets at shared slots. A problem would arise from simply comparing the original terminal hierarchies at $i(\rho)$, which need not even be an ordinal in the target on the other side. Instead take a new inaccessible above both terminal heights, the original root height and $i(\rho)$. Such an ordinal exists in $B$ because the countability forcing preserves ordinals. D:iteration lifts both diagrams, with the former targets now entire inaccessible rank cuts by (R5). Therefore no subsets of listed cardinals are gained in the lifts. The old records have the same signs by D:record. Both lifted targets have height above $i(\rho)$.

Inside the lifted right structure the ordinal
$$
                      \sup\{\xi+1:\xi\in i(d)\}
$$
is available, and restriction below it gives exactly $i(d)$. This includes the case of no last common point, even if the next right slot equals the cut. Retain all right records at each retained slot. As the sign test at a slot uses just its own records, this restriction changes no answer there. The domain predicate now coincides on the two sides. The two transported labeling functions can differ. They are absent from the hierarchy predicates. The base and real in ChML:compare are empty.

Induct up to $i(\rho)$. At an identical level every query on a listed cardinal and a subset thereof is on a common subset in the two lifted structures, hence answered identically. All other incidence tests are false on both sides. Set satisfaction gives identical successor levels, with unions at limits. Thus the left image of the proposed witness is a common subset at the left image slot. The two transferred signs there contradict the comparison. For two families on the same domain, their union admits the original labeling. Each individual nonempty sign set is contained in the union's singleton on that hierarchy. Induction gives coincidence with both individual constructions. This argument requires no assertion about merging two differently labeled domains.

## PB3. Internal measures and Choice

D lines 741–821, Limits lines 71–73 and 129–131.

The hierarchy starting at the empty level has all ordinals, sees the whole set $d$ from a sufficiently long trace, and is transitive. Bounds on first appearance levels of witnesses for fixed formula lists give reflection. A bound on the levels of all internal subsets of a fixed member gives its relative power set. These arguments use the definable hierarchy in $B$ and no spacing. For each level the union contains traces of the predicates on its finite tuples. These traces suffice to reconstruct the earlier stages internally by absolute set satisfaction. The internal wellorder by first appearance and least definition uses the empty base. This gives Choice.

In this model $N$ take the carrier of pairs $(\xi,x)$ where $\xi\in d$ and $x\in\mathcal P^N(\xi)$. Intersect with a sufficiently late incidence trace. Grouping the pairs gives one vector in $N$. For each fixed $\xi$, take any one record at it. Unanimity and density force the indicated decision on each checked $x$. If a name gave a counterexample from the checked power set, one could strengthen to decide a particular checked element and obtain opposite decisions. Thus the whole component is forced to agree with the full measure on this carrier. Short sequences, intersections, regressive graphs and their constant fibers in $N$ have the same values in that extension. The witnessing constants are ordinals below $\xi$ and belong to $N$. Hence the component is a full internal normal measure. This establishes measurability at every slot in this one model. It says nothing about exhaustion of its measures. The prefix union and recognition arguments later in §5 are unnecessary.

## PB4. Choosing enough points and discarding enough points

Limits lines 7–21 and 78–146, Lower, proof of ChLow:limits.

For each required definable unbounded class of $B=\mathrm{HOD}^C$, its relativization is definable in the surrounding universe with the same parameters and ordinals. In the sequence producing ChLow:measure, put a member of this class between successive distinguished values, increasing the endpoint enough also to maintain nondecreasing interval lengths. Least ordinal choices work. The resulting supremum belongs to $T=T^B$ and is a limit point of the class. This property concerns ordinals and needs no internal copy of the countable construction. In particular we have arbitrarily high points of $T$ in each required definable closed unbounded class of $B$.

Membership in a derivative at $\xi$ through any specified ordinal index is a set calculation on the initial segment through $\xi$. An induction using only lower points at successor steps proves agreement with every longer calculation. This uniformity permits the two closure tests in lines 102–109. At a first failure of unboundedness, close above its index under the least-above functions for all earlier classes. For the diagonal test use the entire ordinal-indexed family, closing under argument pairs below the prospective closure point. In each case the range on a square is bounded by Replacement, and the limit of countably many strict increases is closed under all required pairs. The class of closure points is closed by the same two-argument bound. At a member of $T$ in the class each required earlier derivative is cofinal below the point. Induction rules out the first failure, then gives unbounded $T_*$. Choose $\Lambda\in T$ a limit of $T_*$. For each $\beta<\Lambda$ the cofinal tail of $T_*\cap\Lambda$ above $\beta$ lies in $T_\beta$, so induction gives $\Lambda\in T_\Lambda$.

The first-exit labels in lines 116–128 exist because the derivatives decrease continuously and $\xi\notin T_\xi$ at those points. If the first missing stage is $\beta+1$, earlier points of its label lie in $T_\beta\cap\xi$, which is bounded. Adding two on the right preserves distinctness and stays below $\xi$. Isolated members of $T_*$ form a spaced fiber, and $\Lambda$ has a separate label.

To test the loss of points of $T_*$ below $\Lambda$, fix a retained $\xi\in T_{\beta+1}$ with $\beta+1\le\xi$. Above any bound below $\xi$ and above $\beta$, the first point $\zeta$ of $T_\beta$ below $\xi$ is isolated in $T_\beta$. Since $\beta<\zeta$, failure at $\beta+1$ excludes $\zeta$ from $T_*$. Hence $\zeta$ is retained. The induction applies to $\zeta$ at $\beta$, and also to $\xi$ at $\beta$. This proves membership of $\xi$ in $M_{\beta+1}$, where the $M$ calculation is internal to $N$. At limits take intersections. The witnesses are ordinals, so no enumeration or class predicate external to $N$ is required inside it.

## PB5. The two cuts and the different supplementary result

Limits lines 148–163, ChUS:main and ChUS:segments–lists.

Isolated members of $T_*$ are cofinal in $\Lambda$ by taking the first member of $T_*$ above each bound. They survive in $M_*$, and $\Lambda$ itself is measurable in $N$. The first cut $V_\Lambda^N$ contains the cofinal witnesses. A larger $\Theta\in T$ is inaccessible in $B$ by D:record and in $N$ by downward preservation of inaccessibility between these choice models. The second cut $V_\Theta^N$ includes $\Lambda$ and its measure. In both ranks all tests for measurability below the height agree with $N$, since the ultrafilters, candidate subsets, bounded lists and functions have rank bounded by their underlying cardinal plus finitely many steps. At a point $\xi$ below the cut, the derivative recursion through $\xi$ is a set recursion there with the same initial data. Induction gives the same answers. The single set-satisfaction theorem at an inaccessible gives the recursive list of axioms of ZFC in each rank. Neither assertion requires a truth predicate for a proper class.

ChUS:main constructs a rank of the canonical choice model of §36. External shifts give elementary inclusions for a cofinal sequence of its ranks and stationary agreement for lists at the corresponding critical points inside that model. Those critical points have not been shown measurable there. Section 37 constructs a model from the selected set of slots, without using the shifts as embeddings of its ranks. No identification of the two choice models or sequences of witnesses follows from either proof. The derivative index here measures repeated unboundedness below an ordinal and carries no conclusion about the Mitchell order of a measure.
