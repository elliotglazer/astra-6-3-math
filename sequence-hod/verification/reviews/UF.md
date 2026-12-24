# UF · From separately possible measures to a transitive model

## Claim and scope

I find the inference in ChLow:main valid. In $\mathrm{ZF}+\mathrm{DC}$, a rank satisfying the specified $\sigma_{\rm diag}$ gives a transitive set satisfying the recursive theory $\mathrm{ZFC}+\mathrm{CM}$, where CM asserts that measurable cardinals are unbounded. Thus the internal consistency conclusion for $E_3(\sigma_{\rm diag})$ follows. The assembled specifications of the stage history, tuple coding and the uniform defining formula make the syntactic requirements explicit.

This is a mathematical check of Lower, its diagram input and its application of D:parameter and D:choice. I take these last two results as established in D, checking the hypotheses and precise conclusions used. In particular I use the definable model of D:choice only for the empty real. I do not reprove the underlying comparison of possible measures. My authorship of the forward realization section and the tableau decision argument has no bearing on these inputs. No large cardinal hypothesis on the ambient universe beyond the stated rank assertion is used here.

## From the witnessing rank to a class of values

Write $U$ for the ambient universe. The guard in L:guard makes the witnessing height $\eta$ a limit and its least nonzero limit ordinal the actual $\omega$. For each $0<\gamma\le\Omega$ every graph of a map $\omega\to\gamma$ has rank at most $\max(\omega,\gamma)$ plus finitely many steps, hence is in $V_\eta^U$. The least missed nonzero range is therefore the actual $\omega_1$. This argument uses wellordered targets. There is no cardinal comparison of arbitrary sets in $U$.

The same finite rank allowance covers all small lists, their finite tuples, the accompanying names and every map from $\omega$ into the transitive set $M$ in the parameter $p$. Existence of the pairs tested by the domain condition on $v$ is absolute in both directions. All tests relativized to $M$ have the very same domain, in particular those about histories. The outer condition of containing every countable list from $M$ survives because the entire graph of each such list is present. Thus $P_0(p)$ holds in $U$.

The following choice checks are needed to adapt L:collapse, L:bounded and L:closure.

* Countable choice follows from DC. For a countable family of lists the union of their ranges is countable. Its closure in the ordinals is countable because each new point corresponds to a cut of this countable wellorder. The inverse maps in L:compress respect continuity and successor positions. An entry of cofinality different from $\omega$ at a successor position cannot become a limit of a countable strictly increasing sequence below it. The enumerating map then extends to all countable ordinals as stated.
* The bounded quotient is a set. If a nonempty subset has no minimal element, DC gives a descending sequence and countable choice selects a representative of each entry. Compressing all of them together contradicts Foundation on the values in $M$. This avoids inferring wellfoundedness from mere absence of a descending sequence in bare ZF. For a predecessor of a name of maximum $q$, keep its initial part through $q$ and use the consecutive tail above $q$. Clause 4 applies after joint compression. The resulting maximum is below $q+\omega_1$, which is at most $m+\omega_1$ for $q<m+\omega_1$. Thus the smaller quotients are closed under representatives of all predecessors. Extensionality follows from the distinguishing predecessors supplied by the existential and atomic tests on common compressions.
* The compatible set collapses define a class $N$ by a formula with parameter $p$. Its elements are the name values. To take representatives for a countable sequence of values, first collect a set of possible representatives covering the sequence and then apply countable choice. Common compression and the function and entry tests transfer the sequence back from $M$ as in L:closure. The increasing projection ordinals are unbounded since each set restriction is a set by the collapse calculation. Thus $N$ is transitive, contains every ordinal and contains all ambient ordinal streams.

For K:stages the arguments giving ZF and reflection for the class $C$ of Chang stages require bounds on first witness stages for a fixed finite list of formulas. These are obtained by Replacement on the tuples from each current stage. Least stages suffice even if there is no way of selecting a simultaneous family of witnesses. At the limit of the resulting $\omega$-sequence each positive existential instance with parameters there already has a witness there. This proves reflection for the fixed formulas and allows the usual Separation and Replacement arguments. Bounding the first stages of the internal subsets of one set uses the ambient power set. In particular $C$ is an inner model of ZF in this application.

## Syntax of the stage test

The following check of ChLow:stages uses the specific encoding in assembled Diagram, L:formula. Mere existence of some history through each ordinal would not entail that the particular image history works. The test $\operatorname{Hist}(\xi,H)$ has both arguments free in $\Phi$. The pairing matrix has its output variable free as well. These two features also implement the subformula choices in the input Lower, lines 60–72.

In $N$ each such history is correct. The finite formation axioms give all actual finite assignments, including the empty tuple, and all finite membership paths. The natural numbers and the finite syntax tests are correct. Induct on the complexity of each formula code in the satisfaction clauses. At the empty stage there is no witness for an existential sentence. For a stage $X$, its table $S$ and successor $Y$, the existence demand
$$
 \exists z\in Y\ \bigl(z\subseteq X\ \land\
 \forall t\in X\,(t\in z\ \longleftrightarrow\
       S(e,\langle t\rangle{}^\frown a))\bigr)
$$
for every appropriate code $e$ and parameter tuple $a$ gives every actual definable subset, even when it is empty. Testing just the subsets already available in $N$ would leave this inference open. Conversely every extra element of $Y$ outside the base must arise from such a test. The entire stream space is present by the stream and history requirements, with precisely the hereditary base given by finite paths. At limits take unions. This proves that the stages in the history are the actual stages and that $C\subseteq N$. The empty stage convention concerns the recursion and permits the empty subset. It does not require an empty rank as a witnessing structure for $R_\sigma$.

For any one of the index maps $e$ used below, the rule sending the value of $t[b]$ to the value of $t[e\circ b]$ is definable and independent of the representative by pattern invariance for equality. Continuity preserves limits of the lists. At a limit ordinal of uncountable cofinality a countable cofinal sequence in its image would pull back to one in the original ordinal by taking least dominating indices. The rule therefore sends lists to lists. It preserves the fixed finite family of tests in $N$ by the collapse argument. Denote it by $j_e$.

The free pairing matrix gives $j_e(\{x,y\})=\{j_e(x),j_e(y)\}$ by transitivity. Applying this twice gives preservation of ordered pairs, and induction gives preservation of the codes of finite assignments ending in the empty set. The image of a working history is a working history through $j_e(\xi)$. Membership of the ordered pair at index $\xi$ in the original function therefore identifies the value at $j_e(\xi)$ in the new function. Its two components are $C_{j_e(\xi)}$ and the correct satisfaction table there. The formula numbers are fixed by preservation of zero and successor. Membership and nonmembership of a coded formula and assignment in the table now prove elementarity of the restriction between these set stages, for all codes.

In this last step all quantification over syntax can be performed on sets in $U$. Preservation of the finite diagram and of the free history test suffices. No truth predicate for $N$ or $C$ as a proper class has been used. A statement involving definable $e$ can be read for each defining formula. For the actual applications the two families of maps have uniform definitions with set parameters, so every needed restriction and every sequence of compared values is available by Replacement.

## Finite changes and the tail parameter

Let $I_i=[a_i,a_{i+1})$ have nondecreasing order types as in ChLow:finite. The offset map takes the left endpoint to the new left endpoint and all values strictly below the new right endpoint. At a boundary $a_i$ continuity is unnecessary since $a_i$ is a successor. At the supremum of the intervals the images are cofinal, and that supremum is fixed. Outside the moved part the maps preserve order and continuity as required. This handles unequal interval lengths, interval length one and names visiting infinitely many intervals.

For the pair $(e_{n+1},e_n)$ both copies of every block other than $n$ agree. The two copies of block $n$ are ordered, first entirely before second. The next original block goes to $I_{n+2}$ under both maps, giving separation even at the adjacent boundary. For $(g_s,g_{s\cup\{n\}})$ with $n\notin s$ the two possible target indices of block $i$ are $2i$ and $2i+1$. No copies from distinct original blocks interlace. The cross-list comparisons of entries within a coincident block are just comparisons of offsets. Thus the two patterns agree exactly, also when no element of the list uses block $n$. Since the value being compared is ordinal, equality and membership determine the sign.

For one fixed name the sign at $n$ is independent of all other bits. By Separation on $\omega$ initialize each strict bit to the larger side. If there are infinitely many strict bits, flipping them in increasing order gives a descending ordinal sequence by Replacement. Hence consecutive values agree eventually and the sequence stabilizes. The bound here depends on the individual ordinal. No eventual common map on a proper class is required.

Put $z(i)=h_{a_i}$ and $\lambda=\sup_i z(i)$. Each $j_n$ deletes entry $n$ of this stream because each index $a_i$ is sent to itself for $i<n$ and to $a_{i+1}$ otherwise. The function test and entry tests guarantee that this describes the entire image. In particular $j_0$ moves $z(0)$, while fixing all naturals and $\omega$, so $\lambda>z(0)>\omega$.

The stream, its supremum, its eventual-equality class $r$ and the full stream space $\lambda^\omega$ belong to $C$. Take one stage containing them. The elementary stage map fixes $\lambda$ by the supremum calculation for the deletion stream. The target stage is at least as high since the ordinal map is strictly increasing, and it therefore includes every stream in the original space. Eventual equality to the deletion stream is absolute there, so $j_n(r)$ is determined by precisely that class of streams. Deleting two different entries gives streams eventually equal to one another. Neither is eventually equal to $z$, by strict increase. The required conclusion is the common value of the $j_n(r)$.

For $x\in B_r=\mathrm{HOD}^C(r)$ use the uniform rank-code formula of D:parameter. The defining data consist of $r$, a rank, a formula number and a finite list of ordinal parameters. One fixed formula can take that list as a single coded tuple. Reflect this formula and uniqueness from $C$ to $C_\xi$ containing all the data and $x$. The image stage index $j_n(\xi)$ stabilizes, as does each entry of the finite code. The maximum of the finitely many stabilization bounds exists in $U$. Preservation of the tuple coding and the common image of $r$ give identical defining data in one identical target stage for all sufficiently large $n$. Elementarity there gives the same unique object. This proves stabilization for every $x$ needed, without reflection of a variable formula over a proper class.

## Where the measure exists

For $f:\lambda\to\alpha$ in $B_r$ with $\alpha<\lambda$, fix $m$ with $\alpha<z(m)$. If $n>m$, the index map $e_n$ fixes every argument through $a_m$. Clause 4 applied jointly to an ordinal name below $h_{a_m}$, its reindexing and the projection name shows that $j_n$ fixes all these smaller ordinals. The same holds for $j_{n+2}$. For large $n$ the two image graphs of $f$ agree by stabilization. Both are functions on $\lambda$ by the elementary stage test at a stage with the graph, domain and codomain. Ordered pairs in these graphs give
$$
 f(z(n))=j_n(f)(z(n+1))
        =j_{n+2}(f)(z(n+1))=f(z(n+1)).
$$
The second map fixes $z(n+1)$ because it fixes the projection index $a_{n+1}$. This proves eventual constancy on $z$. In particular $B_r$ has no injection of $\lambda$ into any smaller ordinal. Thus it sees an uncountable cardinal.

In $C$ restrict the eventual-membership test to $\mathcal P(\lambda)^{B_r}$. It has a definition with just $r$ and ordinals by substituting any witness $y\in r$ for $z$. The test is independent of the witness. The class $B_r$ itself is definable over $C$ by the hereditary rank codes. Every member of the resulting $\mu$ belongs to $B_r$, so $\mu$ is hereditarily ordinal definable with the permitted parameter and belongs to $B_r$. This reasoning uses no selection of a distinguished representative of $r$ in $B_r$.

The characteristic functions decide every internal subset, and strict increase excludes singletons. Given a list of positive sets of length $\beta<\lambda$ in $B_r$, the least omission map with default $\beta$ belongs to $B_r$ and has target $\beta+1<\lambda$. Any eventual value below $\beta$ contradicts positivity at that index. Thus the intersection is positive, including for the empty list. This is exactly the internal completeness from Intro. In $U$ the ordinal $\lambda$ has countable cofinality. The tails starting at $z(n)$ have empty intersection, so there is no corresponding ambient countable completeness assertion. The external sequence of tails cannot be an internal list of $B_r$.

## From possible measures to one height

Apply D:parameter in $C$ with the empty fixed tuple and the set $r$. This gives $B_r=B[G_r]$ for a set forcing in $B=\mathrm{HOD}^C$. The filter is generic over $B$ and the truth lemma for the fixed measurability formula gives a condition forcing measurability of $\check\lambda$. Hence $\lambda\in T^B$ in the exact sense of D, lines 37–50. This uses no claim that $r\in B_r$. The forcing, filter and condition may all vary with the chosen sequence.

Crucially, the ground $B$ is fixed before any sequence is chosen. Every ordinal belongs to it, and its forcing predicate is defined for this fixed formula. Starting the sequence above any prescribed bound gives a larger member of $T^B$ since the projections are unbounded. Thus $B$ itself satisfies the first-order unboundedness hypothesis of D:choice, and D:parameter gives ZFC there. With the empty real D:choice gives one transitive definable inner model $D$ with all ordinals and $\mathrm{ZFC}+\mathrm{CM}$. Substituting the definition of $B$ into this construction gives a definition in $U$. This is the step that combines the separate possibilities. Its conclusion neither requires simultaneous generic filters nor asserts that every member of $T^B$ is measurable in $D$. The spacing rule in D, lines 837–850, permits omissions at limit positions.

Fix this $D$. In $U$ successively take the least measurable $\delta_i$ of $D$ above $h_{a_i}$ and a successor index $a_{i+1}$ with $h_{a_{i+1}}>\delta_i$ far enough to meet the preceding interval length. For example one can insist on passing $a_i$ plus that length. This recursion has a first-order defining rule with set parameters, so Replacement gives the sequence. With $\lambda$ for this new sequence,
$$
             h_{a_i}<\delta_i<h_{a_{i+1}}<\lambda
$$
for every $i$. For each $\alpha<\lambda$ some $\delta_i$ witnesses in $D$ the existence of a measurable between $\alpha$ and $\lambda$. The entire sequence need not belong to $D$.

Use the newly associated $B_r$ for this $\lambda$ alone. It sees $\lambda$ measurable and thus inaccessible. In the common ordinals of $D\subseteq B\subseteq B_r$, a witness in $D$ to collapse or singularity would persist in $B_r$. Failure of strong limit in $D$ would by Choice there yield an injection from $\lambda$ into the subsets of some smaller ordinal. Its images remain distinct subsets in $B_r$ regardless of new subsets there. Thus $\lambda$ is inaccessible in $D$. This argument transfers only the large cardinal properties for which the downward test works. The measures below $\lambda$ used to obtain CM come directly from $D$.

## The recursive axiom set and internal consistency

A collection of metatheoretic proofs indexed by the standard formulas alone would be insufficient for the stated internal conclusion. The following single ZFC theorem is what the application needs. At any inaccessible $\lambda$, the set satisfaction relation of $V_\lambda$ accepts every code in the recursive axiom set of ZFC. Here is a uniform proof inside $D$.

1. By strong limit, regularity and induction, every earlier rank and thus every member of $V_\lambda$ has size below $\lambda$. The finite rank allowance gives power sets, wellorders, pairing and the other elementary operations. Transitivity and the ordinary rank arguments give the remaining elementary axioms.
2. Use the satisfaction relation of the set $V_\lambda$ as a set parameter. For an arbitrary code of a Separation instance and arbitrary admissible parameters, membership in the desired subset is a single satisfaction test with the formula number variable. Separation in $D$ forms that subset, still of rank below $\lambda$.
3. For any code of a Replacement instance with a functional antecedent, use the same satisfaction relation to define the graph on the specified domain in $D$. Its range has size below $\lambda$, so regularity bounds the ranks of its entries strictly below $\lambda$. This puts the range in $V_\lambda$. The syntax and satisfaction recursion therefore verify the entire axiom test at once.

This is one first-order result about a set. It can be relativized to $D$ from the formula-by-formula inner model input, since its proof uses finitely many instances of ZFC. The same applies to each fixed preliminary result used to reach this point. No assertion of satisfaction of the recursive axiom set by a proper class is required as a single predicate.

At $\delta<\lambda$ measurable in $D$, all subsets of $\delta$ in $D$, a witnessing measure, and the short sequences for its tests have rank below $\lambda$. The tests for being an uncountable cardinal agree as well. Thus CM holds in $V_\lambda^D$. This transitive set belongs to $U$, and its ordinal, syntactic and finite assignment data agree there. The set satisfaction relation computed in $D$ is correct in $U$ by induction on codes. In $U$ induction along any coded proof from the recursive axioms gives soundness using this relation, excluding a proof of contradiction. This verifies the internal assertion $\mathrm{Con}(\mathrm{ZFC}+\mathrm{CM})$ in ChLow:main and hence in the theory $E_3(\sigma_{\rm diag})$ of Intro. It does not turn a bare external consistency hypothesis into a proof of its own consistency.

## Further bounds and limits

In the assembled ChLow:limits, the same interleaving works for any one fixed definable unbounded class of ordinals in $U$, with parameters allowed. The class $T^B$ is such a class. The resulting $\lambda\in T^B$ is a limit of members of $T^B$. If another inner model $K$ regards every one of those ordinals as measurable, it has the indicated measurable limits. This is a conditional conclusion. For a first-order reading take each specified inner model definition separately. There is no need to quantify over arbitrary proper classes.

Under the hypotheses of ChLow:main alone, interleave first with the measurables of the fixed $D$, producing unboundedly many inaccessible limits of measurables in $D$. Interleave with that new definable class to find an inaccessible height of $D$ with these ordinals cofinal below it. All the indicated smaller tests are absolute to the rank, giving the stated set model. The word “unconditionally” in this corollary is relative to the standing hypotheses of ChLow:main. Explicitly saying “under the hypotheses of ChLow:main alone” would avoid ambiguity.

There is also a direct strengthening of the bound on the lower cardinals. Use Mahlo to mean inaccessible with stationarily many inaccessible cardinals below it. For $\lambda$ obtained by interleaving with the measurables of $D$, let
$$
 A=\{\delta<\lambda:\delta\text{ is measurable in }D\}.
$$
This is a set in $D$ and remains unbounded as a set of ordinals in $B_r$. Its limit points form a club there. Reason internally in $B_r$ with the ultrapower $i$ by its witnessing measure. Here completeness gives wellfoundedness within $B_r$, since a countable descent would give countably many positive membership tests with nonempty intersection. The map fixes smaller ordinals by completeness and moves $\lambda$ since the identity term is above each smaller constant. For any club $E$ in $\lambda$, its image $i(E)$ contains $\lambda$ by closure, since $E$ is unbounded there and its members are fixed. The target sees $\lambda$ inaccessible by downward absoluteness. Thus by elementarity every such $E$ meets the inaccessibles, making $\lambda$ Mahlo in $B_r$. Mahloness also passes downward to an inner choice model, since each of its clubs remains a club and inaccessibility passes downward. In particular the same target now sees $\lambda$ Mahlo. Apply the club argument again with the club of limit points of $A$, intersected with any final closed tail of $\lambda$. Elementarity now gives arbitrarily high Mahlo cardinals in this club in $B_r$. Each resulting ordinal is Mahlo in $D$ and a limit of measurables of $D$. These ordinals are unbounded below $\lambda$. The club and cardinal tests at each such smaller ordinal are in $V_\lambda^D$. Thus the same set model even has unboundedly many Mahlo limits of measurables. This additional inference uses no upward absoluteness of the measurability predicate on $A$.

Finally, for the separate guarded sentence in Chang, the ordinal gap above the nested rank puts all finite assignments and the actual hierarchy steps through that rank inside the outer witness. This part of K:guard is a finite rank and satisfaction argument available for a full ambient rank in ZF. The exhibited choice rank satisfies ZFC and has unboundedly many strong cardinals, hence unboundedly many measurables. Neither lower bound addresses the optimal hypothesis for an arbitrary separating sentence.

## Texts examined

The chapter labels above identify the shared arguments. The fully specified history test and ChLow:limits use the assembled texts.

| File | SHA-256 |
|---|---|
| input/Lower.tex | d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73 |
| input/Diagram.tex | 69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936 |
| input/Chang.tex | 92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9 |
| input/D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| input/Intro.tex | 914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9 |
| assembled/Lower.tex | 27b054b8197bb04bd91119c67a41a3cf60352fcb0fde4d8da1fa67a99f6352a9 |
| assembled/Diagram.tex | 95e50d269ca245bd3e88a42c435fe75b5d20c011381c2cbda98f34911119acdd |
