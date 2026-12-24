# UB. Reindexing the diagram and recovering a measurable theory

## Verdict and scope

I checked ChLow:main from the rank hypothesis to the transitive set model, concentrating on the separate motions of intervals in ChLow:finite. **The argument works.** In particular the two choices at a single bit give the same ordered comparison for every setting of the other bits. The descent can be formed inside a single set of names. The conclusion is stabilization separately for each ordinal. It does not require that the images eventually equal the original ordinal.

This is a nonauthor mathematical reading of Lower.tex. I wrote the tableau forcing chapter ChB, which is not used in this lower bound. I use D:parameter and D:choice as established results and check their hypotheses and applications here. This report does not reprove the construction of D:choice or the upper bound for the diagram. The precise choices of finite syntax needed at ChLow:stages are recorded in UB2.

### Inputs and SHA-256

| File | SHA-256 |
| --- | --- |
| Lower.tex | d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73 |
| Intro.tex | 914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9 |
| Diagram.tex | 69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936 |
| Chang.tex | 92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9 |
| D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| ChStart.tex | 5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97 |
| ChEnd.tex | 464fa39f9c220af72c314b66152f76c0110bbb0ab55144429e367d56e37f4898 |

## UB1. From the rank to the class of values

Work in $U\models\mathrm{ZF}+\mathrm{DC}$. By Intro.tex lines 112–127 and L:formula, the rank witness is a full $V_\eta^U$ satisfying $G$ and containing a tuple $p$ satisfying $P_0$ there. The height is limit and $w=\omega$. A graph on $\omega$ into any $0<\xi\le\Omega$ has rank at most $\max(\xi,\omega)$ plus finitely many steps. The least nonsurjected ordinal test thus gives the actual $\Omega=\omega_1$. The small lists, pairs, names and finite tuples needed in the exterior tests all fit below $\max(\Omega,\operatorname{rank}(p))+\omega\le\eta$. This also bounds the graphs of ambient sequences into the fixed component $M$ of $p$. Each formula test inside $M$ has exactly its original set domain. This gives $P_0(p)$ in $U$ even for a rank height of countable cofinality, with no wellordering of $M$ or of the label set.

The uses of Choice in Diagram.tex lines 52–88 and 213–303 reduce as follows.

* Countable choice suffices to make the union of the countable ordinal ranges countable. Its closure adds at most one point per cut of a countable wellorder. A successor-place value cannot become a limit of earlier entries of this union, by its cofinality. A limit place in a constituent remains a limit after taking inverse indices. This gives the simultaneous small lists of L:compress. Extending the enumeration by ordinal addition gives a single map on $\omega_1$ usable for any new small witness as well.
* Joint compression of finitely many names preserves the comparisons on every subtuple by L:code clause 2. A true existential test on compressed parameters has a witness in $M$ with a small name by surjectivity. Composing its list with the common map supplies a witnessing name for the original parameters. Conversely compress any witness with them. This needs no choice over parameter tuples.
* An illfounded set quotient gives a descending sequence by dependent choice on a nonempty subset without a minimal point. Countable choice lifts the sequence to names. Joint compression contradicts Foundation in the ambient universe by producing a descending sequence of actual $M$-values. The predecessor calculation of L:bounded is unaffected. For a predecessor list keep its part through the parent maximum $q$, with a last such position $r$ by continuity. At each remaining $r+\epsilon$ substitute $q+\epsilon$. The restriction through $q$ stays identical, and joint compression with the parent permits clause 4. For $q<m+\omega_1$ the resulting maximum is below $q+\omega_1\le m+\omega_1$. This also brings distinguishing predecessors into the set quotient, giving extensionality. The set collapses cohere by predecessor closure.
* The resulting transitive class $N$ is definable from $p$. Induction through the fixed formulas gives their actual truth in $N$ using the existential argument above. The increasing ordinals $h_a$ on successor indices are unbounded, since $h_{\xi+1}\ge\xi$ by induction. Thus $N$ contains all ordinals. For any ambient sequence of its members, Collection bounds the possible names needed and countable choice selects one per entry. Compress the lists simultaneously. The small value sequence belongs to $M$ by clause 1. Under the map on $M$ induced by this compression's stretching function, it becomes the original sequence by the function and entry tests and fixation of the naturals. This proves in particular that $N$ contains all ordinal streams.

For Chang.tex lines 17–65, the union $C$ of the prescribed stages satisfies ZF under these hypotheses. The reflection argument for fixed finite lists bounds the least stages of witnesses on a set of input tuples. Replacement applies to these ordinal bounds without selecting the witnesses. An increasing $\omega$-chain of bounds gives the reflecting stage. Power Set uses the analogous bound on the appearance of subsets of a fixed member that occur in the union. Every stream enters through a sufficiently high stream space. This is the part of K:stages needed here.

## UB2. Preserving the stages with finitely many formulas

For an increasing continuous map $e$ as in Lower.tex lines 38–52, a positive limit of uncountable cofinality cannot go to an ordinal of cofinality $\omega$. A countable cofinal sequence in its image ordinal would pull back, by taking least indices reaching its entries, to a countable cofinal subset of the original limit. Successors go to successors. Hence lists stay lists, including at limit places by continuity. The maps used below are definable with set parameters. Clause 2 after joint compression makes $j_e$ independent of the name, preserving all tests in $\Phi$. In particular it is increasing on ordinals and $j_e(\xi)\ge\xi$. If $e$ is the identity through $a$, the old and changed lists of any name for a member of $h_a$ agree through $a$, since new indices from above $a$ remain above it. Compressing those two names with $d[\langle0,a\rangle]$ gives fixation by clause 4.

The stage assertion in Diagram.tex lines 124–165 is used with the syntax specified in ChLow:stages. A precise implementation is
$$
 \forall \xi\bigl(\operatorname{Ord}(\xi)\longrightarrow
                         \exists H\,\operatorname{Hist}(\xi,H)\bigr).
$$
Take $H$ on $\xi+1$ with ordered rows recording the stage $C_i$, its satisfaction table $S_i$ and the stream space $i^\omega$. The validity test on $H$ must occur under the displayed existential so its Boolean and existential expansion is itself among the subformula tests. The exact Pairing matrix in Lower.tex lines 65–67 preserves unordered pairs, hence Kuratowski pairs. One may encode finite argument lists by nested ordered pairs with a fixed terminator. Equivalently, for graph coding use exact Union as well, so all finite sets of pairs are preserved. These conventions can be stated in L:formula to make the syntax explicit.

In $N$ all histories are genuine. The stream spaces are full by UB1, and finite assignments and finite membership paths exist by the transferred finite operations. The truth clauses on all codes give actual set satisfaction by induction. Importantly, Diagram.tex lines 143–155 require existence of the indicated subset in the next stage for each code and parameter list. Merely testing subsets already available could lose a definable subset in a class with no established Separation. The converse test and the exact transitive base now give the correct successor stage, including over the empty domain. Limit unions are computed over all smaller ordinals. This verifies $C\subseteq N$.

Applying $j_e$ to a history gives a valid history through $j_e(\xi)$. Membership of each ordered pair in the graph transports its row to the row at the moved index. Thus $j_e(C_\xi)=C_{j_e(\xi)}$ as the image of a set, and the table is carried to $S_{j_e(\xi)}$. Both membership and nonmembership of a coded test in $S_\xi$ transfer to its image. Formula numbers are fixed and assignments are transported entrywise. This proves elementarity between the two stage structures for all formulas. Surjectivity of the map on the elements of $C_\xi$ is unnecessary.

## UB3. Moving the intervals independently

Write $\tau=\sup_i a_i$ and $\delta_i=\operatorname{ot}(I_i)$. A target block $I_k$ with $k\ge i$ receives the copy
$$
               a_i+\epsilon\longmapsto a_k+\epsilon
                      \qquad(\epsilon<\delta_i).
$$
The nondecreasing lengths imply $\epsilon<\delta_k$. Every copy stays strictly short of the next target beginning, even for equal lengths. The maps on block indices used by $e_n$ and $g_s$ are strictly increasing and cofinal in $\omega$. Thus the full maps are strictly increasing, including across the fixed exterior. I checked the following potential discontinuities.

* Each $a_i$ is a successor, including $a_0$, so no continuity is needed at a jump there. The image beginning is again a successor. Nonzero successor offsets give successors, and at positive limit offsets ordinal addition gives the required continuity.
* At $\tau$ the image beginnings are cofinal in $\tau$, even if infinitely many target blocks are unused. The point $\tau$ and all later ordinals are fixed. This covers a list that meets infinitely many blocks and explicitly includes their supremum.
* Unequal successive lengths, for example $\delta_0=1$, $\delta_1=\omega+1$, $\delta_2=\omega\cdot2+1$, leave unused terminal pieces. These do not create a discontinuity at a limit of the source. Requiring the starting points to be successors and the lengths to be nondecreasing is material here.

Fix $\alpha$ and one name $t[b]$ for it. For $n\notin s$, the following table gives the target block indices in the two ordered pairs of maps. Write $\epsilon_i=1$ for $i\in s$ and $0$ otherwise.

| Source | $(e_{n+1},e_n)$ | $(g_s,g_{s\cup\{n\}})$ |
| --- | --- | --- |
| $i<n$ | $(i,i)$ | $(2i+\epsilon_i,2i+\epsilon_i)$ |
| $i=n$ | $(n,n+1)$ | $(2n,2n+1)$ |
| $i>n$ | $(i+1,i+1)$ | $(2i+\epsilon_i,2i+\epsilon_i)$ |

For different source blocks the maximum target of the earlier block is strictly below the minimum target of the later block in either column. At the two tight boundaries in the first column one has $n-1<n$ when $n>0$ and $n+1<n+2$. In the second one uses $2i+1<2(i+1)$. Inside one block the two copies use exactly the same offsets if $i\ne n$. At $n$ every entry of the first copy precedes every entry of the second, even when the former has a larger offset. Outside the blocks both maps in each pair fix every coordinate. This proves equality of the entire joint patterns, including comparisons with fixed exterior entries, equality of repeated coordinates across the two lists, and the case $n=0$. If $b$ misses $I_n$, the two images in each pair coincide on the list.

Put $F(s)=j_{g_s}(\alpha)$ and $u_n=j_n(\alpha)$. Pattern invariance for equality and membership of the two ordinal values gives
$$
 \operatorname{cmp}(F(s),F(s\cup\{n\}))
              =\operatorname{cmp}(u_{n+1},u_n)\qquad(n\notin s),
$$
where the three outcomes are less than, equal and greater than. This comparison is independent of all the bits away from $n$. The orientation matters. If $u_{n+1}<u_n$, the larger side has bit one. If $u_{n+1}>u_n$, the larger side has bit zero.

Suppose $J=\{n:u_{n+1}\ne u_n\}$ is infinite and enumerate it increasingly as $(n_k:k<\omega)$. Start at
$$
 s_0=\{n:u_{n+1}<u_n\},\qquad
 s_{k+1}=s_k\mathbin{\triangle}\{n_k\}.
$$
At step $k$ the bit at $n_k$ is still its initial value. If it is zero, apply the displayed comparison at $s_k$. If it is one, apply it at $s_{k+1}$ in reverse. Both give $F(s_{k+1})<F(s_k)$. All earlier flips are immaterial by the full joint comparison. In particular the proof covers infinitely many positive and infinitely many negative signs in an arbitrary interleaving.

There is no need for a choice of a branch, a limit of $F(s_k)$, or a class of simultaneous evaluations. All lists used for this $\alpha$ are bounded by $\max(\tau,m(b))$. One set quotient with cutoff $\max(\tau,m(b))+\omega_1$ contains all the corresponding names, and the collapse defines $F$ on $\mathcal P(\omega)^U$. The proposed infinite descent is an ordinary set sequence in $U$, contrary to Foundation. Hence $J$ is finite, proving ChLow:finite.

## UB4. Deletion, the parameter and the measure

The ordinal stream $z$ with $z(i)=h_{a_i}$ belongs to $C$ because every ambient ordinal stream does. Thus $\lambda=\sup_i z(i)$ and its eventual-equality class $r$ are in $C$. Also $\lambda>\omega$. Indeed $j_0$ moves $h_{a_0}$ to $h_{a_1}>h_{a_0}$, whereas each natural number and $\omega$ are fixed by the tests in $\Phi$.

By the function and entry tests, $j_n(z)(i)=z(i)$ for $i<n$ and $j_n(z)(i)=z(i+1)$ for $i\ge n$. To test the supremum and the whole eventual-equality class, choose $C_\xi$ containing $z,\lambda,r,\omega$ and the full $\lambda^\omega$ as a member. By transitivity all the relevant streams occur there. Since $j_n(\xi)\ge\xi$, the target contains these streams as well. The assertion that $\lambda$ is the supremum transfers and is absolute for the image stream, whose supremum is unchanged by deletion. Thus $j_n(\lambda)=\lambda$. The definition of the tail class in the target therefore sees every actual candidate. Two deletion streams agree from the larger deleted index onwards, so the $j_n(r)$ all agree. They need not equal $r$. In fact each deletion changes all sufficiently late entries of the strictly increasing $z$.

For $x\in B_r=\operatorname{HOD}^C(r)$ use the rank coding in D.tex lines 55–95. There is one fixed formula expressing that a rank, a natural formula number, a finite tuple of ordinals and the parameter $r$ uniquely specify the given object by set satisfaction. This avoids varying a truth predicate for $C$ with $x$. Reflect that fixed definition and uniqueness to some $C_\xi$ containing $x$ and the parameters by K:stages. By UB2, $j_n(x)$ is its unique solution with the image parameters in $C_{j_n(\xi)}$. Each of the finitely many ordinal parameters, the rank code and the stage index has eventually constant images by UB3. The formula number is fixed and the images of $r$ agree. Consequently the defining structure and parameters are the same for all sufficiently large $n$. This proves eventual constancy of $j_n(x)$ for the chosen $x$. It does not use reflection of the target stage back to $C$.

Take $f:\lambda\to\alpha$ in $B_r$ with $\alpha<\lambda$, and choose $m$ with $\alpha<z(m)$. For $n>m$ both $e_n,e_{n+2}$ fix the entire initial interval through $a_m$. By clause 4 their induced maps fix every possible output of $f$. The first map sends $z(n)$ to $z(n+1)$, and the second fixes $z(n+1)$. This last assertion would fail with $j_{n+1}$ in place of $j_{n+2}$. For all sufficiently large $n$, preservation of graph evaluation and stabilization of the image of $f$ give
$$
 f(z(n))=j_n(f)(z(n+1))=j_{n+2}(f)(z(n+1))=f(z(n+1)).
$$
No injection of $\lambda$ into a smaller ordinal in $B_r$ is possible, proving uncountable cardinality there.

In $C$, define $\mu$ on the $B_r$-subsets of $\lambda$ by eventual membership along some $y\in r$. All $y\in r$ give the same answer, including $z$. This is an ordinal definition in $C$ using $r$, since membership in $B_r$ has the rank-code definition. All members of $\mu$ are in the transitive $B_r$, so $\mu\in B_r$. The argument allows $r$ outside $B_r$ and never assumes $z$ is available there. The external cofinal sequence is thus compatible with regularity in the inner model.

A characteristic function in $B_r$ stabilizes on $z$, so precisely one of each complementary pair belongs to $\mu$. The tail rule is upward closed, contains the full set, excludes the empty set, and is nonprincipal by strict increase. For a $B_r$-list of members of length $\delta<\lambda$, the first index of omission, with default $\delta$, defines a function into $\delta+1<\lambda$ since $\lambda$ is limit. An eventual value $i<\delta$ would contradict tail membership in the single set at $i$. Thus the default is eventual and the intersection is in $\mu$. This includes $\delta=0$. The completeness test is internal to $B_r$ as required by Intro.tex lines 123–128.

## UB5. Forcing possibility and the final rank

Apply D:parameter in $C\models\mathrm{ZF}$ with the empty tuple and the set $r$. It gives the choice model $B=\operatorname{HOD}^C$ and a set forcing extension $B[G_r]=B_r$. The truth lemma for the fixed assertion of measurability gives a condition in $G_r$ forcing measurability of $\check\lambda$ over $B$. Thus $\lambda\in T^B$ in the sense of D.tex lines 37–51. Taking $a_0$ with $h_{a_0}$ above any given ordinal and unit interval lengths thereafter gives unboundedness of $T^B$. The forcings and filters may vary with the bound. The base $B$ is unchanged and contains all ordinals.

D:choice therefore applies in $B$ with the empty real. Its uniform construction gives a fixed definable inner model $D$ of ZFC with unboundedly many measurables. In $U$, choose the least $D$-measurable above each $h_{a_i}$, then a sufficiently large successor $a_{i+1}$ above $a_i$ with $h_{a_{i+1}}$ above that measurable. To enforce the length condition also take $a_{i+1}\ge a_i+\delta_{i-1}$ for $i>0$. Unboundedness of the $h$ values and least choices give the recursion. The selected measurables are cofinal in the new $\lambda$.

For this new sequence use its own $r$ and UB4. Measurability in the choice model $B_r$ implies inaccessibility there. A short cofinal function from $D$ would persist in $B_r$, as would an injection of $\lambda$ into $\mathcal P(\beta)^D$ for any $\beta<\lambda$. Since $D$ has Choice, this rules out failure of regularity or strong limit there. Cardinality and uncountability likewise persist downwards. The cofinal sequence of selected measurables need not be an element of $D$. For each ordinal below $\lambda$ there is a larger $D$-measurable below $\lambda$, which is exactly the assertion required in $D$.

In $D$ the single set-theoretic theorem on inaccessible ranks gives $V_\lambda^D\models\mathrm{ZFC}$. In particular the scheme check can use the set satisfaction relation there. For a Replacement instance the domain has size below $\lambda$ and regularity bounds the ranks of the outputs. The argument is uniform in the formula code. The measures and the subsets and lists for their tests at each smaller measurable have rank below $\lambda$, giving unboundedly many measurables in this rank. The resulting transitive set belongs to $U$ and set satisfaction is absolute. Soundness gives the consistency assertion for $E_3(\sigma_{\rm diag})$ of Intro.tex lines 140–146. This argument uses neither the ambient measurable axiom of $E_3$ nor the positive hypothesis $\mathsf J$ of ChStart:main and ChEnd.

### A further consequence of the same selection

The last recursion can start above any bound while keeping $D$ fixed. Consequently $D$ has unboundedly many inaccessible limits of measurables. On one more application, choose such a $D$-inaccessible limit between each successive pair of $h$ values. The new $\lambda$ is again inaccessible in $D$. For every selected $\delta<\lambda$, its inaccessibility and the existence of measurables cofinal below it are correct in $V_\lambda^D$ by the same rank bounds. Thus one may obtain a transitive set model of ZFC with unboundedly many inaccessible limits of measurables. This consequence makes no claim of measurability of those limits in $D$ or of a matching upper bound.
