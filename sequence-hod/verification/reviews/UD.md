# UD · The diagram lower bound without Choice

**Result.** The argument of ChLow:main gives a transitive set model of ZFC with unboundedly many measurable cardinals from $\mathrm{ZF}+\mathrm{DC}+R_{\sigma_{\rm diag}}$. I found no missing large-cardinal or Choice hypothesis. The conclusion about consistency follows for $E_3(\sigma_{\rm diag})$. I checked the coding of histories in the form specified in ChLow:stages, the reindexing and stabilization, the two uses of the measurable-model construction, and the passage from a class to a set model.

I contributed the comparison of forced measures in D. Here I take D:parameter and D:choice as established results and test their applications. This reading covers the lower bound. It does not reprove the construction of the upper bound or characterize the exact consistency strength of the sentence.

## Texts used

SHA-256 digests identify the texts for the line references below.

| File | SHA-256 |
| --- | --- |
| `ChEnd.tex` | `464fa39f9c220af72c314b66152f76c0110bbb0ab55144429e367d56e37f4898` |
| `ChStart.tex` | `5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97` |
| `Chang.tex` | `92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9` |
| `D.tex` | `90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a` |
| `Diagram.tex` | `69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936` |
| `Intro.tex` | `914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9` |
| `Lower.tex` | `d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73` |

## UD1. Obtaining the class of values in the choiceless universe

Lower 8–36, Diagram 38–88, 124–211 and 213–346, Chang 17–65.

Let $U\models\mathrm{ZF}+\mathrm{DC}$ and suppose $V_\eta^U\models\sigma_{\rm diag}$. The guard gives a limit height, the true $\omega$, and the least nonzero ordinal $\Omega$ not enumerated by a function on $\omega$ in this rank. Each candidate enumeration of an ordinal $\xi\le\Omega$ in the universe has rank bounded by $\max(\xi,\omega)$ plus a fixed finite number. Consequently $\Omega=\omega_1^U$. The corresponding bound for a function from $\omega$ into the diagram set $M$ is $\max(\operatorname{rank}(M),\omega)$ plus a fixed finite number. The small names, their joint comparisons and the finite assignments to the formulas are also present. Relativization to the fixed set $M$ is absolute. This gives the same $P_0(p)$ in $U$ and uses no wellorder of $M$.

The following are the relevant Choice checks in passing from $p$ to the class $N$ of values.

* A countable family of names uses a countable union of countable sets of ordinals. Countable choice, available by dependent choice, suffices to enumerate that union. The additional limits in L:compress are indexed by the cuts of one countable wellorder. In the inverse enumeration an original successor position cannot become a limit of earlier positions, since its value has cofinality different from $\omega$. This gives the common small pattern needed even for an entire descending chain.
* If a set quotient has a nonempty subset with no minimal member, dependent choice produces a descending chain there. Countable choice lifts it to names. Compressing them together contradicts Foundation in the transitive set $M$. No class choice is involved. For the predecessor bound keep the part of a predecessor list through the upper name's maximum $q$ and place the rest at $q+\nu$ for the successive positive offsets $\nu$. This stays below $q+\omega_1$. Clause 4 applies by compressing the three lists together. Thus the set quotients of L:bounded are wellfounded, extensional and compatible under inclusion.
* The existential test transfers by compressing the parameter lists, taking one witness in $M$ with a small name and stretching its list by the same increasing map. The collapse consequently gives the prescribed finite truth tests in $N$. The strictly increasing ordinal projections are unbounded since they give sequences of every set length. Transitivity puts all ordinals in $N$.
* For an $\omega$-sequence of values, Collection bounds a set of possible names and countable choice selects one per entry. Compress all their lists together. The sequence of the resulting $v$-values is in $M$ by clause 1. The function and entry tests give the original sequence on stretching. In particular all ordinal streams of $U$ are in $N$.

Finite set formation and the history assertion now give the genuine Chang stages in $N$. In particular the existence test in Diagram 143–155 supplies each definable subset at the next stage. This avoids an assumption of Separation in $N$. The stream spaces are correct since $N$ contains all ambient streams. Hence $C=C^U\subseteq N$.

The argument in K:stages that $C$ satisfies ZF works in $U$. Use least stages of witness appearance for a fixed finite list of formulas to get reflecting stages. The least stages form a set of ordinals by Replacement without choosing any witnesses. For Power Set bound the stages of the subsets of a given set that occur in the union, using Separation from the ambient power set followed by Replacement. Thus $C$ is a definable transitive inner model of ZF with all ordinals and all streams. The proof needs neither Choice in $C$ nor equality of $C$ and $N$.

## UD2. Reindexing gives elementarity between set stages

Lower 38–73, Diagram 124–165 and 267–303.

Take the maps of ordinal indices definable with set parameters. Their restrictions to any list are sets. Continuity and strict increase preserve the cofinality test at an uncountable-cofinality index $\gamma$. Indeed, a countable cofinal sequence below $e(\gamma)$ would yield one below $\gamma$ by taking least arguments whose values exceed those entries. At successor indices use the requirement that successors go to successors. All the reindexed names are therefore legal. Preservation of joint patterns gives well-definedness and agreement on the finite family $\Phi$ in $N$. If all indices through $a$ are fixed, a name for an ordinal below $h_a$ and its reindexing agree through $a$. Joint compression with $d[\langle0,a\rangle]$ makes clause 4 applicable to these names, proving fixation of that ordinal.

The move from $\Phi$ to arbitrary formulas over **set** stages deserves attention. I use the specification at Lower 60–72 to read the stage assertion of L:formula. A witnessing history is a function on $\xi+1$ coding the stage and its satisfaction table at each index, using ordered pairs. The test that the displayed history works is the matrix of the corresponding existence assertion. After Boolean and existential expansion its truth transfers by the subformula convention. This is why the use of that particular encoding, including the test on the witness itself, matters. The mere existence of some history through the image ordinal would not identify the image of the given one.

The defining predicate for an unordered pair is likewise preserved by subformula closure for Pairing. This gives preservation of ordered pairs, finite tuples, and the old graph entries of a function. The image history is genuine by the history check in UD1. Reading its entry at $j_e(\xi)$ identifies $j_e(C_\xi)$ with $C_{j_e(\xi)}$ and its table with the full satisfaction table there. For any formula code $m$ and finite tuple $b$ in the original stage, the map fixes $m$ and takes its assignment to the entrywise image. Both membership and nonmembership of the coded pair in the table transfer. Thus

$$
C_\xi\models\varphi[b]
\quad\Longleftrightarrow\quad
C_{j_e(\xi)}\models\varphi[j_e(b)] .
$$

This comparison uses no truth predicate for a proper class. The elementary maps between these two set domains suffice for the applications below.


## UD3. Stabilization and the tail parameter

Lower 75–149, D 55–87.

For a sequence of successors $a_i$ as in the text, each interval $I_i=[a_i,a_{i+1})$ fits in every later interval at the same offsets. Each shift preserves order and continuity inside an interval. At a boundary $a_i$ there is no limit requirement since $a_i$ is a successor. At $\sup_i a_i$ the images remain cofinal below that same ordinal. The doubled placements used for $g_s$ also have these properties for every $s\subseteq\omega$.

Fix a name for an ordinal $\alpha$. Compare the images of its list under $g_s,g_{s\cup\{n\}}$ for $n\notin s$. On each interval other than $I_n$ the copies agree pointwise with each other. On $I_n$ the entire first copy precedes the second. Distinct old intervals have their images in this same strict order even when comparing the two different lists, since $2i+1<2(i+1)$. Positions outside the intervals are fixed. These are exactly the comparisons for $e_{n+1},e_n$, including for lists that skip $I_n$ or contain the supremum. Hence the sign of the ordinal comparison is independent of all other bits. If there were infinitely many strict signs, the set of initial bits selecting the larger side at every such coordinate would be obtained by Separation, using the fixed name and the bounded collapse evaluations. Flipping those bits in increasing order would give a strictly descending $\omega$-sequence of ordinals. This proves eventual constancy in ChLow:finite. It does not assert eventual fixation.

Now write $z(i)=h_{a_i}$, $\lambda=\sup_i z(i)$ and $r$ for the class of streams in $\lambda^\omega$ eventually equal to $z$. All are sets of $C$. In particular $z$ is an ordinal stream in $U$, and $C$ has the full stream space as well as Separation. Each $j_n$ deletes exactly entry $n$ of $z$ by the entry tests. It moves $h_{a_n}$ strictly upwards, so $h_{a_n}>\omega$ since the natural numbers and $\omega$ are fixed. This supplies the size observation at Lower 163 even when the indices start as low as possible.

The restriction of each $j_n$ to the ordinals is increasing, so $j_n(\xi)\ge\xi$ by ordinal induction. Choose one stage containing $z,\lambda,r,\lambda^\omega$ and all entries of these sets. The supremum test for the range of $z$ is absolute and still holds for the deletion stream in the image stage. Thus $j_n(\lambda)=\lambda$. This image stage contains all of $\lambda^\omega$ by the stage inequality. Membership in the eventual-equality class is absolute there by the finite tuple and function tests, and any two deletion streams agree beyond both deleted positions. Hence all $j_n(r)$ are the same set. There is no need for that common set to equal $r$.

Set $B=\operatorname{HOD}^C$ and $B_r=\operatorname{HOD}^C(r)$, with $r$ a fixed parameter. For $x\in B_r$ one may, uniformly, take the defining formula over $C$ to be the **fixed** decoder of a rank definition from D:parameter. A rank ordinal, a formula number and finitely many additional ordinals, or one ordinal coding them, are data for this decoder. Reflect the decoder and its uniqueness assertion to a Chang stage containing $x,r$ and the parameters. This avoids an appeal to reflection of an arbitrary variable formula over the class $C$. By UD2 the same definition holds uniquely at the corresponding target stages. The stage label and all the ordinal parameters stabilize by ChLow:finite, while the images of $r$ are constant. Hence $j_n(x)$ is eventually constant. This step uses $x\in C\subseteq N$ and the elementary maps on stages. It requires no assumption that the maps preserve $B_r$.

## UD4. Internal measurability

Lower 150–179, D:parameter and the measurable convention of Intro 123–128.

By D:parameter in $C$, both $B$ and $B_r$ satisfy ZFC. For $f:\lambda\to\alpha$ in $B_r$ with $\alpha<\lambda$, pick $m$ so that $\alpha<z(m)$. For $n>m$ the index maps of $j_n,j_{n+2}$ fix every index through $a_m$. UD2 therefore gives fixation of all possible outputs of $f$. Also $j_n(z(n))=z(n+1)$ and $j_{n+2}(z(n+1))=z(n+1)$. At sufficiently large $n$ the graphs of the two images of $f$ agree by UD3. Preservation of the graph pairs gives

$$
f(z(n))
  =j_n(f)(z(n+1))
  =j_{n+2}(f)(z(n+1))
  =f(z(n+1)).
$$

Consecutive equality on a tail gives constancy on that tail. Thus no such $f$ is injective. Since $\lambda>\omega$, this establishes uncountable cardinality in $B_r$.

For the ultrafilter calculation, throughout this paragraph take power sets and ordinal definability in the indicated models. In $C$ form

$$
\mu=\{X\in\mathcal P^{B_r}(\lambda):
   \exists y\in r\ \exists n<\omega\
      \forall i\in\omega\setminus n\ (y(i)\in X)\}.
$$

Every $y\in r$ gives the same test as $z$ and $r$ is nonempty. The class $B_r$ is definable inside $C$ by rank codes with $r$ as parameter, and this formula for $\mu$ is ordinal definable there from $r$ and $\lambda$. Every member of $\mu$ is already in $B_r$. Its hereditary members therefore have the required definitions too. This proves $\mu\in B_r$ even when neither the parameter $r$ nor the individual witness $z$ is in $B_r$.

Characteristic functions in $B_r$ give eventual membership or eventual nonmembership for every internal subset. Tail containment is closed upwards and under finite intersections and excludes singletons since $z$ increases strictly. For an internal list $(X_\beta:\beta<\delta)$ of members of $\mu$, with $\delta<\lambda$, form the function on $\lambda$ returning the least failing $\beta$ and returning $\delta$ if none fails. The codomain $\delta+1$ is still below the infinite cardinal $\lambda$. A constant eventual value $\beta<\delta$ would contradict the eventual membership test for that single $X_\beta$. The value must therefore be $\delta$, which puts the intersection in $\mu$. This proof covers the empty list and needs no simultaneous selection of tail bounds. Completeness is for lists **in** $B_r$. In $U$ the same ordinal $\lambda$ has cofinality $\omega$, so extending the conclusion to ambient lists would be unjustified.


## UD5. The forcing application inside $C$

Lower 180–188, D 29–68, D:parameter and D:choice.

The ground is fixed for all the choices of the sequence. Apply D:parameter **in $C$** with empty initial tuple and the one added set $x=r$. Its sole ambient axiom requirement is ZF, supplied in UD1. A possible containing set for coding the forcing is

$$
Z=\mathcal P^C(\lambda^\omega).
$$

This is ordinal definable in $C$ from $\lambda$, and $r\in Z$. The conditions can thus be taken to be the least ordinal codes for nonempty ordinal-definable subsets of $Z$ in $C$. The order and carrier belong to $B$. In particular, the represented sets need not themselves be hereditarily ordinal definable. The filter taking precisely those codes whose represented sets contain $r$ meets every dense family in $B$, since a miss would leave a nonempty ordinal-definable complement with no refinement in the dense family. The conclusion of D:parameter is

$$
B_r=B[G_r],\qquad G_r\text{ generic over }B
$$

for this set order. The parameter is the entire tail class as a fixed object. Allowing arbitrary members of its transitive closure as extra independent parameters would invalidate the preceding application of stabilization.

Since $\lambda$ is measurable in this extension by UD4, the truth lemma in the extension yields a condition $q\in G_r$ forcing measurability of $\check\lambda$ over $B$. The order, the condition and the ordinal are all in $B$. This is exactly the internal existential test for $\lambda\in T^B$ of D 37–39. The test only asks for some forcing condition. No normality assumption on the displayed $\mu$ and no preservation of $\lambda$ by unrelated forcing notions are required.

For every ordinal bound, choose a starting successor with projection above that bound and use consecutive successor indices thereafter. All interval lengths are one. This yields a larger $\lambda\in T^B$. The witnesses can vary with the bound. All ordinals of $B$ are covered and the assertions $\lambda\in T^B$ have just been verified with witnesses in $B$, so $B$ itself satisfies unboundedness of $T^B$. This does not require that any of the chosen projections or their sequences be definable **in** $B$.

D:choice now applies to the choice universe $B$ with the empty real and no prescribed start. Use the model called $C_r$ in D:real for that empty real and call it $D$ here. The uniformity of the construction (D 838–852) gives a formula defining $D$ in $B$, hence a definition in $U$ by first relativizing to $B=\operatorname{HOD}^C$ and then to $C$. In particular the assertion that an ordinal is measurable in $D$ is a fixed definable predicate in $U$. The model $D$ is transitive, contains all ordinals, and satisfies ZFC with unbounded measurables by D:choice. At no point did $C$ or $U$ have to satisfy a measurable-cardinal hypothesis.

## UD6. Obtaining a transitive set

Lower 190–209, D:union, Intro 112–145, Chang 516–544.

The second sequence in the proof has a different task. The first collection of sequences established unboundedness of $T^B$. Now keep the resulting $D$ fixed. Starting at any successor $a_0$, let $k_i$ be the least $D$-measurable above $h_{a_i}$. Choose the least successor $a_{i+1}>a_i$ such that $h_{a_{i+1}}>k_i$ and the interval length is at least the preceding length when one is prescribed. Such ordinals exist because the projections are unbounded and successor endpoints can exceed any given ordinal sum. The definitions from UD5 and the set computations for the projections justify recursion and Replacement in $U$. They do not need a class choice function.

For the new $\lambda,r$ we have

$$
h_{a_i}<k_i<h_{a_{i+1}}<\lambda,\qquad
D\subseteq B\subseteq B_r.
$$

For every $\alpha<\lambda$ there is some $k_i$ above $\alpha$ and below $\lambda$, and each such $k_i$ is a measurable of $D$. This proves the unboundedness assertion **in** $D$ because the ordinals are the same and the witness property has already been evaluated there. The sequence itself need not occur in $D$.

By UD4 this new $\lambda$ is measurable in the new $B_r$. In ZFC a nonprincipal $\lambda$-complete ultrafilter excludes cofinal maps from smaller ordinals, since bounded subsets are null. It excludes an injection $\lambda\to\mathcal P(\xi)$ for $\xi<\lambda$ by intersecting the measure-one sides of the $\xi$ bit decisions of such a map. This gives inaccessibility in $B_r$. A collapsing or short cofinal function in $D$ would persist in $B_r$. A failure of strong limit in $D$ gives by its own Choice an injection into $\mathcal P^D(\xi)$, still an injection into $\mathcal P^{B_r}(\xi)$. Thus $\lambda$ is inaccessible in $D$. No downward transfer of a particular measure on $\lambda$ is claimed.

The rank $V_\lambda^D$ is a set of $D$, hence a transitive set in $U$. Inside $D$ the inaccessible-rank argument proves satisfaction of ZFC for this set. In particular every domain there has size below $\lambda$, so regularity bounds ranks of functional images. The rank's own set satisfaction relation handles all formula codes for the schemata in this argument. Its wellorders belong to the rank. For each $k_i<\lambda$, the power set of $k_i$ in $D$, a witnessing measure and the tests of completeness in the smaller rank are available below $\lambda$ by finite rank bounds. Restricting the tests to that rank leaves a full nonprincipal complete measure there. The unboundedness just proved gives the internal sentence $\mathrm{CM}$. Set satisfaction on this transitive rank is absolute to $U$, including the recursive axiom test. This verifies the set-model conclusion as a single assertion, sufficient for the stated arithmetical consistency consequence.

## Scope of the lower bound

The upper implication of ChStart:main and ChEnd 109–125 is separate. It is unnecessary for the deduction from $\mathrm{ZF}+\mathrm{DC}+R_{\sigma_{\rm diag}}$. The theory $E_3(\sigma_{\rm diag})$ includes those hypotheses by Intro 140–148. For the other sentence $\sigma_{\rm str}$, the limit guard in Chang 516–544 makes the nested rank and its set satisfaction calculation genuine in an ambient rank, giving a transitive set model of ZFC with unbounded strong cardinals and therefore unbounded measurables. These checks give lower bounds for the two named sentences alone.
