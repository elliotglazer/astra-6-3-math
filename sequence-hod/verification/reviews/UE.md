# UE. The interval shifts and the tail measure

## Result and scope

**Verdict.** I find that ChLow:main follows with the stage-history coding specified in ChLow:stages. In $\mathrm{ZF}+\mathrm{DC}$, a rank satisfying $\sigma_{\rm diag}$ gives a transitive set model of $\mathrm{ZFC}+\mathrm{CM}$. The proof uses measurability in a model defined with one fixed set parameter. The measure there fails even countable completeness when tested against all the sequences of the Chang model. This distinction is essential to the proof.

I reviewed Lower.tex, in particular the reindexings, the passage to stage elementarity, the stability argument and the construction in $\mathrm{HOD}^C(r)$. I wrote the Chang chapter. I checked its use here with the weaker choice hypotheses. I use D:parameter and D:choice as established inputs and check how their assumptions are met. I have not rederived the comparison underlying D:choice in this review. The claims about the upper bound in ChStart and ChEnd are used only to identify the scope of the lower bound.

## Input texts

| File | SHA-256 |
| --- | --- |
| `ChEnd.tex` | `464fa39f9c220af72c314b66152f76c0110bbb0ab55144429e367d56e37f4898` |
| `ChStart.tex` | `5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97` |
| `Chang.tex` | `92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9` |
| `D.tex` | `90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a` |
| `Diagram.tex` | `69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936` |
| `Intro.tex` | `914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9` |
| `Lower.tex` | `d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73` |

## 1. From the rank to elementary maps of stages

At Lower.tex lines 16–36 the guard of L:formula makes the height of the rank a limit. Every function from $\omega$ into any one of its sets belongs to the rank by a finite increase of the rank bound. This includes surjections onto nonzero countable ordinals up to the proposed $\Omega$, giving the actual $\omega_1$. Small lists, their tuples, the names and the exterior membership tests for $P_0(p)$ are present by the same estimates. The formulas evaluating the set $M$ in $p$ have the same quantifiers over $M$. Thus the argument of L:guard works for the full rank in a universe $U$ of $\mathrm{ZF}+\mathrm{DC}$.

For L:compress countable choice suffices to handle the union of countably many countable ranges. Adding their limit points preserves countability, since a countable wellorder has countably many cuts. A countable descending list of names would give a descending membership list in $M$ on a single compression. For the set quotients, dependent choice produces a descending list if wellfoundedness fails and countable choice lifts it to names. The bounded predecessor calculation in L:bounded then gives the compatible collapses. In L:closure the relation naming an element is definable by these set calculations. Collection bounds a pool of possible names for all entries of one sequence, so countable choice applies to sets. The resulting transitive class $N$ of values contains all ordinals and all ordinal streams.

The K:stages argument for $\mathrm{ZF}$ in the Chang union works in $U$. For each fixed finite family of formulas, take bounds on least witness stages over parameter tuples in one set stage, using Replacement. Iterate these definable bounds and take the union at $\omega$. The existential witness criterion gives reflection. For the internal power set of an old set, the ambient power set bounds the collection of subsets to which the first-appearance calculation is applied. These arguments need no wellordering of a stream space. The same stream spaces, finite assignments and genuine satisfaction relations give $C\subseteq N$ by the history assertion of L:formula. No full axiom scheme for $N$ is needed.

At ChLow:stages the syntax of the history assertion matters. Use
$$
 \forall\xi\bigl(\operatorname{Ord}(\xi)\ \longrightarrow\
            \exists A\,\operatorname{Hist}(\xi,A)\bigr),
 \qquad A(\beta)=\langle C_\beta,S_\beta\rangle\quad(\beta\le\xi),
$$
where $S_\beta$ records satisfaction on the formula codes and finite assignments. The required test $\operatorname{Hist}(\xi,A)$ is a subformula with the history as a free argument. The next stage must contain a subset for every allowed code and assignment, as in Diagram.tex lines 143–157. This last requirement ensures completeness of the interpreted stage even without Separation in $N$.

A reindexing $e$ as in Lower.tex lines 43–52 preserves joint patterns, so the image of a name is independent of its representative and $j_e$ preserves all tests in $\Phi$. Pairing gives preservation of unordered pairs by its defining subformula and thus of ordered pairs. For finite graphs use also the corresponding subformula of Union, or encode finite tuples by nested pairs. Zero and successor give fixation of all natural numbers, hence of formula codes. Sending a genuine history to a history and evaluating its graph at $j_e(\xi)$ gives the stage $C_{j_e(\xi)}$ with its true table. Both signs of membership of a code and assignment in that table are preserved. This proves elementarity on each stage for all formula codes. It does not require elementarity on arbitrary formulas about $N$. The argument uses the explicit history coding in Lower.tex lines 60–72, since a bare existence test without the history relation as an available test would not by itself justify the inference.

## 2. Checking the maps and the strict comparisons

Write $b_*=\sup_i a_i$ and $\tau_i=\operatorname{ot}([a_i,a_{i+1}))$. A block moved to index $k$ is mapped by
$$
                 a_i+\xi\longmapsto a_k+\xi\qquad(\xi<\tau_i).
$$
All the placements have $k\ge i$, so $\tau_i\le\tau_k$ suffices even for very unequal interval lengths. The end of the image may leave unused space before the next block. The next starting point is a successor, where continuity is not required. At limit offsets the formula is continuous by ordinal addition. At $b_*$ the images of the starts are cofinal in $b_*$, which is fixed. Below $a_0$ and from $b_*$ on, the rules are the identity. Thus both $e_n$ and $g_s$ are strictly increasing and continuous and take successors to successors. A limit of uncountable cofinality cannot acquire cofinality $\omega$ under these maps. From a countable cofinal list in its image, taking least arguments with images above the listed values would give a countable cofinal list in the original limit. Consequently every list in L:lists stays a list, including a list approaching $b_*$ through infinitely many blocks.

For $n\notin s$, compare the two placements in each pair of maps from ChLow:finite. For $e_{n+1},e_n$ the two copies of block $i$ coincide at $i$ for $i<n$ and at $i+1$ for $i>n$. Block $n$ has images in $n$ and $n+1$ respectively. For $g_s,g_{s\cup\{n\}}$ the possible indices for block $i$ belong to $\{2i,2i+1\}$. Only block $n$ has two different placements, in order. In both pairs every copy from an earlier block precedes every copy from a later block. For a block with coincident placements, only the offsets matter. Outside the moving intervals all comparisons are unchanged. These facts also cover repetitions across the two copies and the case in which the name uses no entry of block $n$.

For an ordinal $\alpha$ fix one representing name. The sign of the comparison between $j_{g_s}(\alpha)$ and $j_{g_{s\cup\{n\}}}(\alpha)$ therefore agrees with that between $j_{n+1}(\alpha)$ and $j_n(\alpha)$, by equality and membership. If there were infinitely many strict signs, start with the subset of $\omega$ selecting the larger value at each such bit. Flip those bits in increasing order. The same sign rule applies with every choice of the other bits, so this gives an infinite strict decrease of ordinals. The initial subset and the list of flips use Separation and recursion with the given name and indices. In particular the reindexings may be defined with set parameters in $U$. This proves eventual equality of adjacent values and hence stabilization. It does not show that the stabilized value is $\alpha$.

There is a separate fixation test. If $e$ fixes the indices through a successor $a$, a name and its image agree through $a$ including their restricted domains. For a value below $h_a$ apply clause 4 of L:code with $d[\langle0,a\rangle]$ after compressing all three names jointly. Thus $j_e$ fixes every ordinal below $h_a$. This is stronger on the indicated interval than stabilization alone.

## 3. The parameter and the measure

The stream $z(i)=h_{a_i}$ belongs to $C$ by K:stages. It is strictly increasing. Also $h_{a_0}>\omega$, since $j_0$ moves $h_{a_0}$ to $h_{a_1}$ and fixes every natural number and $\omega$. In particular $\lambda=\sup_i z(i)$ is a limit above $\omega$. The set $r$ of streams in $\lambda^\omega$ eventually equal to $z$ belongs to $C$ by Separation.

The tests for evaluation on $\omega$ give
$$
 j_n(z)(i)=
 \begin{cases}
 z(i)&i<n,\\
 z(i+1)&i\ge n.
 \end{cases}
$$
The image stream has the same supremum. To transfer that fact and the definition of $r$, take a transitive stage containing $z,\lambda,r$ and the entire set $\lambda^\omega$. The target stage contains it too since $j_n$ is increasing on the ordinals and thus dominates the identity. The supremum is absolute there, so $j_n(\lambda)=\lambda$. The eventual equality test ranges over exactly the right streams. Thus $j_n(r)$ is the same set for every $n$, namely the class of streams eventually equal to $i\mapsto z(i+1)$. It is disjoint from $r$ because $z$ is strictly increasing. The proof uses constancy of these parameter images.

For $x\in B_r=\mathrm{HOD}^C(r)$ take an ordinal code of a definition over a rank of $C$ with $r$ as one fixed object, using D:parameter. One fixed formula in $C$ reads such codes by set satisfaction. Reflect this formula and its uniqueness assertion to a stage containing $r$, $x$ and the code data. The stage index and the finitely many ordinal coordinates of the code have eventually constant images, and the image of $r$ is constant. ChLow:stages gives uniqueness in a common target stage for all large $n$. Hence $j_n(x)$ stabilizes. This formulation works uniformly in $x$ using the code-reading formula, without a class truth predicate for $C$.

If $f:\lambda\to\alpha$ belongs to $B_r$ and $\alpha<z(m)$, both $j_n$ and $j_{n+2}$ fix the outputs for $n>m$ by the fixation test. The first map sends $z(n)$ to $z(n+1)$ and the second fixes $z(n+1)$. At sufficiently large $n$ they have the same image of $f$, so ordered pair preservation and functionality at a stage containing its graph give
$$
 f(z(n))=j_n(f)(z(n+1))=j_{n+2}(f)(z(n+1))=f(z(n+1)).
$$
Thus $f$ is eventually constant on $z$. An injection into a smaller ordinal is impossible, proving that $\lambda$ is an uncountable cardinal in $B_r$.


For the hereditary definability test form the following set inside $C$.
$$
 \mu=\{X\subseteq\lambda:X\in B_r\ \land\
        \forall y\in r\ \exists k<\omega\
           \forall i\in\omega\setminus k\ (y(i)\in X)\}.
$$
Since $r$ is nonempty and every two members agree eventually, this is precisely the test with $z$. Membership in $B_r$ is definable over $C$ by the hereditary rank codes in D:parameter. This gives a definition using only the ordinal $\lambda$ and $r$. Every $X$ admitted and all its hereditary members already belong to $B_r$, so $\mu\in B_r$. The convention on the fixed object is important. One does not assume that $r$ or any chosen representative of $r$ belongs to $B_r$.

The tail test gives a proper filter on $\mathcal P(\lambda)^{B_r}$. Characteristic functions in $B_r$ are eventually constant on $z$, so the filter decides each internal subset. Strict increase excludes singletons. For an arbitrary list $(X_i:i<\delta)\in B_r$ of members of $\mu$ with $\delta<\lambda$, form in $B_r$ the function
$$
        f(\beta)=\min\bigl(\{i<\delta:\beta\notin X_i\}\cup\{\delta\}\bigr).
$$
Its codomain $\delta+1$ is strictly below $\lambda$. If its eventual value on $z$ were $i<\delta$, then $z$ would eventually miss $X_i$. The default $\delta$ is therefore the eventual value. The internal intersection contains a tail and belongs to $\mu$. This includes the empty list and uses no uniform selection of tail bounds for the list.

An attempted extension of completeness to $C$ fails explicitly. Each $Y_n=\lambda\setminus(z(n)+1)$ belongs to $B_r$ using ordinal parameters and lies in $\mu$. Their intersection is empty. The sequence is in $C$ using $z$, and the proof shows that it cannot belong to $B_r$. This explains why K:noselect, concerning normal measures in $C$, does not apply to this construction.

## 4. The set model

Apply D:parameter inside $C\models\mathrm{ZF}$ with empty tuple and $x=r$. It gives a set forcing over $B=\mathrm{HOD}^C$ with $B_r=B[G_r]$. The truth lemma for measurability of $\check\lambda$ yields $\lambda\in T^B$. This works separately for each index sequence. Unboundedness of the $h_a$ permits arbitrarily high starts. For example, consecutive successors after a prescribed start have constant interval length. Thus $B$ sees $T^B$ unbounded, as the forcing test is its own first-order test and it has all ordinals.

D:choice with the empty real gives one definable $D\subseteq B$ satisfying $\mathrm{ZFC}+\mathrm{CM}$. Keep this same class when choosing the new sequence in $U$. At step $i$ take the least $D$-measurable $\nu_i$ above $h_{a_i}$. There are arbitrarily large successors with $h_a>\nu_i$, so one can require also that the new interval length dominate the preceding one. This is a definable recursion using ordinal minima. The inequalities
$$
             h_{a_i}<\nu_i<h_{a_{i+1}}
$$
give unboundedness of the $D$-measurables below the resulting $\lambda$ in $D$, even though the cofinal sequence itself is external to $D$.

By ChLow:measure this $\lambda$ is inaccessible in $B_r$. In the nested choice models $D\subseteq B\subseteq B_r$, failure of cardinality or regularity in $D$ would supply a witness in $B_r$. Failure of strong limit would give an injection in $D$ from $\lambda$ into the power set of a smaller ordinal, still an injection into the corresponding larger power set in $B_r$. Thus $D$ sees $\lambda$ inaccessible. In $D$ the usual inaccessible rank theorem gives $V_\lambda^D\models\mathrm{ZFC}$, and for each $D$-measurable below $\lambda$ the measure, subsets and completeness tests occur at ranks below $\lambda$. Hence this rank satisfies $\mathrm{CM}$. Its transitivity and set satisfaction are absolute in $U$.

The output is a full rank of $D$, with no claim of equality with $V_\lambda^C$. This agrees with the scope of K:size and ChStart:main. The conclusion implies the stated consistency assertion for $E_3(\sigma_{\rm diag})$ from Intro. It does not give a reversal of the upper bound of ChEnd:reflection or a lower bound for arbitrary separating sentences. For the separate sentence $\sigma_{\rm str}$ the nested rank and satisfaction check of K:guard applies directly to the full ambient rank, since the ordinal guard puts all the necessary finite assignments and subsets there.
