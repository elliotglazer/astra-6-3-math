**Version 1.0.0 research notes.** These calculations use the earlier ground and bound. In 1.1.0 take $W=\mathrm{HOD}^C$ and $\eta=(a^+)^W$. [The new argument](ApF-sources.md) gives the pairs, the core agreement and the check on the range of the refinement step. The local covering and finite-test arguments apply with these substitutions.

# Local sequences and finite tests

These calculations accompany section ApE of [the paper](../manuscript/sequence-hod.pdf). The mathematical starting point is §7, pp. 16–20 of *Coding a rank into the Chang model*, December 14 draft. Its Definition 1.1 specifies the target. The proofs here use the ordinary Prikry order $Q$ of $F_E$ and write $Q_K$ for the family supplying the tests. The reduction from ApE:bridge is independent of how its local hypotheses are obtained.

## 1. Transferring ordinal information

Work over $E\models T_m$ with its normal measure $F_E$ on $a$ and the set extension $V$ of ApA:tower. The ordinary extensions $E[q]$ by individual true sequences preserve the cardinals of $E$. The final tower need not preserve the size of $a$. Two uses of size in the proof therefore refer to different calculations.

* For labels, the charts together have size at most $\omega_1$ in $E$. A stream of their position indices in $V$ is captured in one $E[q_i]$. Its graph is coded below $a$ using a fixed enumeration in $E$ of $\omega\times\omega_1^E$, so it is old. The ideal of sets almost included in a chart is closed under finite unions by almost increase. This verifies the ground choice $M=E$ in ApB.
* The singular cardinal calculation takes place in $W[G]\subseteq E[q]$. The first two uncountable cardinals of $E[q]$ are distinct uncountable cardinals in $W[G]$ below $a$. The same downward argument keeps $a$ a cardinal. The sequence $q$ in that model witnesses cofinality $\omega$.

Set $C=C^V$. Suppose an ordinal definition in $C$ specifies $Y\subseteq\zeta$ by the test $\varphi(\xi,\vec\beta)$. One formula suffices, using set satisfaction at a specified rank to decode it. Take $\gamma$ so that $D_\gamma$ reflects the test for every $\xi<\zeta$. With $\dot S_\gamma$ the table name for this test, write $e_\gamma$ for the canonical ordinal expressions. In $E$ form
$$
 Y'=\{\xi<\zeta:\exists b\in\mathcal L\ \exists c\in Q\
 c\Vdash (e_\gamma(\xi),e_\gamma(\vec\beta),b)
                       \in\dot S_\gamma\},
$$
where ground entries stand for their checked names. The expression of a tuple uses its finitely many components. If $\xi\in Y$, take the label at any true sequence and use the truth lemma. If $\xi\in Y'$, choose a true sequence with the specified label through $c$. The label realization in ApB:labels is essential here, since correctness is guaranteed only at an actual row. This proves $Y'=Y$. A pointed ordinal code for the transitive closure of each $y\in\operatorname{HOD}^C$ is ordinal definable in $C$, including the distinguished point, using least rank codes. The recovered relation is actually well founded by the exhibited transitive collapse in $C$. It collapses in $E$ to the same object.

A definition using $q,x$ calls for a different use of the table. For $\nu$ above all their entries, encode the streams by one ordinal set, putting the entry $q(i)$ as an offset in interval $2i$ of length $\nu$ and $x(i)$ as an offset in interval $2i+1$. This is infinite even for constant $x$. Use the stream expression in $E[q]$ given by that enumeration. Raise to the reflecting stage and read just the row labeled by $\ell(q)\in E$. Quantifying over arbitrary labels here could give answers for other parameters.

## 2. Keeping the same ground for all streams

Put $\eta=(a^+)^E$ and $\theta=\eta\cdot\omega$. For $x\in E[q]\cap\eta^\omega$ the preceding code $z$ lies in $\mathcal P^C(\theta)$. Ordinal multiplication avoids any assertion that $\eta$ is a cardinal in $C$. Use the least-code order on nonempty ordinal-definable subsets of $\mathcal P^C(\theta)$, with its ordinal enumeration and with each test index $d_\xi$ for membership of $\xi<\theta$ recorded. One set of ordinals codes the order and the test indices and belongs to $\operatorname{HOD}^C$. ApD:subset gives one $W\models T_m$ containing this code inside $\operatorname{HOD}^C\subseteq E$.

The conditions containing $z$ form a filter by the intersection operation. If a dense set in $\operatorname{HOD}^C$ missed it, the nonempty remainder in $\mathcal P^C(\theta)$ would be ordinal definable in $C$. Its code would have no extension in the dense set. Thus $G_{q,x}$ is generic for this order over $\operatorname{HOD}^C$ and over $W$. This argument requires no agreement about ordinal definitions in $W$. Reading the codes in $C$ gives a definition from $q,x$ of the whole filter as an ordinal set. Section 1 gives $G_{q,x}\in E[q]$. All $W$-names then have the same evaluations in $E[q]$, and testing membership of the $d_\xi$ recovers $z$ in $U_{q,x}=W[G_{q,x}]$. This proves
$$
 q,x\in U_{q,x}\subseteq E[q].
$$
Measurables above the size of the fixed order survive in each $U_{q,x}$. One may therefore use a higher measurable in a local argument there.

## 3. Two cofinalities in the refinement argument

Fix $K\subseteq W$ and $Q_K$ as in ApE:bridge. Set $\alpha=(a^+)^K$. The ordinal $\eta$ is a cardinal in $K$, hence $\alpha\le\eta$. If $E$ had a countable sequence cofinal in $\alpha$, it would be an allowable $x$ and witness the same cofinality inside $U_{q,x}$. This contradicts the local cofinality test. In particular a sequence whose entries are merely less than $a$ would not suffice for this part. The first test ranges over $\eta^\omega$ as computed in $E[q]$.

Let $(Y_n:n<\omega)\in E$ consist of members of $Q_K$. There are two successive bounds.

1. In $K$ take $d:\alpha\twoheadrightarrow Q_K$, using the power set size there. In $E$ take least indices $i_n$ of the $Y_n$. Then $\gamma=\sup_n(i_n+1)<\alpha$.
2. In $K$ choose $v:a\twoheadrightarrow\gamma$ by the definition of $\alpha$. The least $v$-preimages $j_n$ of the $i_n$ have $\delta=\sup_n(j_n+1)<a$ in $E$, now by regularity of $a$.

The set $\bigcap_{j<\delta}d(v(j))$ is computed from data in $K$ and belongs to $Q_K$. This gives refinement for the whole external list. Neither the list nor its range has to be a set in $K$. The proof also works with a map $d$ whose range is cofinal under refinement, choosing $i_n$ with $d(i_n)\subseteq Y_n$.

## 4. Why local coverage of the entries suffices

For each $m>0$, let $(h_i:i<\omega)$ in $E$ be a sequence of good functions on $[a]^m$. Goodness means that for each $Y\in Q_K$ the function sends every increasing tuple from some $F_E$-large set into $Y$. For true $q$ put
$$
 x(i,t)=h_i(q_t)\qquad (i<\omega,\ t\in[\omega]^m).
$$
An arithmetic enumeration flattens the pairs into one stream in $a$. For every fixed $Y\in Q_K$, choose a witnessing set for each $h_i$ in $E$ and intersect them there. All points of $q$ from some $k_Y$ onwards lie in this intersection. Consequently
$$
 \forall i\ \forall t\in[\omega]^m\quad
   \min t\ge k_Y\ \Longrightarrow\ x(i,t)\in Y.
$$
The bound may vary with $Y$ but is independent of the row. In particular this holds for every final segment of $a$.

Take $r\in U_{q,x}$ increasing and cofinal of length $\omega$, almost inside every $Y\in Q_K$. The target is one common $k$ beyond which every matrix entry lies in $\operatorname{ran}(r)$, using the minimum tuple index as threshold. Two different local hypotheses suffice.

* If $H\in Q_K$ satisfies $\operatorname{ran}(x)\cap H\subseteq^*\operatorname{ran}(r)$, use $k_H$ and a second bound for a final segment above the finitely many exceptions. Their maximum works. In particular a covering calculation may start with $D=\operatorname{ran}(q)\cup\operatorname{ran}(x)$ and return coverage of $D\cap H$.
* Suppose $r$ instead almost contains the range of every such sequence in $U_{q,x}$. If the common bound failed, for each $k$ take the first pair in the enumeration past threshold $k$ whose entry misses $r$. The selected values are eventually inside each $Y$ by the displayed bound. In particular they tend to $a$. The selection uses only the matrix and $r$, so $U_{q,x}$ can take a strictly increasing cofinal subsequence of these values. Its range is disjoint from that of $r$, contrary to maximality inside $U_{q,x}$.

The conclusion survives in $E[q]$. There is no need for $r$ to remain maximal there. The empty family uses only existence of an admissible $r$, obtained with the zero stream as parameter.

## 5. Finite reduction

For good unary functions identify two when they agree on a member of $F_E$. If the quotient were infinite in $E$, take an infinite list there of distinct classes with chosen representatives. The pairwise disagreement sets have a common intersection in $F_E$. A single sufficiently late $q(k)$ belongs to the intersection and puts every value at that argument in the same $\operatorname{ran}(r)$ by §4. These values are bounded in $a$ by regularity in $E$, since $q(k)$ is just one ordinal in $E$. A strictly increasing cofinal $\omega$-sequence has only finitely many values below any bound. This rules out the infinite quotient.

Let $h$ be good of arity $m>1$ and use the one-row matrix. For late $x=q(k)$ all values of the section $h_x$ on tuples from the subsequent tail belong to $\operatorname{ran}(r)$. If $h_x$ fails the test at $Y\in Q_K$, homogeneity gives a single $F_E$-large set on whose tuples it always misses $Y$. Thus on a later tail all values are in the finite set $\operatorname{ran}(r)\setminus Y$. This finite set of ordinals already belongs to $E$. Color by its individual values and one extra color for all other values. A homogeneous large set cannot have the extra color since the later tail meets it in arbitrarily long tuples. Thus $h_x$ is homogeneous constant on a large set of inputs.

The resulting dichotomy is a predicate in $E$ and true eventually along $q$, so holds on an $F_E$-large set. The constant case yields a good unary function of the first argument, as the constant value can be realized by extending that argument inside any prescribed large set. For a good section, induction selects one of the finitely many unary representatives and a coordinate. An ultrafilter decides the finite choice on a large set of first arguments. In either case diagonal intersection ensures that every subsequent entry of an increasing tuple belongs to the witness set chosen for its first entry.

## 6. Uniformity for names

The finite unary list $g_j$ is fixed in $E$ before dealing with the individual sequence $p\in E[q]$ to be covered. A name for $p$ gives functions $d_n(v)$ of stems, using the unique decision of $p(n)$ below $a$ possible with that stem, and default zero. Compatibility for a common stem is what gives uniqueness. At each stem $u$, each entry $n$ and each number $m$ of appended points, the function $w\mapsto d_n(u^\frown w)$ either reduces on a large set to some $g_j$ on a coordinate or misses a fixed test $Y_{u,n,m}$. Arity zero always uses the latter case. For positive cases set $Y_{u,n,m}=a$.

The simultaneous control is different in the two coordinates of the construction. Intersect the $F_E$-sets over $n,m$ at $u$ and take a common $Q_K$-refinement $Y_u$ by §3. For the $F_E$-sets one can then diagonalize over stems by bounding their entries and omitting zero. The $Q_K$-sets require no diagonalization across different stems. Only one prefix $u$ of the actual $q$ is needed, chosen so that the remaining tail lies in the diagonal intersection. Then $p(n)\in Y_u$ for all sufficiently large $n$. Read each such entry by a deciding condition extending that prefix. Its additional tuple lies in the required $F_E$-set, ruling out the exceptional case. Hence
$$
     \operatorname{ran}(p)\subseteq^*
           \{ g_j(q(k)):j<b,\ k<\omega\}.
$$
Taking $p$ to be an admissible $r$ proves $b>0$.

Distinct representatives are pairwise unequal on a common large set. Each is nonregressive on a large set since normality would otherwise make it constant there, contrary to a final-segment test. On one further diagonal intersection, for all its points $x<y$, all the $g_j(x)$ are below $y$. Taking these finite sets at good arguments and using $[x,x+b)$ elsewhere yields the block function in $E$. For any true $q$ the finite initial changes affect only finitely many values. The family of tests belongs to $E\cap C$ and the block function itself is used only in the ground and the surrounding extension.
