# The Chang model · Varying the domains of a normal ultraproduct

This note gives a consequence of the selection theorem in [the manuscript](../manuscript/sequence-hod.pdf), under **The Chang model**. It concerns the endpoint of the interval of alphabets below the first failure. The key case is a first failure of cofinality equal to the critical point. At that endpoint we use smaller alphabets varying with the index of the ultraproduct.

## KV1 · Statement

Let $U\models\mathrm{ZFC}$ and let $C=L(\mathrm{Ord}^{\omega})^U$. Use the stages of K:stages, starting at the empty set, taking unions at limits and putting

$$
 C_{\xi+1}=\operatorname{Def}(C_\xi)\cup
                     \operatorname{TC}(\{\xi^\omega\}).
$$

Here $\operatorname{Def}$ forms the subsets definable with individual parameters over the given set structure. For a finite list of bases $a_1,\ldots,a_n$, write $L(a_1,\ldots,a_n)$ for the union of the hierarchy starting at $\operatorname{TC}(\{a_1,\ldots,a_n\})$, iterating $\operatorname{Def}$ and taking unions at limits. In particular a base and its elements are present from the start.

Suppose $W=V_\lambda^C\models\mathrm{ZFC}$ and $\mu$ is a normal measure in $W$ on $\kappa$. A normal measure here is a nonprincipal $\kappa$-complete ultrafilter on an uncountable cardinal for which a regressive function on a large set is constant on a large subset. Let $M$ be the transitive collapse of the ultrapower of $W$ by $\mu$ using functions in $W$. For an ordinal $\alpha$, let $P(\mu,\alpha)$ mean in $C$ that every $\kappa$-indexed family of nonempty subsets of $\alpha^\omega$ has a selector on a member of $\mu$. A selector and its domain must belong to $C$.

Let $\beta$ be the least failing alphabet. By K:selection it is a cardinal of $C$ at least $\lambda$, and its cofinality in $C$ is $\omega$ or $\kappa$. Set

$$
 e=\begin{cases}
  0 &\text{if }\operatorname{cf}^C(\beta)=\omega,\\
  1 &\text{if }\operatorname{cf}^C(\beta)=\kappa.
 \end{cases}
$$

**Claim.** For every $\eta\le\beta+e$ and every ordinal stream $s$ of $U$,

$$
 V_\lambda^C\cap L(M,C_\eta,s)=M,\qquad
 V_\lambda^C\cap L(C_\eta,s)\subseteq M.
$$

The same statements hold omitting $s$ from the bases. In particular $\mu$ belongs to none of these hierarchies. This excludes $\mu$ from $L(C_\lambda)$ in both cofinality cases. When $e=1$, the allowed base $C_{\beta+1}$ includes the whole space $\beta^\omega$.

## KV2 · The measure and the varying bounds

The stage computation in K:stages gives two facts used here. The model $C$ contains every countable list in $U$ of elements of $C$. Each member of $C_\xi$ can be described by a stream into $\xi+\omega$, uniformly in $\xi$. Indeed one unfolds definitions into finite trees with ordinal stage labels, syntax and a finite list of stream leaves. A whole stream space is specified by its alphabet, and hereditary elements of stream graphs require only ordinal labels and finite tuple operations. Evaluation uses set satisfaction. An ambient countable list of these descriptions packs into one stream, giving the closure assertion.

The measure is normal in $C$. All subsets of $\kappa$ and all required sequences and regressive maps in $C$ lie in $W$ by rank. Any countable list in $U$ of members of $\mu$ belongs to $C$ and hence to $W$, so the intersection is large. We use “large” for membership in $\mu$. All final segments of $\kappa$ are large by completeness and nonprincipality.

For any limit $\theta$ of cofinality different from $\kappa$ in $C$, a function in $C$ from a large set into $\theta$ is bounded below $\theta$ on a large set. At larger cofinality this follows by the size of the domain. At smaller cofinality assign to each value the least index of a strict upper bound in a fixed cofinal sequence. One fiber is large by completeness.

Work in $C$. Use the following ordinals at index $i<\kappa$.

* If $\operatorname{cf}^C(\lambda)\ne\kappa$, put $\zeta_i=\lambda$. Otherwise choose a strictly increasing continuous sequence of limit ordinals $\zeta_i$ cofinal in $\lambda$, starting above $\omega$. Such limits are unbounded because $\xi+\omega<\lambda$ for every $\xi<\lambda$ by ordinal arithmetic in $W$. Put $W_i=V_{\zeta_i}^C$.
* If $e=0$, put $b_i=\beta$. If $e=1$, take a strictly increasing continuous sequence $b_i$ cofinal in $\beta$, starting above $\omega$.

A choice of ordinals $a_i<\zeta_i$ on a large set in $C$ has a common strict bound below $\lambda$ on a large set. For constant $\zeta_i$ use the preceding cofinality observation. Otherwise, at limit indices take the least $j<i$ with $a_i<\zeta_j$ and use normality. Successor indices form a null set by pressing down the predecessor.

For $e=1$, almost every $i$ has uncountable cofinality, so the same holds of $b_i$. Indeed, if indices of cofinality $\omega$ formed a large set, choose cofinal lists there in $W$. The two models agree on countable lists into $\kappa$. Press down each coordinate and intersect the countably many large sets. The common list would have distinct suprema. Thus for $e=1$ a stream into $b_i$ is bounded below some $b_j$ with $j<i$ at almost every index.

## KV3 · Prescribing an arbitrary stream in the collapse

Fix $s$ and an ordinal $\xi$ strictly above every entry of $s$. In $U$ form the ordered quotient of the functions $\kappa\to\xi$ belonging to $C$, ordered modulo $\mu$. This is a wellorder by the countable completeness just proved. It has order type at least $\xi$ by the constant functions. Choose one representative $f_n$ of order position $s(n)$ for each $n<\omega$. Their list belongs to $C$ by countable closure. In $C$ put

$$
                    s_i(n)=f_n(i).
$$

The domains below will all contain $\xi$ and all its elements. Consequently the terms below the constant $\xi$ will have exactly this ordered quotient. The stream term represented by $i\mapsto s_i$ will then collapse to $s$. In the version without $s$ put $\xi=\omega$ and omit the stream terms.

## KV4 · The structures and the witness selection

Fix an arbitrary ordinal $\gamma$. For each $i<\kappa$ use a transitive set $A_i$ with membership and the following distinguished objects and relations.

1. Include $\zeta_i,b_i,b_i+e,\gamma,\xi,W_i,s_i$ as constants, dropping the last one in the version without a stream. Include the graph $\rho\mapsto V_\rho^C$ through $\zeta_i$.
2. Include the graph $\alpha\mapsto C_\alpha$ through $b_i+e$, and $\alpha\mapsto\alpha^\omega$ for $\alpha<b_i+e$.
3. For every $\eta\le b_i+e$ include the two hierarchies with bases $(W_i,C_\eta,s_i)$ and $(C_\eta,s_i)$ through step $\gamma$. In each version a single graph indexed by $\eta$ and the step suffices.
4. Include satisfaction predicates for all the indicated Chang and definability levels, indexed also by the level, formula number and finite tuple of arguments.

More precisely, take the transitive closure of the set of constants and graph **values**, then close under forming finite sets by $\omega$ steps. This gives $A_i$. The graphs and satisfaction predicates are relations on this domain. Finite assignments are present, and all indices are present by transitivity. This entire family of set structures belongs to $C$ by recursion and set satisfaction.

We show that any family $\langle R_i:i<\kappa\rangle$ in $C$ with $\varnothing\ne R_i\subseteq A_i$ admits a selector on a large set. Call a description successful at $i$ if its value belongs to $R_i$. It suffices that the subsets are nonempty on a large set, with a default elsewhere.

Each element of $A_i$ has a description using ordinal labels, finitely many leaves in $W_i$ and finitely many leaves in $C_{b_i+e}$. To see this, use special ordinal tags for the distinguished objects, graph values and bases. Hereditary elements of $s_i$ are given by ordinal and finite set data. The sets $W_i$ and $C_{b_i+e}$ are transitive. Inside either hierarchy use finite trees of definitions as in KV2, terminating at its transitive base. Finite set formation adds a finite list of such descriptions. The finite ordinal data have a common wellordering, for example by bounding the labels by one ordinal and using length and lexicographic order. All these description tests are uniform in $C$.

First bound the $W_i$-leaves. Take the least $a_i<\zeta_i$ allowing a successful description with those leaves in $V_{a_i}^C$. Finitely many leaves suffice and $\zeta_i$ is a limit. KV2 gives a common bound $a<\lambda$ on a large set. A wellordering of $V_a^C$ in $W$ now allows these leaves to be encoded by ordinals. At an index we still require each such leaf to belong to $W_i$.

For the other leaves we obtain a common stream alphabet $\alpha<\beta$ on a large set.

* For $e=0$, each finite list of leaves in $C_\beta$ lies in some $C_v$ with $v<\beta$. At each index take the least such $v$ allowing success with the first bound. Since $\operatorname{cf}^C(\beta)=\omega$, these ordinals have a common bound $v_*<\beta$ on a large set. The alphabet $v_*+\omega$ suffices by KV2 and is below the uncountable cardinal $\beta$.
* For $e=1$, code the leaves in $C_{b_i+1}$ by streams into $b_i+1+\omega$. This alphabet injects uniformly into $b_i$ by coding the additional countable block and the first $\omega$ entries into $\omega$, fixing the intervening ordinals. Interleave the finite list of streams, using a zero stream when the list is empty. By KV2, on a large set there is some $j<i$ allowing a successful description using a stream bounded by $b_j$. Choose the least such $j$ and press down. The resulting fixed $b_j$ is the required smaller alphabet.

At each remaining index choose the least ordinal data permitting a successful stream. This uses only a wellordering of the finite data. The successful streams now form nonempty subsets of a single $\alpha^\omega$ on a large set. Fill in the other indices with the whole space, enlarging $\alpha$ to at least $\omega$ if needed. Apply $P(\mu,\alpha)$ and restrict to the intersection of the large sets. Decoding gives the asserted selector. In particular the construction never requires a simultaneous choice of one description for each index before applying $P$.

## KV5 · Identifying the collapse

Take the ultraproduct modulo $\mu$ with representatives $g\in C$ satisfying $g(i)\in A_i$ for $i<\kappa$. For each fixed formula its pointwise truth tests belong to $C$ by set satisfaction. For an existential formula with a large successful set, the possible witnesses give exactly a family as in KV4. Choose on a large subset and use a default elsewhere. The resulting term witnesses the existential in the product. This proves the existential step of Łoś in both directions, since a witness term gives pointwise witnesses on a large set by the induction hypothesis. The atomic and Boolean steps use the definitions and the ultrafilter laws.

Extensionality transfers. A descending membership chain would give, in $U$, countably many representatives and countably many large membership tests. At a common index they would contradict Foundation. Thus we have a transitive collapse $T$ with all the indicated extra relations. The natural numbers are standard, since every function into $\omega$ is constant on a large set by completeness. Finite tuple operations are genuine. The constant $\gamma$ collapses to an ordinal $\bar\gamma\ge\gamma$ by the constant terms below it. The term given by $b_i$ collapses to an ordinal $B\ge\beta$, since each $\alpha<\beta$ is below $b_i$ on a final segment. In these comparisons use zero as a default wherever a constant value is absent from the domain. KV3 gives the prescribed stream in $T$.

**The full rank.** The image of $W_i$ is exactly $M$. Indeed each function in $W$ with domain $\kappa$ has range of bounded rank in $W$, so its values belong to $W_i$ on a final segment. Where a value is outside $W_i$, replace it by the empty set. This representative belongs to $C$ and gives an element of the image. Conversely, for a representative with values in $W_i$ on a large set, apply the bound of KV2 to their ranks. On a large set the values are in one $V_a^C$ with $a<\lambda$. Modify elsewhere to the empty set. This function belongs to $W$ by the rank bound $\max(a,\kappa)+\omega<\lambda$, and both equality and membership are computed by the identical tests. Thus the image has precisely the ordinary ultrapower as its membership structure.

That ultrapower has height $\lambda$. Each term collapses in $W$ by restricting representatives to functions into a fixed transitive set in $W$ containing the range and a default. Their quotient is downward closed in the whole ultrapower by modification off large sets. It is computed identically in $W$, since all functions into the chosen set used in this calculation are taken in $W$. The quotient is well founded by the preceding product calculation, so its collapse is computed absolutely in $W$. This bounds the height by $\lambda$, and the constant ordinal terms give the opposite inequality.

Consequently the image of $\zeta_i$ is $\lambda$, since $\zeta_i$ is the ordinal height of $W_i$. The transferred rank graph shows

$$
                         T\cap V_\lambda^U=M.
$$

Indeed in each source the graph starts with the empty set, takes unions at limits and at successors includes exactly the subsets of the preceding level belonging to the domain. The last assertion holds because the domain is contained in $C$ and contains the full ranks through $\zeta_i$. These first-order clauses transfer. Induction using transitivity identifies each transferred level $\rho\le\lambda$ with $T\cap V_\rho^U$.

**The Chang levels.** For every $\rho<B+e$ the stream space at $\rho$ in the transferred graph is the actual one. For a stream into $\rho$ in $U$, take a representative $h$ of $\rho$ and one representative of each entry. Their countable list belongs to $C$. On a large set, $h(i)<b_i+e$ and every entry representative has value below $h(i)$, by countable completeness. There the list of coordinate values lies in $h(i)^\omega$ and hence in $A_i$. Use this list pointwise and a default elsewhere. Its term is exactly the proposed stream because evaluation at each natural number is correct. This gives a representative for each stream separately. Conversely every element of the transferred stream space is an actual stream by transitivity.

All satisfaction predicates for the levels are correct by induction on formulas. Their recursive clauses transfer, all formula numbers are standard and every finite tuple from a level is available. The Chang recursion therefore gives the genuine $C_\alpha$ through $B+e$. At a successor the hereditary stream base is computed by finite membership chains, and the definition clause provides precisely the subsets obtained from the satisfaction predicate with finite parameter tuples. Limits take the full union over the preceding ordinals.

The same argument gives both definability hierarchies through $\bar\gamma$ for **every** $\eta\le B+e$, starting at the actual transitive closures for the indicated bases. This is why all base indices were included in the sources. No particular $\eta$ has to be fixed by an ordinal embedding. Every desired level at step $\gamma$ and $\eta\le\beta+e$ thus belongs to $T$. Its elements of rank below $\lambda$ belong to $M$ by the full-rank calculation. Since $\gamma$ was arbitrary and the hierarchy using $M$ contains its elements from the start, both assertions of KV1 follow.

## KV6 · Excluding the measure

Suppose $\mu\in M$ were represented by $f\in W$. For any $X\subseteq\kappa$ in $W$, the function $i\mapsto X\cap i$ represents $X$ itself. Indeed each predecessor is represented on a large set by a regressive function, hence by a constant by normality. Constants below $\kappa$ collapse to themselves by completeness and induction, and precisely the constants in $X$ occur.

Now define $X$ in $W$ by recursion on $\kappa$ using

$$
                       i\in X\quad\Longleftrightarrow\quad
                                 X\cap i\notin f(i).
$$

The membership test in the ultrapower would give

$$
 X\in\mu\quad\Longleftrightarrow\quad
 \{i<\kappa:X\cap i\in f(i)\}\in\mu
 \quad\Longleftrightarrow\quad \kappa\setminus X\in\mu,
$$

which is impossible. Since $\mu$ has rank below $\lambda$, KV1 excludes it from every hierarchy specified there.

The conclusion permits an arbitrary individual stream, including one whose entries exceed the first failing alphabet. It bounds the hierarchy **base** and leaves the length of the definability construction unrestricted. Further Chang stages can add entire new stream spaces. The argument gives a necessary condition on a choice rank and leaves the unrestricted existence question open.
