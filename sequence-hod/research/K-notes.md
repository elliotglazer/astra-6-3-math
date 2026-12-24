# The Chang model · Working derivations

The [manuscript](../manuscript/sequence-hod.pdf) gives the proofs under the section heading **The Chang model**. The [claim ledger](K-ledger.md) lists the hypotheses for each step. Throughout, $U$ is a universe of ZFC and $C=C^U$ is its least transitive inner model of ZF containing all countable sequences of ordinals. A sequence here has domain $\omega$. Write $C_\gamma^U$ for a construction stage and $V_\lambda^C$ for a rank of the whole model.

## K01–K02. Construction codes and countable closure

At the successor indexed by $\xi$, form the union of the definable subsets of $C_\xi$ with the transitive closure of $\{\xi^\omega\}$. Start with the empty set, whose only subset is definable. Use unions at nonzero limits. Transitivity implies each old member is a subset of the old stage definable with that member as parameter. The whole stage is a definable subset as well. Thus any fixed set of stage bounds can be replaced by one common larger bound.

For reflection to a stage, fix a finite list of formulas closed under subformulas. At a given stage $C_\alpha$, for each existential formula and each tuple from this stage, ask for the least stage meeting the witness class if it is nonempty. This uses the formula with quantifiers restricted to the definable union. Bound these indices and increase strictly. At the limit of $\omega$ iterations every finite tuple was present by some earlier step. The witness criterion proves the reflection needed to define the Separation subset and the range for Replacement. For Power Set the family of candidates is already a set in $U$. Bound appearance for its members in the union and define the family of all subsets over a stage beyond that bound. The stream spaces and all satisfaction calculations for set structures are the same in every transitive ZF inner model containing the streams, proving minimality.

For a concrete description of an element in $C_\gamma$, assign a finite ordered tree to it by induction on its appearance. A definition node records the stage, a formula number and its ordered children for the parameter tuple. A leaf for the entire stream space records its alphabet. A leaf for one stream records its entries. Below a stream graph, pairs, singletons and their hereditary members reduce to ordinals and finite set operations. For a limit take an earlier appearance. All ordinal labels and all individual stream entries use the alphabet $\gamma+\omega$. Code a finite list of node types, child indices, syntax numbers and ordinal labels by a finite initial segment with its length first. Interleave the streams at the finitely many stream leaves in the infinite remainder. If no such leaf occurs, fill the remainder with zeros. Decoding checks the finite syntax and evaluates definitions by satisfaction at the indicated stages.

An ambient list of elements of $C$ can be coded using a countable list of such descriptions. Collection followed by Choice in $U$ supplies the descriptions, which pack into one stream by a fixed pairing on $\omega$. Replacement in $C$ decodes the list. For a nonempty $Z\in C_\gamma$ all elements of $Z$ have descriptions over the same alphabet $\gamma+\omega$. Fix one element of $Z$ as default whenever the code does not return a member of $Z$. The decoding map in $C$ is onto. It uses no choice of codes indexed by $Z$.

If $W=V_\lambda^C\models\mathsf{ZFC}$, then $\xi+\omega<\lambda$ for every $\xi<\lambda$. All ambient lists from each fixed $a\in W$ therefore belong to $W$, by closure of $C$ and the bound on the rank of their graphs. Apply this with $a=\xi$ for each $\xi<\lambda$, then use induction on the common stream inputs to obtain $C_\alpha^W=C_\alpha^U$ for $\alpha<\lambda$.

## K03–K04. Collapsing the appearance stage

Let $t$ be infinite with $t^\omega=t$ in $U$. For an $x\in C$ of hereditary size at most $t$ choose an appearance $x\in C_\gamma^U$. Include the pointed transitive closure of $x$ pointwise in a hull, and include $\gamma$, its stage history and the associated satisfaction calculations as individual objects. Use an ambient rank with uncountable cofinality large enough to contain all those objects and to verify the recursion. Countable sequences of elements of this rank still belong to the rank. Fix a wellorder for elementary closure in $U$.

Starting with at most $t$ points, take elementary closure, add the countable lists from the current set and continue through $\omega_1$ stages. Both operations preserve the bound $t$, as does the union since $t\ge 2^{\aleph_0}$. Every countable list from the union is bounded in the construction. The transitive collapse is countably closed by lifting lists along the inverse collapse. It fixes $x$ by induction on its pointed transitive closure. The collapsed ordinal $\bar\gamma$ has size at most $t$. All streams into any ordinal of the collapse are present. Thus the image history is the true recursion through $\bar\gamma$, putting $x$ strictly below the stage bound $\Theta=(t^+)^U$.

For the reverse inclusion each $C_\alpha^U$ for $\alpha<\Theta$ has ambient size at most $t$. One counts finite parameter tuples, the extra stream spaces with their hereditary elements, and unions of at most $t$ stages. Consequently
$$
 B=C_\Theta^U=H_\Theta^U\cap C.
$$
Here $H_\Theta^U$ denotes hereditary size below $\Theta$ in $U$. A countable list from $B$ belongs to $C$ and still has hereditary size at most $t$. The set $B$ is itself in $C$, so satisfaction over $B$ can be used for Separation in $C$. Any resulting subset of an element of $B$ returns to $B$ by size. For Collection bound the first witness stages on a given domain of size at most $t$ using regularity of $\Theta$ in $U$. An entire stage is a pool for the witnesses.

Each individual stage history through $\alpha<\Theta$, including satisfaction relations on all finite assignments, belongs to $B$ by the same size estimate. This gives one first-order assertion in $B$ with a universal quantifier over its ordinals. Each nonempty $Z\in B$ occurs in a stage $C_\gamma$ for $\gamma<\Theta$, so the surjection onto $Z$ described above has hereditary size at most $t$ and is in $B$. These two consequences are used separately in the ultrapower argument.

## K05–K07. Commuting ordinal maps

In a choice universe take a set of distinct measurable cardinals with one normal measure at each. At $\kappa$ the identity term in the ultrapower represents $\kappa$ by normality. To see closure under $\kappa$-lists, take representatives $f_i$ of the desired entries and use the function sending $u$ to the list of their values at $u$ for $i<u$. Its term has length $\kappa$, and its $i$-th entry agrees with the prescribed term since $u>i$ on a large set. For $\kappa<\zeta$ the higher map fixes the lower measure by rank. Its target computes the lower ordinal image of each $\alpha$ as the order type of exactly the same quotient of functions $\kappa\to\alpha$. This gives commutation on ordinals.

An ordinal map at $\kappa$ is continuous at nonzero limits of cofinality different from $\kappa$. Use the image of a shorter cofinal sequence at smaller cofinality and bounded ranges of representatives at larger cofinality. If $\alpha$ is the first ordinal moved infinitely often, omit the possible point of discontinuity and list infinitely many remaining movers. For each $i$ choose $\xi<\alpha$ with $j_i(\xi)\ge\alpha$. This also works at successors. All sufficiently late $j_m$ fix $\xi$, giving
$$
 j_m(\alpha)\le j_mj_i(\xi)=j_i(\xi)<j_i(\alpha).
$$
Repeatedly moving to a sufficiently late index gives an impossible descent.

Each target computes the same Chang model by closure under streams. A fixed stream code for a wellorder of $\tau^\omega$ is fixed by all but countably many maps. If uncountably many critical points are below $\tau$, list countably many remaining ones as a stream. Its order position is fixed by one on the list by finite movement. This forces that map to fix the stream, contradicting its action on its own critical point. For a proposed small violation of choice witness $S$, take critical points above its rank and apply the argument to a surjection onto $\tau^\omega$ from $\eta\times S$. One preimage suffices. Its second entry is fixed by rank and its first by one of the listed maps.

For a full choice rank $W$, an enumeration in $W$ of $\tau^\omega$ by $\tau$ gives the same count in $U$ at $t=|\tau|^U$. The corresponding wellorder has hereditary size at most $t$. A strict gap $t<|\lambda|^U$ puts it in $C^W$ by the appearance calculation. Apply the wellorder argument inside $W$, using its own measurable cardinals.

## K08–K10. The first failure of selection

For a normal measure $\mu$ on $\kappa$ in $C$, $P(\mu,\beta)$ requires a selector on a member of $\mu$ for every $\kappa$-indexed family of nonempty sets of streams into $\beta$. Put $m=|\kappa|^U$, $t=2^m$ and $\Theta=t^+$ in $U$. In $B=C_\Theta^U$ the measure and all of its tests are present. For $\beta<\Theta$, each individual family and each selector in $C$ has hereditary size at most $t$. Thus $B$ and $C$ agree on $P(\mu,\beta)$. Only individual families are needed. There is one further closure calculation. For $X\in B$ and $\zeta\le\kappa$ the entire set of functions in $C$ from $\zeta$ to $X$ is in $B$, since $t^m=t$.

If $\mu$ succeeds at every alphabet below $\Theta$, let $\zeta$ be the least cardinal in $B$ carrying a normal measure $D$ that succeeds at every ordinal there. This parameter-free definition gives $\zeta\le\kappa$. Any such $D$ works. Its countable completeness applies externally to lists of its members by countable closure of $B$.

In the ultrapower of $B$ by $D$, for an existential formula the pool of possible witnesses can be chosen as a single nonempty set by Collection in $B$ whenever the successful indices are large. Pull the successful fibers back under a stream surjection onto that pool. Use the entire stream space off the successful indices. The selection assertion in $B$ gives a representing function on a large set. Extend by a default, intersect with the original large set, and apply the inductive hypothesis. This proves the existential step of Łoś. External countable completeness gives a well-founded target $M$.

Two inclusions identify the collapse.

1. For a representative $f$ take a transitive $X\in B$ containing its values and a default. The full set of functions into $X$ just bounded has a quotient with transitive image in the full ultrapower, by modifying predecessors off a large set. Compute the small quotient and its collapse in $C$. The collapse is transitive and has ambient size at most $t$. Thus it belongs to $B$ and contains the collapsed term for $f$. This proves $M\subseteq B$.
2. Ordinal images dominate their arguments, so $M$ has height $\Theta$. A countable list of chosen representatives for a stream of ordinals below $\Theta$ belongs to $B$. The function taking their pointwise lists represents the stream in $M$. Elementarity now gives histories of all Chang stages below $\Theta$ in $M$. These are genuine by the stream calculation and set satisfaction. This proves $B\subseteq M$.

The resulting map from $B$ to itself fixes $\zeta$ by its definition. The identity term is above every $j(\alpha)$ for $\alpha<\zeta$ since $D$ contains the final segments. Thus $j(\zeta)>\zeta$, a contradiction.

For a normal measure in $W$ all the normality tests of $C$ are already in $W$. Choice in $W$ supplies selectors at every alphabet below $\lambda$. Thus the least failure $\beta$ in $C$ lies in $[\lambda,\Theta)$. A smaller equipotent ordinal would carry the same failure. For uncountable cofinality $\chi$ of $\beta$, record for each fiber the least index of a cofinal sequence that bounds some stream in that fiber. This definable list of indices uses no selection of streams. If $\chi>\kappa$ the indices are bounded, and if $\chi<\kappa$ they are constant on a large set. Either conclusion would reduce the failure to a smaller alphabet. Hence $\operatorname{cf}^C(\beta)$ is $\omega$ or $\kappa$, strictly below $\beta$.

## K11. Changing the universe for the size comparison

Take $\eta$ with $\eta^\omega=\eta$ in $W$ and $|\eta|^U<|\lambda|^U$. Every member of $H_{\eta^+}^W$ belongs to $C^U$ and has hereditary size at most $|\eta|^U$ there. The appearance bound in $U$ puts it at a stage strictly below $\lambda$. Stage agreement and the appearance bound inside $W$ then give $H_{\eta^+}^W=C_{\eta^+}^W$. Both indices in this equality are computed in $W$.

At $\eta=(2^\kappa)^W$, a normal measure in $W$ on $\kappa$ would therefore belong to $C^W$. Apply the preceding failure lemma in $W$. At an alphabet below $(\eta^+)^W$, a full selector in $W$ has hereditary size at most $\eta$ there and would belong to $C^W$, contradicting failure. Thus $|\lambda|^U=|\eta|^U$. If $|\kappa|^U<|\lambda|^U$, repeat the appearance comparison with $\eta=\kappa$. Every subset of $\kappa$ in $W$ lies in $C_{\kappa^+}^W$, of size at most $\kappa^+$ in $W$ by the stage count. Cantor's theorem gives $2^\kappa=\kappa^+$ there. This proves the successor equality. In the equal-size case the intermediate ordinal $(\kappa^+)^W$ already has the required size.

## K12. The guarded sentence

The limit ordinal $\nu$ above the proposed inner height $\lambda$ ensures at least $\lambda+\omega$ in the outer rank. All hierarchy steps and the finite assignments for the satisfaction recursion therefore test the actual inner rank. In a choice rank satisfying unbounded strength, inaccessibles above a list of $\omega_1$ measurables give the stream-count hypotheses for the external size test. The selection and successor tests each need only one measurable.

For the positive consistency implication, an inaccessible limit $\delta$ of strong cardinals supplies the inner rank. At $c<\delta$ strong and $\gamma<\delta$, take the first inaccessible above both. It is isolated and below $\delta$. The short witness and bounded absoluteness lemmas Hshort and Hbounded put the strength witness at this support in $V_\delta$ with its exact tests. Hence $V_\delta$ has unbounded strength. The outer rank at $\delta+\omega\cdot 2$ has room for the hierarchy, satisfaction and $\nu=\delta+\omega$. The ambient hypothesis of unbounded strength gives the unbounded measurables needed for $E_3$.
