# KC · Selection in the Chang model and the size of the first failing alphabet

Mathematical handoff for K:stages, K:hull, K:size, K:selection and K:guard. The arguments below are internal set-theoretic arguments. In particular the obstruction for an individual measure uses a least cardinal satisfying one fixed first-order property. It needs no theorem about arbitrary elementary self-embeddings.

## KC01 · Statements and conventions

Let $U\models\mathrm{ZFC}$. Write $C=L(\mathrm{Ord}^{\omega})^U$, with the stages of K:stages. A stream is an $\omega$-sequence of ordinals. For an uncountable cardinal $\kappa$ of $C$ and a normal nonprincipal $\kappa$-complete ultrafilter $\mu$ of $C$ on $\kappa$, write $P(\mu,\beta)$ in $C$ for the following statement. Every family $(R_u:u<\kappa)$ of nonempty subsets of $\beta^\omega$ admits a function $g$ with domain some $A\in\mu$ such that $g(u)\in R_u$ for $u\in A$. Quantifiers over all such families and selectors are internal. Completeness uses ordinal-indexed lists.

**Individual failure bound.** For every such $\mu$ there is an ordinal $\beta$ with

$$
             \beta<\Theta=\big((2^{|\kappa|})^+\big)^U
             \quad\text{and}\quad C\models\neg P(\mu,\beta).
$$

The bound uses the ambient power of the ambient cardinality of the ordinal $\kappa$.

**Choice-rank consequence.** Suppose $W=V_\lambda^C\models\mathrm{ZFC}$ and $\mu$ is a normal measure in $W$ on a measurable cardinal $\kappa$ there. It is a measure of the required kind in $C$. The least failing alphabet obeys

$$
      \lambda\le\beta<\Theta,\qquad
      C\models\text{$\beta$ is a singular cardinal and }
                        \operatorname{cf}(\beta)\in\{\omega,\kappa\}.
$$

In particular $|\lambda|^U\le (2^{|\kappa|})^U$. One measure suffices. This applies to every normal measure at every such $\kappa$, with no exception set and no ambient large-cardinal assumption. The size equality of K:size under its own hypotheses is a separate conclusion.

## KC02 · Bounded codes and countable closure

Take $C_0=\varnothing$, $C_{\eta+1}=\operatorname{Def}(C_\eta)\cup\operatorname{TC}(\{\eta^\omega\})$, and unions at nonzero limits. Definability here uses individual parameters in the set structure. The transitive base includes the whole stream space. Increasing transitive stages follow by induction, since any member of the previous stage is its own definable subset with itself as parameter. The finite-list reflection argument in K:stages supplies ZF for the union. It also computes its own stages, since it contains all ambient streams into each ordinal and set satisfaction is absolute.

For an object of $C_\gamma$, unravel the defining formula at the first successor stage when needed. The children have descriptions in earlier stages. The base cases are an entire ordinal stream space, an individual stream and the finite tuple or ordinal constituents of its graph. The first is specified by its ordinal, the second by its own entries, and hereditary constituents by finitely many labels. Induction gives a finite tree for each individual object. The tree can be coded as one stream, for example by coding the finite tree shape and syntax in natural numbers, then interleaving slots for the ordinal parameters and the graphs' numerical entries. The slots for individual ordinals can use constant streams. Padding to finitely many fields can be read from the initial syntax. All tests at named stages are set-structure recursions. One evaluation formula therefore recovers at most one object from each code.

The alphabet $\gamma+\omega$ suffices for all these codes, including the small stages. It covers the ordinal labels below $\gamma$ and all natural numbers. A nonempty $Z\in C_\gamma$ consequently admits a surjection from a bounded stream space by decoding into $Z$ with one member as default. This requires no assignment of codes to members of $Z$. For an external countable list of elements of $C$ we can use Collection and Choice in $U$ to pick the codes, then pair their indices with natural numbers and decode in $C$. This proves countable closure. If $W=V_\lambda^C\models\mathrm{ZFC}$, a list from any fixed set in $W$ has rank bounded below $\lambda$ since $\zeta+\omega<\lambda$ for each $\zeta<\lambda$. This is the bounded closure used to identify $C_\eta^W=C_\eta^U$ for $\eta<\lambda$.

## KC03 · A hereditary-size cut

Use more generally any infinite cardinal $t$ in $U$ such that

$$
                 |\kappa|^U\le t,\qquad t^{|\kappa|}=t .
$$

The cardinality bound gives $\kappa<t^+$ as an ordinal. The specific choice $t=(2^{|\kappa|})^U$ works since $|\kappa|$ is infinite and $|\kappa|\cdot|\kappa|=|\kappa|$ in $U$. Put $\Theta=(t^+)^U$. In this paragraph all sizes are computed in $U$. The ordinal $\Theta$ is regular, and $t^\omega=t$.

We have

$$
              B=C_\Theta^U=C\cap H_\Theta^U,
$$

where $H_\Theta^U$ means the sets of hereditary size strictly below $\Theta$ in $U$. Indeed the recursion gives $|C_\eta|\le t$ for all $\eta<\Theta$. There are at most $t$ formulas with individual parameters at each successor, at most $t$ streams and their constituents in the added base, and at most $t$ preceding levels at a limit. Transitivity gives the hereditary bound for members. For the reverse inclusion use the appearance bound of K:hull. In detail, take a high set rank containing a construction of $x$, the stage sequence and the satisfaction tables. In $U$ choose an elementary substructure of size $t$ containing these data and including $\operatorname{TC}(\{x\})$ pointwise. Alternate elementary closure and closure under all countable lists for $\omega_1$ steps. Here $t^\omega=t$ gives the size bound, and every countable list is bounded in the chain. Its collapse fixes $x$ and has every actual stream into any of its ordinals, by lifting lists to the original substructure. The collapsed recursion is therefore genuine by induction on stages. Its height has cardinality at most $t$, so $x$ occurs before $\Theta$.

In particular $B$ is a set in $C$, even if the external cardinal defining the cut has no preferred definition there. It contains each ordinal below $\Theta$ and none at least $\Theta$. It is closed under countable lists of its elements in $U$, by countable closure of $C$ and the hereditary size bound. It has the elementary transitive-set operations, Separation, and Collection. For Separation form the subset in $C$ using satisfaction over $B$. For Collection on $a\in B$, take the least appearance stage of an available witness at each argument, interpreting the formula in $B$. The stages are bounded below $\Theta$ by regularity since $|a|^U\le t$. A whole later stage still below $\Theta$ belongs to $B$ and serves as a witness pool. Replacement follows. The elementary operations used here, including transitive closures and finite tuples, preserve the hereditary bound. We use ZF without Power Set with Collection. No unrestricted power set at this cut is needed.

Three further families of sets are available.

1. Every ordinal $\beta<\Theta$ has its whole stream space in $B$. All its ambient streams are in $C$, and the space has hereditary size at most $t$. Every Chang stage sequence through $\beta$ and the corresponding satisfaction relations are in $B$ by the same estimate on stages, formulas and finite assignments. In particular the first-order assertion that these recursions exist for each ordinal holds in $B$.
2. For $X\in B$ and $\xi\le\kappa$, the full set $({}^\xi X)^C$ belongs to $B$. Each function has hereditary size at most $t$, and there are at most $t^{|\kappa|}=t$ of them. Thus this is exactly the function set in $B$. All $C$-subsets of $\xi$ together form a set in $B$ by this calculation. The measure $\mu$ is in $B$, and all tests of its normality and completeness in $C$ are in $B$.
3. For each $\xi\le\kappa$ and $\beta<\Theta$, any individual $C$-family of $\xi$ subsets of $\beta^\omega$ and any selector for such a family in $C$ have hereditary size at most $t$. For the family this follows by taking a union of at most $t$ sets of size at most $t$, including the streams and all their constituents. Consequently a statement $P(\nu,\beta)$ for a measure on $\xi$ agrees between $B$ and $C$. We do not need an element of $B$ listing all the families.

For a nonempty $Z\in B$, KC02 uses some stage strictly below $\Theta$ and a single alphabet still below $\Theta$. The graph of the resulting surjection in $C$ has hereditary size at most $t$, hence belongs to $B$. This is the bounded stream presentation used in the existential step.

## KC04 · A least cardinal test inside the cut

In the language of set theory let $\Phi(\xi)$ say that $\xi$ is an uncountable cardinal and there exists a normal nonprincipal $\xi$-complete ultrafilter $\nu$ on $\xi$ for which $P(\nu,\beta)$ holds for every ordinal $\beta$. This is one parameter-free first-order formula. For example, in a language without function-space symbols use the assertion that each member of each fiber is a function from $\omega$ into $\beta$. The universal family test quantifies over individual families. The assertion does not name the cut height, a ground, the construction of the model or any selected list of measures.

Suppose $P(\mu,\beta)$ holds in $C$ for all $\beta<\Theta$. KC03 gives $B\models\Phi(\kappa)$. In particular any cardinality or normality tests in the smaller model are genuine, since they concern ordinals at most $\kappa$, their subsets and bounded graphs. In $B$ let $\xi$ be least with $\Phi(\xi)$ and take a witnessing $\nu$. The minimum is at most $\kappa$, so all the bounds of KC03 apply to it. The parameter $\kappa$ was used only to guarantee this numerical bound. The characterization of the minimum is absolute to the formulation inside $B$ with no parameters.

The list closure in KC03 guarantees external countable completeness for this particular $\nu$. A countable list of its large sets taken in $U$ is in $B$ and has nonempty intersection there. This uses that $B$ regards $\xi$ as uncountable. It does not presuppose that $\nu$ was the original measure $\mu$ or that a choice rank was supplied.

## KC05 · The ultrapower, with all witness sets accounted for

In $U$ take the ultrapower of $B$ by $\nu$ using functions in $B$. This is a set construction. Equality and membership are given by the pointwise tests modulo $\nu$. The ultrafilter laws handle the Boolean steps of Łoś. For an existential with a fixed finite tuple of representing functions, the successful set $D\subseteq\xi$ belongs to $B$ by Separation for that formula. If $D\in\nu$, Collection in $B$ provides a nonempty set $Z$ containing a witness for each $u\in D$. By KC03 fix one surjection $e:\beta^\omega\to Z$ in $B$. For $u\in D$ take all streams $s$ for which $e(s)$ witnesses the matrix at $u$. For $u\notin D$ take $\beta^\omega$. These nonempty fibers form a family in $B$ by Separation and Replacement. Apply the selector property there, compose its output with $e$, and extend by one fixed member of $Z$ outside its domain. The representing function so obtained works on the intersection of $D$ and a member of $\nu$. The reverse implication follows from a witnessing term. This proves Łoś and elementarity of the constant map.

The quotient is well founded externally. Otherwise Choice in $U$ produces a descending sequence and representatives. Their successive membership tests give a countable list of members of $\nu$ with nonempty intersection by KC04, contradicting Foundation at one common argument. Extensionality follows from Łoś.

Let $j:B\to M$ be the constant embedding followed by the transitive collapse. To see $M\subseteq B$, fix a representative $f$ and take a transitive set $X\in B$ containing its range and a default element. The function set $({}^\xi X)^B$ belongs to $B$ by KC03. Its quotient is formed by Separation and Replacement, forming the equivalence class of each function separately. The natural embedding of this quotient into the full quotient has downward closed image for membership. Indeed any predecessor of a represented term is represented on a large set by values in $X$, by transitivity, and can be modified to the default elsewhere. The restricted quotient is therefore extensional and well founded also internally. For detail on the collapse without Power Set, one can collapse the restricted quotient in $C$. The relation is externally well founded, and the quotient and its graph have hereditary size at most $t$. Its transitive collapse and the collapse map have hereditary size at most $t$ as well, since the collapsed set is transitive and is the image of the quotient. They consequently belong to $B$. Uniqueness gives the same value for the term of $f$ as the full collapse. This verifies the inclusion for every term.

For each $\alpha<\xi$, a function into $\alpha$ is constant on a set in $\nu$ by completeness, taking complements of its fibers if needed. The case $\alpha=0$ uses the empty predecessor set. Hence all ordinals below $\xi$ are fixed by induction. The identity function on $\xi$ dominates all the smaller constant terms and its term belongs to $j(\xi)$, by nonprincipality and completeness. Therefore $j(\xi)>\xi$ and the critical point is $\xi$. In particular $j$ fixes $\omega$ and each natural number.

## KC06 · The target and the contradiction

The ordinal height of $M$ is exactly $\Theta$. It is at most $\Theta$ by the inclusion just proved, and at least $\Theta$ because $j$ is increasing on ordinals and $j(\alpha)\ge\alpha$ for every $\alpha<\Theta$. For any stream $s$ of ordinals below $\Theta$ in $U$, take in $U$ a representative $f_n$ of $s(n)$ in the collapsed quotient for each $n$. The sequence $(f_n:n<\omega)$ is in $B$ by KC03. The function in $B$ given by

$$
                     u\longmapsto (f_n(u):n<\omega)
$$

then has term $s$ by Łoś and fixation of the natural numbers. This is a simultaneous representation of the one given stream, using no selector from a family indexed by $\xi$.

By elementarity $M$ has all the stream spaces and the constructions through every one of its ordinals described in KC03(1). Each stream space in $M$ is the actual one by the preceding paragraph and transitivity. Inductively the stage sequences are genuine. At each successor the satisfaction tests in a set with all its finite assignments are absolute, and at each limit the index set consists of all the actual smaller ordinals. Therefore $C_\alpha^U\in M$ for every $\alpha<\Theta$, and transitivity gives $B=C_\Theta^U\subseteq M$. This proves $M=B$.

By elementarity $\xi$ must be fixed, since it is the least ordinal satisfying the same parameter-free formula $\Phi$ in the source and the target. This contradicts $j(\xi)>\xi$. KC01's individual failure bound follows. The argument concerns exactly the elementary map just constructed, and requires no uniform truth predicate for class structures.

The same least-cardinal test works in an inaccessible-height full rank $B=V_\Theta^C=C_\Theta^U$ as soon as it contains the measure and its tests. In that case full ZF of the cut supplies the predecessor function sets automatically. Indeed the hull calculation of K:hull covers the hereditary size of each element by some $t<\Theta$ closed under countable powers. A regular $\Theta$ bounds images of domains of size below $\Theta$ and each internal power set of a member of $V_\Theta^C$ has rank below $\Theta$. This also verifies the full-rank version of the model calculation.

## KC07 · Where the first failure can occur

Let $W$ and $\mu$ be as in the choice-rank consequence. For any fixed $\kappa<\lambda$, every subset of $\kappa$ in $C$ and every list of such subsets in $C$ of length at most $\kappa$ has rank below $\lambda$. The same is true of regressive tests, and of functions between smaller ordinals. Thus $\mu$ is a genuine normal measure in $C$. Similarly at every $\beta<\lambda$, the streams, fibers, and the entire family relevant to $P(\mu,\beta)$ in $C$ have rank below $\lambda$. The whole domain and family are available in $W$, whose Choice supplies a selector there. This includes the vacuous case of alphabet zero.

Now take the least failing $\beta$, using KC06. It is at least $\lambda$. Any bijection in $C$ with a smaller ordinal acts on stream entries, so it would carry the failure to a smaller alphabet, contrary to minimality. Thus $\beta$ is a cardinal of $C$. The fact that the external bound used in KC03 concerns hereditary size does not identify the cardinals of $C$ with those of $U$.

In $C$, suppose $\chi=\operatorname{cf}(\beta)>\omega$ and $\chi\ne\kappa$. Choose a strictly increasing cofinal sequence $(b_i:i<\chi)$ of positive ordinals below $\beta$. Every stream into $\beta$ is bounded there. For a witnessing family $(R_u:u<\kappa)$ define

$$
               i(u)=\min\{i<\chi:R_u\cap b_i^\omega\ne\varnothing\}.
$$

This uses an ordinal minimum and gives a single function. If $\chi>\kappa$, regularity of $\chi$ bounds all the indices. If $\chi<\kappa$, completeness makes the function constant on a member of $\mu$, since otherwise the intersection of the complements of its fibers would be large. In either case there are $i<\chi$ and $D\in\mu$ such that $R_u\cap b_i^\omega$ is nonempty for $u\in D$. For other indices use the whole nonempty space $b_i^\omega$. Apply the smaller-alphabet selector and restrict its domain to the intersection with $D$. This contradicts the failure. Consequently the only possible cofinalities in $C$ are $\omega$ and $\kappa$, strictly below $\beta$ since $\kappa<\lambda$. The argument does not claim that both cases occur.

## KC08 · The size comparison and its scalar parameter

For K:size suppose $\tau$ is a cardinal in $W$ above uncountably many of its measurables with $|\tau^\omega|^W=\tau$. A wellorder $r$ in $W$ of this space of type $\tau$ has the genuine ambient streams as domain by bounded closure. Thus $t_0=|\tau|^U$ satisfies $t_0^\omega=t_0$. In $U$ the transitive closure of $\{r\}$ has size at most $t_0$, since its pairs, streams, their graphs and the ordinals involved are all covered by $t_0$ entries. The appearance bound gives $r\in C_{(t_0^+)^U}^U$. If $t_0<|\lambda|^U$ then $(t_0^+)^U\le\lambda$. An infinite successor cardinal is a limit ordinal, so the appearance stage of this particular $r$ is strictly below $\lambda$ even in the equality case at the upper endpoint. Consequently $r\in C^W$ by KC02.

Inside $W$ take a normal measure at each of an uncountable set of distinct such critical points. For each map $j_i$ the target has all streams in $W$ by the normal ultrapower closure calculation, hence the same internal Chang model. For $\kappa_i<\kappa_m$ the larger map fixes the smaller measure and its target contains all lists of the earlier length. Computing the ordinal quotient there gives
$j_m j_i(\alpha)=j_i j_m(\alpha)$. If an ordinal were moved infinitely often, choose the least such $\alpha$ and keep infinitely many increasing critical points of movers excluding the one possible cofinality of $\alpha$. At successors use the predecessor. At a limit below the critical cofinality threshold use a short cofinal sequence, and above it use boundedness of representing functions into $\alpha$. Thus for each of these $i$ there is some $\zeta<\alpha$ with $j_i(\zeta)\ge\alpha$. Every sufficiently late $m$ fixes $\zeta$. Then

$$
          j_m(\alpha)\le j_m j_i(\zeta)
                 =j_i j_m(\zeta)=j_i(\zeta)<j_i(\alpha).
$$

Choosing a sufficiently late next index repeatedly gives an impossible infinite descent. This proves finite movement.

A single stream gives a unique definition of $r$ over $C^W$ by the finite tree coding. Discard the at most countably many maps moving any ordinal coordinate of that stream. Each remaining map fixes the stream and hence the relation $r$ by elementarity on the common Chang model. Choose a stream $z$ of countably many distinct remaining critical points in $W$. Its position in $r$ is one ordinal, namely the order type of its strict predecessors. The unique order isomorphism determines this ordinal and is absolute. By finite movement a map at one of those critical points fixes the position, hence fixes $z$ by uniqueness, while moving the corresponding entry. This contradiction verifies the strict inequality exclusion. It concerns a single position in one wellorder. It does not require a choice of position fixed by all maps.

## KC09 · The guarded instance

When a rank $V_\rho^C$ satisfies the sentence of K:guard, the witnessing ordinals have $\lambda+\omega\le\nu<\rho$. The guarded hierarchy through $\lambda$ agrees with the full one by induction. At each successor all subsets of the preceding rank in $C$ lie in the outer rank. Finite assignments to the set structure and the syntax for the recursive axioms are covered by the guard. The satisfaction assertion is therefore the actual one for $W=V_\lambda^C$. In this $W$ one can take arbitrarily high inaccessible $\tau$ above a chosen list of $\omega_1^W$ distinct measurables. Bounded ranges of streams and the strong limit property give $|\tau^\omega|^W=\tau$. Hence KC08 gives the external size equality, and KC01–KC07 apply separately to every normal measure in $W$.

The individual selector bound is unconditional on an external comparison of $|\lambda|$ and $|\tau|$. The global exclusion of every such choice rank does not follow from these calculations alone. In particular a failure of selection at a singular alphabet at least $\lambda$ is compatible with the scope of Choice in the given rank.

## KC10 · Using the same bound inside the choice rank

There is a useful second application of KC03 and KC06, in which the choice universe itself is $W$. If $\eta$ is an infinite cardinal of $W$ with $W\models |\eta^\omega|=\eta$ and $|\eta|^U<|\lambda|^U$, let $s=|\eta|^U$. Then $s^\omega=s$ by KC02. Every $x\in H_{\eta^+}^W$ belongs to $C^U$ and has ambient hereditary size at most $s$, using a witnessing bound in $W$. Its appearance in $C^U$ is strictly before $\lambda$ by KC03's hull calculation with $s$ and the successor endpoint as in KC08. Hence $x\in C^W$. The appearance bound inside $W$ now gives

$$
                         H_{\eta^+}^W=C_{\eta^+}^W .
$$

Both occurrences of $\eta^+$ in this formula are computed in $W$. Here only closure under countable powers is needed for the hull calculation.

First take $\eta=(2^\kappa)^W$ at a measurable $\kappa$ of $W$. This $\eta$ has the required stream count in $W$. If $|\eta|^U<|\lambda|^U$, the equality puts a normal measure of $W$ on $\kappa$ in $C^W$, since its hereditary size in $W$ is at most $\eta$. It is normal also in the inner model. All subsets of $\kappa$ and their lists of length at most $\kappa$ from $W$ lie in the displayed hereditary-size set. KC06 inside $W$ gives a failure in $C^W$ at some alphabet below $(\eta^+)^W$. The family witnessing it is a family of nonempty sets in $W$. A full selector in $W$ has hereditary size at most $\eta$ there. Indeed its $\kappa$ entries are streams into an ordinal of $W$-cardinality at most $\eta$, and including their transitive closures preserves the same bound. So this selector is in $C^W$ by the equality, impossible. Consequently

$$
                         |\lambda|^U=|(2^\kappa)^W|^U.
$$

If $|\kappa|^U=|\lambda|^U$, the ordinal $(\kappa^+)^W$ is already between them in the relevant comparison. Otherwise apply the displayed hereditary-size equality to $\eta=\kappa$, using inaccessibility in $W$. In $W$, all its subsets of $\kappa$ then belong to the level $C_{\kappa^+}^W$. The level has $W$-size at most $\kappa^+$ as a union of that many levels of size at most $\kappa$. It follows that $2^\kappa=\kappa^+$ there. The ambient successor of $|\kappa|^U$ is at most $(\kappa^+)^W$ by the strict gap and the previous equality at $(2^\kappa)^W$. It is an ordinal above $\kappa$ below $\lambda$ and a cardinal in $W$, giving the reverse inequality by the definition of the successor there. This proves K:successor, including its strict-gap clause.

In particular, whenever $\rho<\lambda$ is strictly above a measurable cardinal $\kappa$ and is itself a cardinal in $W$, we have $(\kappa^+)^W\le\rho<\lambda$ and hence $|\rho|^U=|\lambda|^U$. This applies to every strong cardinal of the choice rank that is above one of the earlier measurables. The argument makes no assumption about a simultaneous external enumeration of all these ordinals.

In particular the possible strict inequality $|\kappa|^U<|\lambda|^U$ for a measurable of $W$ is confined to its least measurable. If $\kappa$ is any higher measurable, apply the preceding paragraph at a smaller one. This uses neither an external ordering of all the normal measures nor a choice class in $C$.

## KC11 · Checks of adjacent implications and text binding

For K:global, an SVC witness $S$ has set rank in $U$. Choose an uncountable set of ambient measurable cardinals above this rank and an ordinal $\tau$ above their supremum. The normalization in A:small uses Choice in the ambient model and applies to each of these cardinals. Fix a single surjection $f:\eta\times S\to\tau^\omega$ in $C$ given by SVC. The finite-movement calculation of KC08 fixes a defining stream of $f$ for all but countably many of the maps. Their targets have all streams, hence the same Chang stages. A stream $z$ of distinct remaining critical points has a single preimage $(\alpha,s)$. At one listed critical point the map fixes $\alpha$ by finite movement and fixes $s$ by rank, contradicting movement of that coordinate of $z$. This applies to the whole Chang model in a choice universe with unbounded measurables.

For K:positive, take the indicated inaccessible limit $\delta$ of strong cardinals and a strong $c<\delta$. The first inaccessible $\tau$ strictly above $\max(c,\gamma)$ for a given $\gamma<\delta$ exists below $\delta$ and is isolated, since all smaller inaccessibles are bounded by this maximum. Strength gives the hypotheses of Hshort through $V_\tau$, including strict critical image. Hshort for the derived short system uses isolation to retain strictness. Hbounded transfers the witness and its tests to $V_\delta$ since $\delta$ is inaccessible above $\tau$. Thus each required target below $\delta$ is covered in $V_\delta$. This gives unbounded strongs there. The hierarchy and satisfaction witnesses for this rank fit inside $V_{\delta+\omega\cdot 2}$, so the ordinal $\delta+\omega$ supplies the needed guard. The ambient universe satisfies the remaining axioms of the measurable starting theory.

The chapter checked here has SHA-256 92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9. The relevant local labels are K:stages and K:hull, lines 27–173, K:finite through K:size, lines 177–322, K:noselect through K:successor, lines 323–513, and K:guard and K:positive, lines 514–592. The companion inputs are A:small, component A SHA-256 6ee2ca5fc625f4b027095627dc7b3b89eb8aa6f426274593a39bb27d727e2a49, and Hshort and Hbounded, component H SHA-256 9cdb64bc78386942cb57a2ceb5167fbd24a8084da34ec7134cc4aebe4b0a0194. This is a contributing check of the selector argument and its applications. No unresolved premise was found for the claims at these locations. The arguments do not purport to prove the unrestricted impossibility of a choice rank with unbounded strongs.

Review and derivation interval, 2026-12-24 03:59:26 UTC through 2026-12-24 04:14:47 UTC.
