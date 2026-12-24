# KB. A selector obstruction at the appearance of one measure

Let $U\models\mathrm{ZFC}$, $C=L(\mathrm{Ord}^\omega)^U$, with the stages of K:stages. Throughout, $\mu$ is a normal measure on $\kappa$ in $C$. Families and selectors in $P(\mu,\alpha)$ are in $C$. For an ordinal $\alpha$ write
$$
 J_\mu(\alpha)=\operatorname{ot}\bigl(({}^\kappa\alpha)^C/{=}_\mu,{<}_\mu\bigr).
$$
This uses only ordinal comparisons. Countable completeness for external lists of members of $\mu$ follows from K:stages. Hence the quotient is well-founded and $J_\mu(\alpha)\ge\alpha$ by the constant functions.

## KB01. Direct diagonal

Suppose a transitive set $A$ in $C$ contains every $C$-subset of $\kappa$ and contains $\kappa$. Form the ultrapower using all functions from $\kappa$ to $A$ in $C$. Suppose it satisfies Łoś and has transitive collapse $M$ in $U$. Then $\mu\notin M$.

Indeed suppose $\mu=[f]$. In $C$ form by ordinal recursion
$$
                 i\in X\quad\Longleftrightarrow\quad
                 X\cap i\notin f(i)\qquad(i<\kappa).
$$
For any $C$-subset $X$ of $\kappa$, the function $i\mapsto X\cap i$ is admitted and its class collapses to the actual $X$. Each of its predecessors is represented almost everywhere by a regressive function, hence is constant modulo $\mu$. The constant ordinals below $\kappa$ collapse to themselves by completeness, and a constant $\zeta<\kappa$ belongs precisely when $\zeta\in X$. Consequently
$$
     X\in\mu\quad\Longleftrightarrow\quad
     \{i:X\cap i\in f(i)\}\in\mu
        \quad\Longleftrightarrow\quad \kappa\setminus X\in\mu,
$$
a contradiction. No assertion about the value of $j(\mu)$ is used.

## KB02. A hereditary-size bound

Let $t$ be any infinite cardinal of $U$ such that $t^\omega=t$ there and $|\mathrm{TC}(\{\mu\})|^U\le t$. Then $P(\mu,\beta)$ fails for some $\beta<(t^+)^U$.

Put $\Theta=(t^+)^U$ and $B=C_\Theta^U$. The appearance bound of K:hull and the stage size estimate give $B=C\cap H_\Theta^U$. The stage estimate uses at most $t$ formulas with parameters from a stage of size at most $t$, at most $t$ streams into each ordinal below $\Theta$, and at most $t$ preceding stages at a limit below $\Theta$. Thus $B$ is transitive and countably closed in $U$. It contains $\mu$ and every $C$-subset of $\kappa$, since $\kappa$ is the union of the members of the measure. Each proper stage, its satisfaction relation and each bounded stream space belong to $B$. There is no requirement $t^{|\kappa|}=t$.

If $P$ holds at all alphabets below $\Theta$, take the ultrapower of $B$ using functions in $C$. For the existential step of Łoś take the least stage of an available witness for each successful index, using set satisfaction in $C$. They are bounded below $\Theta$ by regularity in $U$ and $|\kappa|^U\le t$. One bounded stage has a surjection from a stream space with alphabet below $\Theta$ by K:stages. Pull the requirements back to that space with dummy inputs elsewhere. A selector on a large set gives the required representing function in $C$. This proves Łoś. External countable completeness gives well-foundedness, and Łoś gives extensionality.

Its transitive target $M$ has height at least $\Theta$ by the constant functions. Every stream of ordinals below its height in $U$ belongs to $M$. Choose one representative per entry in $U$ with ordinal values in $B$, using zero off its successful indices. Their list belongs to $C$ by K:stages. At each index the resulting stream belongs to $B$ by countable closure. The function of those streams is a representative for the required stream, since natural numbers are fixed. Thus by elementarity and absoluteness of set satisfaction the target computes the genuine Chang stages through every ordinal below $\Theta$. Equivalently one can transfer the stage and satisfaction predicates in KB03. We get $B\subseteq M$, contradicting KB01.

In particular for $W=V_\lambda^C\models\mathrm{ZFC}$ carrying $\mu$ take $t=|(2^\kappa)^W|^U$. The rank gives the same $\kappa$-subsets, completeness and normality tests in $C$. The set $\mathcal P^W(\kappa)$ has size $t$ externally, and $\mu$ has that size by complementation. All countable lists from this power set in $U$ belong to $W$, and $W$ codes such lists by subsets of $\kappa$. Hence $t^\omega=t$. Choice in $W$ gives all selectors at alphabets below $\lambda$. Therefore the least failure $\beta$ satisfies
$$
   \lambda\le\beta<(t^+)^U,\qquad
   |\beta|^U=|\lambda|^U=|(2^\kappa)^W|^U .
$$
In particular each least failure has exactly the ambient size of the rank height even if $(2^{|\kappa|})^U$ is larger.

## KB03. A bound by an actual construction stage

For every infinite ordinal $\alpha$ such that $\mu\in C_\alpha$, the assertion $P(\mu,\alpha)$ fails. More precisely, if $\mu$ belongs to a full choice rank $W$ as above and $\beta$ is its least failing alphabet, then
$$
          \mu\notin C_{J_\mu(\alpha)} \qquad (\omega\le\alpha<\beta).
$$
In particular $\mu\notin C_\beta$, by continuity at the infinite cardinal $\beta$. Cardinality here follows from transferring all streams along a bijection with a smaller ordinal if one existed.

Let $A_0=C_{\alpha+\omega}$. This set is transitive and closed under finite sets and tuples by the definability clause at successors. It contains $\alpha$. Indeed $\xi\in C_{\xi+1}$ by induction, since if $\xi\notin C_\xi$ then the ordinals of $C_\xi$ form exactly $\xi$. If $\mu\in C_\alpha$, $A_0$ contains every $C$-subset of $\kappa$. Members of $\mu$ are present by transitivity and the others are obtained by complementation in $\kappa$, which belongs to $\mu$ as the whole measure space. Take $A=A_0$ for this case. In the choice-rank case let $A$ be $A_0\cup\mathrm{TC}(\{\mathcal P^C(\kappa),\kappa\})$ closed under finite sets by $\omega$ steps in $C$. This is still transitive.

Suppose $P(\mu,\alpha)$ in the first case, or $\alpha<\beta$ in the second. There is a surjection in $C$ from $\rho^\omega$ onto $A$ with $P(\mu,\rho)$. Indeed K:stages codes $A_0$ with alphabet $\alpha+\omega+\omega$, which injects into $\alpha$ by coding the two countable blocks and the first $\omega$ entries inside $\omega$. Use $\rho=\alpha$ in the first case. In the second use the wellorder in $W$ of $\mathcal P^W(\kappa)$ and take $\rho=\max(\alpha,(2^\kappa)^W)$, still below $\beta$. Codes for finite sets formed from earlier entries are finite trees. The finite tags and interleavings use the same stream alphabet. Invalid codes get a fixed default.

Use the set structure in $C$ on $A$ with membership, the constant $\alpha$, the two graphs of $\eta\mapsto C_\eta$ and $\eta\mapsto\eta^\omega$ through $\alpha$, and a ternary satisfaction predicate for $C_\eta$ at a formula code $n$ and finite assignment $a$ for $\eta\le\alpha$. These relations belong to $C$ by set recursion. Every indicated stage and stream space is in $A_0$, and the assignments belong to $A$. The following statements are first-order in the expansion.

1. Both graphs are total and single-valued on the ordinals through $\alpha$. The second returns the set of all streams into its argument.
2. The satisfaction predicate obeys the truth clauses for each formula and assignment over the corresponding stage. The stages start at the empty set and take unions at nonzero limits.
3. At a successor the stage consists exactly of the hereditary stream base and the subsets of the preceding stage defined by the satisfaction predicate with a formula code and a finite parameter tuple. Each formula with parameters has its corresponding subset.

The hereditary stream base is tested by a finite membership chain from the whole stream space, including length zero. The satisfaction clauses can be given separately for each fixed formula, since every natural number will be standard in the transitive collapse. The successor assertion quantifying over all formula codes uses the one predicate. No power set axiom is required in $A$.

Take the ultrapower of this expanded structure by functions in $C$. The one surjection and $P(\mu,\rho)$ give Łoś by pulling each family of witness requirements back to $\rho^\omega$. The transitive collapse $M$ exists by external countable completeness. The image of the distinguished ordinal is precisely $J_\mu(\alpha)$ by the comparison of its representatives. Every ambient stream into that ordinal is in $M$. Indeed take representatives with values everywhere below $\alpha$, using zero as a default. Their countable list belongs to $C$ by K:stages. At each index the list of their values is in $\alpha^\omega\subseteq A_0$, giving one representative for the required stream. Natural numbers and all finite tuple operations are computed correctly. Thus the transferred stream spaces are genuine through the distinguished ordinal. The satisfaction clauses give genuine satisfaction by induction on each formula, and the stage clauses now give the actual stages through $J_\mu(\alpha)$ by transfinite induction. In particular $C_{J_\mu(\alpha)}\subseteq M$. KB01 excludes $\mu$ there. Since $J_\mu(\alpha)\ge\alpha$, this proves both claims.

## KB04. The rank boundary and constructibility over a stage

Suppose $W=V_\lambda^C\models\mathrm{ZFC}$ and $\mu$ is a normal measure there. For $\alpha<\lambda$ all functions $\kappa\to\alpha$ in $C$ lie in $W$ by rank, so $J_\mu(\alpha)$ equals the ordinal image computed by the ordinary ultrapower in $W$. In particular every such image is below $\lambda$, and the images are cofinal in $\lambda$. The full rank supplies all functions for these tests, while KB03 gives $\mu\notin C_\lambda$. The membership $\mu\in V_\lambda^C$ does not give membership in the construction stage. Naming $\mu$ as a constant on the source side puts its image in the target.

There is a further restriction. Write $L(C_\lambda)$ for the union of the definability hierarchy starting at the transitive set $C_\lambda$ and taking unions at limits. If $\mathrm{cf}^C(\lambda)\ne\kappa$, then
$$
                         \mu\notin L(C_\lambda).
$$
This includes countable cofinality. It excludes membership in this model for normal measures at all but at most one of the measurable cardinals of $W$.

First $J_\mu(\lambda)=\lambda$. If $\mathrm{cf}^C(\lambda)>\kappa$, each function $\kappa\to\lambda$ in $C$ has bounded range. At smaller cofinality associate to each value the least index of a strictly larger bound on a fixed cofinal sequence. Completeness makes this index constant on a large set. In either case every class is represented by a bounded function, proving the equality from the preceding calculation.

Write $D_0=C_\lambda$, $D_{\zeta+1}=\mathrm{Def}(D_\zeta)$ and use unions at limits. Suppose $\mu\in D_\gamma$. Take $A=D_{\gamma+\omega}$, closed under finite tuple operations. It contains every $C$-subset of $\kappa$ by complementation. By the finite definition trees of K:stages, using individual $C_\lambda$ leaves and ordinal stage and syntax labels, there is a surjection in $C$
$$
                       \theta\times C_\lambda^{<\omega}\longrightarrow A
$$
for some ordinal $\theta$. The whole starting level is a fixed parameter. For any $\kappa$-indexed family of nonempty subsets of $A$ in $C$, take at each index the least $\delta<\lambda$ allowing some preimage with all leaves in $C_\delta$. These exist by finiteness. The same cofinality calculation puts these bounds below one fixed $\delta'<\lambda$ on a large set. Now $C_{\delta'}=C_{\delta'}^W$ belongs to $W$ and has a wellordering in $W$, hence also in $C$. Least successful preimages in the wellorder of $\theta\times C_{\delta'}^{<\omega}$ give a selector on this large set in $C$.

Form the expanded ultrapower as in KB03. For the Chang stages include graphs and satisfaction through $\lambda$ but require the stream space graph only at $\eta<\lambda$. Also name the $D$ hierarchy through $\gamma$ and its stage satisfaction. The domain $A$ contains all the indicated stages, stream spaces, finite tuples and ordinal bounds. The predicates themselves are sets of $C$. The selector just proved gives Łoś. The image of $\lambda$ is $\lambda$. Each ambient stream into an ordinal $\eta<\lambda$ is represented using functions bounded in one $\alpha<\lambda$ with $\eta<J_\mu(\alpha)$, by the cofinality of the images below $\lambda$. The function of coordinate lists has values in $\alpha^\omega\subseteq C_\lambda$, as required. Thus the Chang stages are genuine through $\lambda$ by induction, including the union at $\lambda$. The transferred $D$ hierarchy therefore starts at the actual $C_\lambda$ and agrees through $\gamma$ by absoluteness of definability and unions, since its new length bound is at least $\gamma$. This places $\mu$ in the target, contradicting KB01.

The conclusions restrict the locations of measures and first failing alphabets. They do not by themselves exclude a full choice rank with unbounded strong cardinals.

## KB05. All smaller bases and the countable-cofinality case

Let $\beta$ be the first failing alphabet in the choice-rank case. A stronger consequence of the argument is
$$
\begin{aligned}
 \mu&\notin L(C_\eta) &&(\eta<\beta),\\
 \mu&\notin L(C_\beta) &&\text{if }\mathrm{cf}^C(\beta)\ne\kappa .
\end{aligned}
$$
The second assertion includes $\mathrm{cf}^C(\beta)=\omega$. Fix a limit $\delta\le\beta$ of cofinality different from $\kappa$ in $C$. We prove exclusion simultaneously at all bases $\eta\le\delta$. For $\eta<\beta$ we may take $\delta=\eta+\omega<\beta$, since $\beta$ is an uncountable cardinal of $C$.

As in KB04 every function $\kappa\to\delta$ in $C$ is bounded on a large set. Thus $J_\mu(\delta)=\sup_{\alpha<\delta}J_\mu(\alpha)$. Let $D^\eta_\zeta$ be the definability hierarchy starting at $C_\eta$ and suppose $\mu\in D^{\eta_0}_\gamma$ for some $\eta_0\le\delta$. Take the union of $D^\eta_{\gamma+\omega}$ over all $\eta\le\delta$ and close it under finite sets by $\omega$ steps to form the transitive domain $A$. Every $C$-subset of $\kappa$ belongs by complementation in the hierarchy witnessing $\mu$. The graphs and satisfaction predicates are sets of $C$ as in KB03. Include the Chang stages through $\delta$, stream spaces below $\delta$ and **all** hierarchies $(\eta,\zeta)\mapsto D^\eta_\zeta$ for $\eta\le\delta,\ \zeta\le\gamma$, with both ordinal bounds. The domain contains every indicated stage and finite assignment.

The presentation in KB04 now uses $\theta\times C_\delta^{<\omega}$ for some ordinal $\theta$, adding the ordinal base index and any finite-set formation operations to the codes. The least bounds on witness leaves lie below a fixed $\zeta'<\delta$ on a large set. At each such index take the least ordinal coordinate allowing leaves in $C_{\zeta'}$. By K:stages and finite interleaving these tuples of leaves admit a stream presentation with alphabet $\zeta'+\omega+\omega<\beta$, using cardinality in $C$ for this inequality. Pull the remaining requirements back to this space with dummy fibers elsewhere. Minimality of $\beta$ gives a selector after restriction to a large set. This supplies Łoś.

For each ordinal $\xi<J_\mu(\delta)$ choose $\alpha<\delta$ with $\xi<J_\mu(\alpha)$. The coordinate lists representing an ambient stream into $\xi$ have values in $\alpha^\omega\subseteq C_\delta$. As in KB03 the target thus has the actual Chang stages through $J_\mu(\delta)$, with a union at that limit. The transferred definability hierarchies have the actual bases for every $\eta\le J_\mu(\delta)$ and agree through $\gamma$ by induction. In particular the actual ordinal $\eta_0$ occurs among those base indices whether or not the map fixes it. This puts $D^{\eta_0}_\gamma$ in the target, contradicting KB01.

## KB06. Inputs and scope

In this note $P(\mu,\alpha)$ means that every family in $C$ indexed by $\kappa$ of nonempty subsets of $\alpha^\omega$ admits a selector in $C$ on a set in $\mu$. Normal measures are nonprincipal, $\kappa$-complete ultrafilters on uncountable cardinals, closed under diagonal intersections. The inputs K:stages and K:hull are the stage calculations and hereditary-size bound in *The Chang model*. The arguments here use set recursion, set satisfaction and the explicitly verified ultrapower calculations. KB02 and KB05 refine the size and selection restrictions for a given normal measure. The exceptional possibility for membership in $L(C_\lambda)$ requires both $\beta=\lambda$ and $\mathrm{cf}^C(\lambda)=\kappa$. The existence question for a full choice rank with unbounded strong cardinals is not settled by these restrictions.
