# Comparing forced measures

Mathematical working notes, 24 December 2026 UTC. The labels D01–D18 are the claim identifiers in the accompanying inventory. The arguments use the set forcing calculus proved in the paper. The hierarchy uses only set recursions and satisfaction on sets.

## D01–D03. From one fixed parameter to many measurable positions

For a tuple $\vec a$ of fixed objects use definitions with those objects as single parameters. In the hereditary class the root $y$ of $\operatorname{TC}(\{y\})$ is one of the elements tested. Coding definitions over ranks makes all variable-code tests first order. The useful form of reflection takes the least larger rank containing a witness for each true existential instance on tuples from the current rank. The set of least witness ranks exists even without Choice. Iterating this operation through $\omega$ gives a reflecting rank for a fixed finite list closed under subformulas.

The forcing which adds one further parameter can be read directly from the resulting code order. For $x\in Z$ with $Z$ ordinal definable using $\vec a$, form the codes $u$ for the nonempty $\mathrm{OD}(\vec a)$ subsets $Z_u$ of $Z$, retaining exactly the first code for each set. The order is

$$
                     u\le v \quad\Longleftrightarrow\quad Z_u\subseteq Z_v .
$$

Both the code set and the comparison table are in $D=\mathrm{HOD}(\vec a)$. These are sets of finite ordinal data, definable using the allowed parameters. Given a dense set $J\in D$, the residual set $Z\setminus\bigcup_{u\in J} Z_u$ is also $\mathrm{OD}(\vec a)$. If nonempty its code has no refinement in $J$. Thus $G_x=\{u:x\in Z_u\}$ is generic. To read a subset of an ordinal definable from $\vec a,x$, code at coordinate $\xi$ the set of alternatives $z\in Z$ giving the positive answer there. Assign a special symbol to the empty set. The entire array is in $D$. Evaluation against $G_x$ gives precisely the original subset. A relation on an ordinal with one designated point codes a transitive closure with its root, and the same calculation reads it. This gives

$$
                  \mathrm{HOD}(\vec a,x)=D[G_x].
$$

Both sides here are choice models. It is the set of codes, the order, and the coordinate arrays that are required in $D$.

For a measurable $\kappa$ in a $\mathsf{ZF}$ universe take a witness $\mu$ and apply this with $x=\mu$. In $D'=\mathrm{HOD}(\vec a,\mu)$ the trace

$$
                   \mu\cap\mathcal P^{D'}(\kappa)
$$

is a set by hereditary definability. Its completeness for ordinal-indexed families of length $<\kappa$ follows by using each internal family in the universe. Thus in $D$ some set forcing can make $\kappa$ measurable. This is a separate existential assertion at each measurable. The construction over $D$ only needs the unboundedness of the class $T$ of such ordinals. The tuple can be a real $r$ or can also include an existing measure as a fixed extra object.

A witness at $\kappa\in T$ may be normalized in its choice extension. In the order on functions $\kappa\to\kappa$ modulo a witnessing ultrafilter, choose a least class above the constants. Countable completeness rules out descending sequences, and Choice gives well-foundedness. The identity is above all constants by nullity of bounded sets. Pushing the measure along a representative of the least such class gives a normal measure. A regressive function on a positive set yields by composition a smaller class, hence a bounded and then constant value almost everywhere. For a condition $q$ forcing this named normal measure, cone restriction of a name uses the recursion

$$
  \sigma\upharpoonright q
   =\{(\tau\upharpoonright q,s):(\tau,p)\in\sigma,\ s\le p,\ s\le q\}.
$$

The equality of evaluations follows by directedness through $q$. This supplies a record $(\kappa,\mathbb P,\dot U)$ whose top forces a full normal measure. In the ground its $\kappa$ is inaccessible. Short cofinal maps persist to the extension and contradict completeness, as do shorter enumerations. For an injection into $\mathcal P(\xi)$ with $\xi<\kappa$, the $\xi$ measure decisions of the bit values would make the injection constant on a positive set.

## D04–D08. How to lift the actual records

Inside a transitive choice model $N$ let $M=V_b^N$ for an inaccessible $b$. Let $F\in M$ be a set of records there. Two different rank estimates are useful.

* For $\mathbb P\in M$ every dense subset in $N$ belongs to $M$ by rank. Through a common generic, a name for a subset of $\kappa\times\kappa$ has a representation by its membership decisions, a subset of $(\kappa\times\kappa)\times\mathbb P$ in $M$. This also handles graphs of short sequences of subsets of $\kappa$ and the regressive function tests. Validity of the given record and the two possible signs on a fixed old subset of $\kappa$ are identical in the two forcing computations.
* Every function in $N$ from $\kappa<b$ into $M$ belongs to $M$. Its range has bounded ranks below $b$ by regularity. This bound also covers functions whose values are unrelated to the record.

For a particular active step the filter $g$ is external to the source, and the truth test on old sets is

$$
  x\in U_g\quad\Longleftrightarrow\quad
       \exists p\in g\ (M\models p\Vdash\check x\in\dot U).
$$

Use only functions in the old source to form its quotient. Equality and membership of two terms reduce to the tests on their pointwise truth sets. The constant map is elementary by the formula induction, using Collection and Choice in the old source for an existential witness function. Requiring the displayed test at the seed and generation of the target by function terms at that seed characterizes the entire quotient up to isomorphism. In a well-founded target the predecessors of the identity seed are exactly the constant classes of ordinals below $\kappa$. Tails give one inclusion and normality gives the other. Hence $s=\kappa$ and the embedding fixes each lower rank pointwise, since its sets admit enumerations of length below $\kappa$.

In the higher quotient $q$ using $N$-functions, a representative of a member of $q(M)$ lies in $M$ pointwise on a large set. Fill the other positions with $\varnothing$. By the second bound above the modified function belongs to $M$. Thus the lower target maps onto the full structure on the members of $q(M)$. There is also an independent certificate of well-foundedness of the lower quotient. In $N[g]$, the set $M$ and its old functions are available. A descending sequence of representatives there has a point of simultaneous descent by countable completeness in $N[g]$. Foundation precludes this. A decreasing ordinal rank on the lower quotient in $N[g]$ excludes an external descent. This only tests completeness on sequences of $N[g]$.

For a coherent diagram of such steps, padding is the identity, and a limit is the quotient of the tagged earlier elements by equality at a common later stage. Elementary maps and representation by earlier elements characterize the limit. If both diagrams are well founded through $\nu$, the one-step computation and representatives at limits give

$$
    M_\alpha=V_{q_{0\alpha}(\theta)}^{N_\alpha},
    \qquad q_{\alpha\beta}\upharpoonright M_\alpha=p_{\alpha\beta}
           \quad(\alpha\le\beta\le\nu)
$$

for the lift from an inaccessible height $\theta$ to a larger inaccessible height. In particular $F_\alpha$ is literally the same set in the two structures. All its records and the supplied external filters may be used again at the higher step.

### A countable criterion

For an inaccessible height $\theta$ in a background $B$ and a set $F$ of records in $V_\theta^B$, consider all elementary diagrams with this start, allowing abstract membership structures as stages. The length $t$ can be any ordinal of $B$. In a countable presentation, a failure of well-foundedness gives an infinite descending list of internal ordinals by taking internal ranks on a membership descent. Every internal ordinal lies below the image of some ordinal of the initial rank. At a successor replace nonordinal values of a representing function by zero and bound its range in the source. At a limit pass to a representative.

For $a<\theta$ represent a possible failure by a diagram of length $t$ with such a list at the end below the image of $a$. Collapse $V_\theta^B$ and $t+1$ to countable size by one finite enumeration. Define $\mathsf{Bad}$ to mean that the top forces the existence of this presentation. Finite permutations of the enumeration indices make arbitrary two conditions compatible after moving one. Hence the test on checked parameters is decided by the top.

With the data enumerated, the test is a branch test on finite strings of integers. Put into the tables the enumerated ground, the stage order, the candidate structures, maps, filters, seeds and descent. Include satisfaction tables for formula numbers and finite tuples. Verification of these tables, including the quantifier clauses, uses only number quantifiers. Use the fixed forcing formula in each satisfaction table. Generation, coherence and existence of earlier representatives at limit stages are also arithmetic tests. For the remaining numerical quantifiers insert tables of choices depending on the preceding universal integers. Require at a node that no completed finite test yet examined has failed. Scheduling the first $n$ tests for $n$ steps at depth $n$, with missing table entries deferred, ensures that every false instance is eventually rejected.

When there is no branch, well-founded recursion in a transitive choice model gives the tree an ordinal rank. Both witnesses, a branch and a decreasing rank, persist to larger universes. This gives the three transfer rules below.

1. In any outer choice universe with the same ordinals in which the data are countable, the branch test agrees with $\mathsf{Bad}$ in $B$. Force once more with the same finite enumeration order. The new enumeration is generic over both. In the common extension, first occurrences translate between enumerations. A branch and a contrary rank could not coexist there.
2. If a countable transitive choice model contains the data and the diagram exists externally, take a generic through any condition purporting to force failure of the existence test. A contrary ordinal rank in that extension would be contradicted by the external diagram. The small model therefore satisfies $\mathsf{Bad}$.
3. A positive $\mathsf{Bad}$ test in an inaccessible rank of $B$ containing the data transfers up to $B$ through an enumeration generic over $B$.

### Ordering the two minimal parameters

Let $\Xi(a,u)$ allow all inaccessible heights $\theta$, all valid $F$ in the height and all lengths $t\le u$ in the preceding test, with $a<\theta$. Minimize $u=\tau$ first, then $a$, and fix the resulting $\theta,F$. In a higher inaccessible rank $V_\Theta^B$ containing $\theta,\tau$ we have

$$
                V_\Theta^B\models\forall c<a\ \neg\Xi(c,\tau).
$$

Indeed each possible smaller height is genuinely inaccessible by boundedness of the power set and function tests. The smaller rank and its satisfaction are unchanged. Transfer rule 3 would send a positive failure up to $B$.

After making the higher rank and $\tau$ countable, transfer rule 1 supplies the bad diagram and excludes failures at every shorter length on either rank, by the initial ordinal bound on descents. This gives the lifting equations on all proper prefixes. At a successor use only the lift to the predecessor and the rank certificate on the lower quotient. At a limit write the first descending ordinal as $p_{\alpha\tau}(c)$. The lift $q=q_{0\alpha}$ has a countable transitive target $N$ with

$$
 c<q(a),\qquad M_\alpha=V_{q(\theta)}^N,\qquad
 F_\alpha=q(F),\qquad s=\operatorname{ot}([\alpha,\tau))\le q(\tau).
$$

In particular $s\in N$. The tail has length $s$, and the remaining list descends below the image of $c$. Transfer rule 2 gives $N\models\Xi(c,q(\tau))$, contradicting the displayed universally quantified assertion by elementarity.

This excludes failure in $B$ and, by transfer rule 1 after a further countable presentation, in any outer choice universe with the same ordinals. Arbitrary external schedules of internal normal measures are a special case with trivial forcing. Lifting a diagram can therefore be carried out in the universe where it is given, also when the higher structures there are uncountable.

## D09–D13. Comparing the possible signs

For a spaced set $d$ and a set of records $F$ on $d$, let $S_F(\kappa,x)$ collect the positive and negative decisions made by individual conditions at a slot $\kappa$ on an old subset $x$. Its value is nonempty. The construction uses the predicate

$$
 P_F(\kappa,x)\quad\Longleftrightarrow\quad
    \kappa\in d,\ x\subseteq\kappa,\ S_F(\kappa,x)=\{+\}.
$$

The later uses require the sign to be a singleton on every internal query. This is why a comparison must inspect all pairs of signs, including at identical initial structures.

### Termination with unequal domains

In an outer choice universe with countable starts, compare the transported record families. Scan the actual current domains in parallel until the first discrepancy of either kind. If the entries differ, move the smaller side and pad the larger. At a shared entry with opposite signs on the same subset belonging to both models, move both sides with the respective witnessing records and filters through the witnessing conditions. Stop if a domain is exhausted without a discrepancy.

At a move with critical point $\delta$, for the active domain $e$ the seed identity reads

$$
             \delta\in p(e)\quad\Longleftrightarrow\quad e\cap\delta\in U_g .
$$

Spacing makes the right side false. On a padded side that ordinal was already absent. All earlier power sets remain fixed since the step fixes the ranks below $\delta$. On a fixed earlier argument $z\subseteq\xi<\delta$ the statement of each possible sign is a formula with parameters $F,\xi,z$. Elementarity therefore gives exactly the same sign for $p(F),\xi,z$, independently of the ranks of the record names. At a limit use earlier representatives for members of the protected power sets. The subsequent disagreement ordinals strictly increase.

If no stop occurs below the outer $\omega_1$, one move type occurs on a stationary set of limit stages. The disagreement ordinal is an element of both transitive structures. For a double move the distinguishing subset is also common. Take a single earlier comparison index with representatives on both sides for these finitely many objects. A regressive map is constant on a stationary subset by diagonal intersection of clubs. The two structures at the resulting earlier index are countable, so we can keep all representatives constant on a stationary subset by closure of the club filter under countable intersections. For any two selected stages the maps between them transport both copies of the ordinal and, if present, both copies of the distinguishing subset to the same later objects. At a single move only one side transports the ordinal strictly above itself. At a double move the two subset images disagree at the old seed, which all subsequent maps fix. This proves termination.

### Comparing a bounded query over a transitive set

Fix a transitive $X$ of rank below every slot and an optional real $r$. Use $J_0=X$ and definability over each preceding level with finite parameters and $r,d,P_F$ as predicates. The successor of the empty level is $\{\varnothing\}$. Suppose $x\subseteq\kappa$ in $J_\rho$ has both signs. Choose an inaccessible rank containing all the data through this calculation, then compare two copies of it in a countable collapse. The terminal maps $i,j$ may be oriented with $i(d)$ initial in $j(d)$. Lift to a higher original rank whose height exceeds both terminal heights and $i(\rho)$. This choice uses unboundedly many original inaccessibles. The transported data and original power sets at their slots agree with the earlier terminal cuts. The agreement of the forcing tests at these cuts is exactly the first rank estimate of D04.

On the right restrict the domain to the ordinal cut $\sup\{\xi+1:\xi\in i(d)\}$. The higher right model contains this ordinal. Starting with the same $X$, the same real and the same domain, both predicate computations are identical through $i(\rho)$. At a common level all queried subsets are common subsets. Outside the domain and on arguments that fail the subset condition the predicate is false on both sides. Agreement of satisfaction and union at limits now put $i(x)$ in the right model as well. It must have a unique sign on the left, contradicting the transferred assertion. For two families on the same domain apply the result to their union and compare the levels to this common calculation.

### Three boundedness arguments

First, in one prefix the least levels of appearance of the internal subsets of any fixed element are bounded by ambient Replacement. At a higher level one defines the relative power set. Reflection to levels closed under the least-witness bounds gives the two schemes. With empty initial set the successive least-definition orders wellorder each level. The required traces of predicates on earlier levels are obtained by definition on the appropriate tuple carrier in a later level.

Second, at the set of slots the whole carrier of pairs $(\kappa,x)$ with $x$ an internal subset belongs to the prefix. Restrict a later trace to this carrier to obtain the vector $K_d$ of measures. For a given slot and a single record there unanimity implies that the top forces the designated decisions on the entire checked carrier. A counterexample name would be decided equal to a specific checked element on a stronger condition. Every internal completeness or regressive function test is then covered by the one forced measure at this slot. Cutting $K_d$ by an ordinal reconstructs shorter prefixes internally, because at each step the internal recursion only queries internal arguments. With one real computed from another, the same reconstruction gives inclusion for the changed real. Mutual computation gives equality.

Third, take the spaced list of least possible members of $T$ above the supremum of earlier successors, with the first entry optionally specified. At each slot use all records of the least rank of the triple. This is a uniform set choice at any set length, independent of the real. For every fixed rank bound collect the least prefix indices of the members of the union below it. One sufficiently late prefix has the entire final rank. Reflection to these rank sets gives the schemes for the union $C$. A slot measure stabilizes when its power set does. Later short sequences and regressive functions are tested in a single later prefix along with that measure. For any bounded prefix use the supremum of its stabilization indices. One later vector supplies the entire bounded vector of stabilized measures in $C$.

## D14–D16. Identifying the predicate inside the pure model

The calculation needed at a comparison cut is

$$
                  V_\sigma^R\cap L[r,K]^R=L_\sigma[r,K]^R
$$

for $\sigma$ inaccessible in $R$ above the ranks of $r,K$. To bound the appearance level of $y$ on the left, take a high rank containing the recursion through such a level and its satisfaction tables. Close a set of size $<\sigma$ under least witnesses for all formulas in that rank. Include the tables and recursion as elements, and include the members of $\operatorname{TC}(\{y,r,K\})$ individually. Countably many closure steps suffice. After collapse $y,r,K$ are fixed. The represented levels have all their actual finite parameter tuples, so the satisfaction tables are correct by formula induction and give exactly the definable subsets at each successor. The collapsed ordinal index is below $\sigma$. The reverse inclusion follows from level ranks. This also works for each ordinal restriction of $K$. The canonical order appends new elements at each successor, so the cut is an initial segment of the order.

Call a full normal measure extra if its cardinal is unlisted or if its decisions differ from the indicated measure on the subsets of the hierarchy under consideration. Take the shortest prefix with an extra measure, and work in this prefix $R=L[r,K]$. It computes all earlier prefix hierarchies literally. Each has just its listed measures. Take the least cardinal $\kappa$ with an extra measure and the first extra measure $W$ there in the canonical order. If $\kappa$ is listed let $x$ be the first subset distinguishing $W$ from $U=K(\kappa)$. The preceding cut calculation and the low ranks of every test of fullness and normality give these same assertions at all sufficiently high inaccessible cuts of $R$.

With $d=\operatorname{dom}K$, the set $d\cap\kappa$ is null for every normal measure at $\kappa$, also if $\kappa$ is unlisted. Otherwise $\xi\mapsto\sup(d\cap\xi)$ is regressive on a positive set by spacing. Two points in one unbounded constant fiber above its value give the contradiction. This gives $\kappa\notin j_W(d)$.

Choose inaccessibles $\theta<\lambda<\Theta$ of $R$ with all the initial data and records below $\theta$. They exist by downward inaccessibility from the background. Collapse $V_\theta^R$ by the finite enumeration order. Pad the left copy and take $j_W$ on the right, then compare the images of the listed vector, using only those records from this point on. Write $i,l$ for the terminal maps, with $l$ including the initial right step, and $I=i(K), J=l(K)$.

The collapse order has size $\theta$. For a name forced to map $\delta<\lambda$ into $\lambda$, at each argument there are at most $\theta$ possible output ordinals. The union of these sets of possible outputs has size at most $|\delta|\cdot\theta<\lambda$. Every subset of $\delta$ has a representative name coded by a subset of the product of $\delta$ with the forcing, of which there are fewer than $\lambda$ in $R$. Thus $\lambda$ stays inaccessible. The countable terminal heights are below it. Lift both diagrams to $V_\Theta^R$ in this very extension. D08 applies here since the upper records use trivial forcing. The higher targets $P,Q$ extend the respective former targets as literal rank cuts. They both reach beyond $\lambda$, which is inaccessible in each by downward absoluteness. Both vector images lie below $\lambda$.

If $\operatorname{dom}I$ is proper initial in $\operatorname{dom}J$, restrict $J$ to that prefix $J'$ in $Q$. The level comparison and cut identity give

$$
        V_\lambda^P=L_\lambda[r,I]^P=L_\lambda[r,J']^Q
                     = V_\lambda^Q\cap L[r,J']^Q .
$$

In this rank $i(W)$ is an extra full measure. Its fullness, and any subset distinguishing it from the listed one, are tested in exactly the same rank of the shorter hierarchy in $Q$. This contradicts the assertion about proper prefixes transported to $Q$. Interchanging the roles excludes the opposite proper inclusion. For equal domains the calculation gives $V_\lambda^P=V_\lambda^Q$ and $I=J$. The first offending choices have the same definitions at this cut, hence

$$
                 i(\kappa)=l(\kappa),\quad i(W)=l(W)
$$

and $i(x)=l(x)$ when the distinguishing subset is defined. For an unlisted $\kappa$ the left copy fixes it throughout comparison and the initial right step moves it. This includes the case of an empty list. For a listed $\kappa$ the right list still contains $j_W(\kappa)>\kappa$. Consequently the first comparison move uses $U$ on the left and pads on the right. All later moves are higher. Membership of the old seed $\kappa$ in the two images of $x$ gives the opposite decisions by $U,W$. Both cases exclude an extra measure.

In the union a prefix containing a full measure $W$ contains every final subset at its cardinal, since each is a member of $W$ or the complement of one. The prefix result therefore identifies exactly the stabilized measures in the pure union. Existence and uniqueness recover the predicates. A prefix cut ordinal, a level and a canonical order index define any object from $r$ inside $C$, so $C=\mathrm{HOD}^C(r)$.

## D17–D18. Reconstructing from the ground

Apply the parameter forcing calculation in $C$ with $Z=\mathcal P(\omega)^C$ and $x=r$. In $C$ the least codes inject into $\mathcal P(Z)^C$, whose size is below every listed $\kappa$. Their canonical ordering is in $D=\mathrm{HOD}^C$ and its ordinal type is the same in $D$ and $C$. Thus $C=D[g]$ by an order of $D$-size below each listed $\kappa$.

The traces $u_\kappa=U_\kappa\cap\mathcal P^D(\kappa)$ and each bounded vector of them are hereditary ordinal definitions in $C$. They are in $D$ and every internal measure test restricts to $D$. For a name for $x\subseteq\kappa$ in $C$ use in $D$ the profiles of the conditions forcing $\xi\in\dot x$. There are fewer than $\kappa$ profiles by inaccessibility in $D$. Exactly one cell belongs to $u_\kappa$. At $g$ the whole cell lies in $x$ or the whole cell lies in its complement. Hence

$$
          x\in U_\kappa\quad\Longleftrightarrow\quad
                  \exists y\in u_\kappa\ (y\subseteq x).
$$

Take any transitive $\mathsf{ZF}$ model containing $D,r$. Run its hierarchy for a given bounded prefix using the old vector of traces and this last incidence rule. At each common level the test is absolute and agrees on every argument, so levels stay common by satisfaction and unions. This recovers every element of $C$. In particular an intermediate model containing the ground and the real already equals the whole choice cover. The result applies with a prescribed first cardinal and, after relativization to $\mathrm{HOD}(r)$, in a $\mathsf{ZF}+\mathsf{CM}$ universe without a choice assumption.

