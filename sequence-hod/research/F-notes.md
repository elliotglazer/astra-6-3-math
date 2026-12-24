# Realizing a symmetric rank and transferring the witness

The two underlying questions are how much of a symmetric interpretation is needed to test one sentence, and how much of a choice ground is needed to recognize the same rank in a new universe. The following calculations track the objects that answer these questions. Claim identifiers refer to the companion ledger. Throughout, $H^U$ allows a countable ordinal sequence as one individual parameter in a definition over $U$. Each member of the transitive closure has its own definition. The letter $D$ denotes a choice ground when discussing forcing.

## F01–F03 · Replacing a quantifier over names by a set calculation

Fix a system $(P,\Gamma,\mathcal F)$ with literal stabilizers. Translate the order, group and action to ordinal carriers of hereditary size at most an infinite $\mu$. Keep $\mathcal F$ as a separate set. The distinction between an ordinal carrier and a bound on the filter is useful because the filter need only be fixed as an element of an elementary hull.

For a hereditary name $\tau$ consider its array of answers on $P\times\Gamma$,

$$
       a_\tau(p,\pi)=1\iff p\Vdash \tau=\pi\tau .
$$

Use the full atomic tables on translated subnames in a sufficiently high set universe. All translates can be included in one set by equivariance of the subname operation. Take a hull of size $\mu$ containing these tables, $\tau$ and the system, fixing the order, group and action pointwise. Write $r$ for the image of $\tau$ in the transitive collapse.

* If $J\in\mathcal F$ belongs to the hull then all its elements belong to it. Hence the collapsed subgroup is the same $J$. The image of a literal stabilizer fixes the image name. The hereditary checks are therefore valid in the original system.
* The pairs in each collapsed name are exactly the images of its member pairs in the hull. The action commutes with collapse, since every automorphism is fixed. Forcing equality and membership on this collapsed family are absolute by the atomic recursion on names and coefficients. This includes all conditions of $P$.
* Every ordinal of the transitive collapse is below $\mu^+$. Equivalently the transitive name tree of $r$ has at most $\mu$ nodes, so its rank is below $\mu^+$ by regularity. We have $a_\tau=a_r$.

The needed information is equality of two translates at the actual generic. If $(\pi r)^G=(\pi' r)^G$, take a condition witnessing equality and apply $\pi^{-1}$. The array transfers the resulting assertion about $r$ and $\pi^{-1}\pi' r$ to $\tau$. Translating back and evaluating gives $(\pi\tau)^G=(\pi'\tau)^G$. Consequently each simultaneous orbit of pairs is a graph. The indexing of a family of such graphs can be checked ground ordinals, since the group action permutes the entries inside each graph. For a target name its immediate subnames supply the family. The ranges cover the target, using the identity translate. Restrict and totalize with a single default in the nonempty target.

Let $L$ be the invariant set of all hereditary names of name rank below $\mu^+$, and let $X$ be the set of their values. The graph calculation proves $\mathsf{SVC}(X)$ independently of the name ranks of the targets. An internal serial relation on $Y$ and a map $\eta\times X\twoheadrightarrow Y$ give a pruned tree on $X$ by taking at each step the least ordinal coordinate allowing a successor. This leaves a set of possible second coordinates. The empty list is allowed, and each permitted list extends. A single branch supplies a chain.

Here is an explicit order of construction for the certificate.

1. Build the cumulative name sets up to $\mu^+$ by power sets of pairs and limits. Compute all translates and stabilizers there, and retain the hereditary members.
2. For an invariant pool $J$ use

   $$
      S(J)=\{s\in\mathcal P(J\times P):\mathrm{Stab}(s)\in\mathcal F\}.
   $$

   For any hereditary name $\xi$, the name of all pairs $(r,p)$ from this product with $p\Vdash r\in \xi$ witnesses the desired normalization. Its interpretation is the intersection with the collective value of $J$. Check both inclusions by the ordinary truth lemma.
3. Apply $S$ to names of finite lists of basis entries and to names of pairs of a natural number and a basis entry. This supplies the sets of internal tree and branch candidates. Testing each candidate uses only elements of those sets and the specified carriers. A branch is a graph of a total function from $\omega$ whose initial lists are in the tree.
4. From the empty pool iterate $S$ through the nonzero ordinal $\alpha$ selected by a stronger condition for the fixed rank assertion. At limits take unions. The collective values are precisely the internal cumulative ranks by induction. All finite tuple constructors, stabilizer computations and the atomic and subformula relations are now on sets.
5. Take a limit rank containing these tables, their operands, the original system and its recoding, and all cardinal comparisons through $\mu^+$. Products and function spaces involved in the checks have a fixed finite rank overhead on their inputs. A cumulative hierarchy to this bound can be supplied existentially, with the only unbounded clause

   $$
     \forall u\ \forall\xi<\theta\,
      (u\subseteq V_\xi\ \Longrightarrow\ u\in V_{\xi+1})
   $$

   at the included successors. The table clauses have bounded quantifiers. This gives an actual $\exists t\,\forall u\,\varphi(t,u)$ test with $\varphi$ bounded.

Two uses of the same calculation have different data. When changing the ground one protects the whole rank and recomputes the basis assertion there, including its application to newly available names. In the interpretation through a smaller transitive class it suffices to put $t$ in that class and restrict the universal argument $u$ to its elements. The latter use belongs to the coded-witness argument.

## F04–F07 · The heights used to recognize one rank

The starting system over $D$ lives in $D[G]$ with symmetric interpretation $N$. The basis gives a seed for $N$. The intermediate generation lemma gives $N=D(Z)$. Choose a nonempty $X=V_\xi^N$ containing both $Z$ and the seed with $\xi>\alpha+\omega$. A regular cardinal of $D$ sufficiently far above the order size retains its cofinality in $D[G]$ and hence in $N$. It serves as $\xi$. The measure used in the local power theorem can now be chosen in $D$ on some $\mu>\max(\xi+\omega,|P|^D)$. The lift to $D[G]$ still contains an old reservoir inside each large set, by partitioning $\mu$ according to fewer than $\mu$ Boolean membership values. The small rank of $X$ and inaccessibility in $D[G]$ give the noninjection test in $N$. Genericity for the old product over $D[G]$ entails genericity over $N$.

This gives $N\subseteq M=D(A)$ and $V_\alpha^M=V_\alpha^N$, with $A$ a set of streams. Take a new countably closed cover over $M$, generic also over the outer choice extension. The resulting choice universe $B=M[K]$ is intermediate between $D$ and a set-generic extension of $D$. It therefore has a presentation $D[b]$. Eventual GCH survives by the subset-name count. Where global GCH is requested the countable collapse at an inaccessible past the exceptions preserves the same ordinal streams and the homogeneous presentation over $M$.

Choose the bounds in the following order.

| Bound | Available data | Use |
| --- | --- | --- |
| $\eta$ in $B$ | The order giving $B=D[b]$, its filter, $A,K$ | Include them in the preserved rank. |
| The spectrum sites and their last cardinal $\rho$ | All pointed presentations of $\operatorname{TC}(\{A\})$ | One set of rows defined from $A$ and ordinals, acting above $V_\eta$. |
| $\chi>\eta+\omega$ in $B$ | All candidate orders and completions, normalized last-coordinate names, all Boolean assignments on those names | Compute the two genericity tests from a bounded rank. |
| $\theta$ in $D$ | Names covering $V_\chi^B$ and stages witnessing membership of the elements of $V_\alpha^M$ in $D(A)$ | One coded ground rank supports both evaluations. |
| Final protected height | The candidate filter carriers, all rows and all pairs of possible filters | Preserve success or failure of each test when coding the ground rank. |

For the fourth row take a set of names for the first purpose by iterating subsets of name-condition pairs. For the second purpose each element of the desired rank is obtained from $A$ and a ground rank. Collect the bounds in $B$ using ground definability. If $\theta$ bounds this set of ordinals then rank restriction inside $V_\theta^D$ recovers all smaller rank parameters. This gives $V_\alpha^M\subseteq L(V_\theta^D,A)$.

A pointed code $d\in D$ for $V_\theta^D$ is made ordinal definable by the final forcing. In the result $U$, the class $L(d,V_\eta^U)$ is included in $B$ by set-level absoluteness. Evaluation of the recovered names at $b$ gives every element of $V_\chi^B$. In particular a wellorder of $V_\eta^U$ belongs to this class, and a wellorder of the ordinal base is available as well. This establishes Choice there. For the final genericity test, if $h$ is the first filter and $T$ the whole set of normalized last-coordinate names, every subset $Z$ of the evaluated last order has preimage $\{t\in T:t_h\in Z\}$. Its Boolean table has domain $T$ and entries in the first algebra. The bound $\chi$ includes all these tables. Therefore even for an outer pair of filters the tests over the recovered class agree with those over $B$.

All successful rows have the same pointed collapse. This makes $A$ ordinal definable. Each individual member of the ground rank is identified by an ordinal position in the collapse of $d$. The final inclusions are

$$
 V_\alpha^M\ \subseteq\ L(V_\theta^D,A)\ \subseteq\ H^U\ \subseteq\ M .
$$

For the last inclusion translate each membership test back through the finite list of homogeneous forcings, using the uniform specifications from $A,d$ and ordinals. All ordinal streams of $U$ are already in $M$.


## F05–F06 · Site calculations

For $d\subseteq\delta$ place the first of $\delta$ inaccessible sites above $\delta$, the required closure bound, the rank to protect and its size. If $\delta=0$ there is no forcing. At a site $\kappa$ let $\nu=2^\kappa$, $\ell=\nu^+$. A partial function collapse with domains of size at most $\kappa$ from $\kappa^+$ to $\nu$ has at most

$$
       (\kappa^+\cdot\nu)^\kappa=\nu
$$

conditions. The generic union is onto, and closure and size give $2^\kappa=\kappa^+$ and $\ell=\kappa^{++}$ in the result. The old Cohen conditions for $\ell$ columns form the entire required order there. Regularity of $\ell$ bounds each range of length $\kappa$ below $\ell$, and $(\kappa^+)^\kappa=\kappa^+$ gives $\ell^\kappa=\ell$. The $\kappa^+$-chain condition and distinct columns give exactly $\ell$ subsets on the positive side. The collapse alone gives the other reading, including when $\nu=\kappa^+$ initially.

The GCH version uses the two orders for $\diamondsuit^*$ at $\kappa^{+++}$. In either product the number of sites is less than the first inaccessible, so the product of all factors strictly below an inaccessible $\gamma$ at or above it has size $<\gamma$. Apply distributivity of the remaining old product over this small order. At a single site one can first take that factor, then the smaller product. Continuum values at that site are preserved by the subset-name count. For the diamond readings apply invariance of both signs under smaller forcing. Cut at the next site to protect these readings from the tail. The same small-order calculation for the continuum values works after an additional forcing of size below the first site. Thus the pattern can be protected as one bounded piece of data through a later preparation and read after a small generic extension.

## F08–F10 · Exact recovery and the role of the first forcing

For $M=D(Y)$ inside a set extension of $D$, an internal partial map from $\mu^\omega$ onto $\operatorname{TC}(\{Y\})$ suffices. Use streams with separate initial tags for the domain, equality of images, membership of images and the distinguished fiber. Interleave coordinates for binary relations. In the generated model the quotient by equality collapses to the old transitive closure, with $Y$ recovered at the distinguished point. This yields $M=D(A)$ with $A$ a set of streams. Finite tuples from the transitive base give an SVC seed over the choice ground.

Under eventual GCH arrange the homogeneous choice cover $B$ with global GCH. It can include a further Cohen subset of $\omega_1$ by countable partial maps. Its conditions are absolute between $M$ and the cover because they can be coded by ordinal streams. This guarantees a proper extension of $D$. Use the atomless part of its Boolean presentation. Let the resulting order have ground size $m$ and put

$$
              \Delta=(m^+)^D,\qquad s=({}^{<\Delta}2)^D .
$$

A code $z$ for $(s,t)$, with $t$ a fixed parameter for ordinal definitions in $D$, belongs to $D$ and has some ordinal length. Use the diamond product for $z$ above both the length and $\Delta^+$. In its extension $B'$ choose $\eta$ so that $V_\eta$ contains the generators for $B'/D$, the pattern and all tests verifying the pattern. Require the first spectrum site to exceed $\Delta^+$ and the size of that rank. The spectrum preserves the code.

In the choice cover $B$, a descending sequence of at most $\Delta$ conditions in the two-step order has a bound. Bound the first coordinates. Below this bound the named second coordinates form a descending sequence, and the actual spectrum order has the required closure. Use a name for a lower bound there. A condition of the initial generic forces the chosen inequalities. Off that cone one can use a trivial tail. This keeps the original cardinal $m$ in the computation of $\Delta$. The initial order preserves $\Delta,\Delta^+$ by size and the tail adds no lists of length at most $\Delta$.

Ground recognition now defines $D$ in $U$ from $s$. The code supplies both $s$ and $t$ ordinal definably. This puts every member of $D$ in ordinary HOD by relativizing its definition over $D$. Also $B'=D(V_\eta^U)$, since $V_\eta^U$ is its protected rank and contains generators for the extension. Hence the two-filter test recognizes $A$ over a definable ground and gives $M\subseteq H^U$. Homogeneous descent over $M$ gives the reverse. The result is set generic both over $M$ and over $D$.

Two uses of fixed parameters are worth distinguishing. For an arbitrary set extension $D[G]$, a ground-defining parameter, the original definition parameter, the order and the generic packaged into one set allow the evaluation of every old name. Conversely choose in $D$ the order, a name for the upper parameter and an enumeration of the order. Each individual old set has a rank-definition code upstairs. A condition forces that unique definition of its check name, and the index of this condition is an ordinal. The forcing relation downstairs with the packaged data defines it. Thus the existence of one parameter transfers in both directions. For exact recovery the code for $s,t$ makes the relevant lower parameters themselves ordinal definable.

## F11–F16 · Inner models and the transfer cycle

In the specified symmetric system a condition first decides a particular rank witnessing the sentence. For a realization over the supplied ground use F07 directly. For a realization with $H$ a ground and global GCH, protect F03 before the two delayed class forcings. Over the new choice ground run F04 and the exact construction. In the other direction a symmetric ground $H=H^U$ of a choice universe admits a choice ground $D$ of $U$ contained in $H$. A common choice extension supplies SVC. Apply the generation and intermediate assertions over that same $D$. The symmetric truth lemma gives the desired single condition there. Transfer the unbounded large cardinals down from $U$ to $D$.

The ordinary HOD witness uses a construction that works in a choiceless $U$. Write $D=\mathrm{HOD}^U\subseteq K\subseteq U$, where $K$ has dependent choice. A set rank $X=V_\theta^K$ above the witnessing rank, with $\theta$ of uncountable cofinality in $K$, is closed under sequences of its members taken in $K$. Thus $D(X)$ has branches through all its nonempty pruned trees on $X$. Ground parameters are bounded and wellordered, and finite lists in $X$ are coded in $X$. This supplies the exact seed for the tree test.

To place $X$ in a set extension of $D$, enumerate a rank of $U$ containing $X$ by forcing with finite strings. Use codes for ordinal-definable elements of the regular open algebra. Maximal antichains in $D$ still have join one on decoding because any nonzero Boolean remainder is ordinal definable. The equality and membership table of the enumeration has coded Boolean values in $D$. Quotient and collapse recover the rank in the induced generic extension of $D$. This puts $D(X)$ in the scope of the generated intermediate-model theorem.

For the fixed-parameter case $U=\mathrm{HOD}^U_p$, a different order suffices. For an ordinal-set code $p\subseteq\lambda$ take codes for nonempty ordinal-definable subsets of $\mathcal P(\lambda)^U$. Each dense collection in $D$ decodes to a cover, since its complement would otherwise supply a condition. The filter of sets containing $p$ reads every set of ordinals by the codes of its membership tests. Choice and transitive collapse give $U=D[g]$. An enumeration of this forcing by $\mu$ in $D$ gives the bounded set $Y=(\mu^\omega)^U$ of possible index streams. For each ordinal stream choose indices of conditions deciding its entries. The original name and enumeration are ordinal definable in $U$. Every individual stream parameter therefore reduces to a member of $Y$ and ordinals. Bounded evaluation on a target in $H$ gives SVC with that seed. This makes $H=D(X)$ for sufficiently high $X=V_\theta^H$. The same individual reduction gives $H=\mathrm{HOD}^U_{D(Y)}$, hence symmetry in the specified extension.

For the cardinal assertion in $\mathrm{HOD}^H$, take a common extension $W=H[J]=D[L]$ with an ordinal-definable homogeneous collapse over $H$. Induction on rank using the forcing test gives $\mathrm{HOD}^W\subseteq\mathrm{HOD}^H$. The fixed-parameter property descends from $U$ to $D$ and ascends to $W$, so $W$ is generic over its ordinary HOD. Its intermediate choice model $\mathrm{HOD}^H$ is therefore a ground. The three applications of the cardinal transfer are down to $D$, up to $W$ and down to $\mathrm{HOD}^H$. The local $D(X)$ argument separately converts a witnessing rank in any model of the inner theory to the symmetric condition in its ordinary HOD.

