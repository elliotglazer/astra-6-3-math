# RD · Coded witnesses and the comparison

Independent mathematical review of the fixed text of *H.tex*. The review began on 24 December 2026 at 03:23:07 UTC. Line references below count from the first line of that file. The final entry gives the disposition and completion time.

| Evidence | SHA-256 |
| --- | --- |
| H.tex, 93,427 bytes, 2,001 lines | 05aba91984e7b27f727446f39e94e09af10c1f64934bf910e3131cf870dfb4e9 |
| H.tex, lines 1–1090 including line endings | a22a012da135029f341ddfe072beac338011411edbedc3f308ef42817c89d0c5 |
| H.tex, lines 1091–2001 including line endings | d06ba792b450840716a4e29b10aef214791cf94d4d4b1a7aa4ce008d9b6bf66c |
| Intro.tex | 5358ba874ed7a8428a1fa675c9929aa05de58937b15e6595ffda6363124ace3f |
| F.tex | 25b92266de2bfed43ba082306557a30d583eb11df756cc1307a21aafebac744d |
| G-main.tex | 4ce80568d8b5b42fd197a23bba929ebd4d09160aa7fccb6c0ed3a4d66d62a2a3 |
| Assembly.tex | b97b90494ee01331873912dab65349c826582d939d753273424a00ac6f699907 |

The principal scope is H lines 1–1090. I read the entire comparison, including its first uncountable stage, termination and inheritance arguments, to check the hypotheses actually used. Checks on the other four files are limited to their interfaces. The numbering RD01–RD17 below identifies the mathematical tests. Hashes identify their textual inputs. There is no numerical evidence for the theorem.

## RD01 · What the model theorem transports

*Hmodel, Htransfer, Hreversal, lines 1–80. Intro lines 65–107, 132–153, 155–195. F:bounded lines 101–108 and F:hod lines 693–703. Assembly lines 33–40.*

For either class hypothesis $J$, the input is a choice universe $U$ satisfying $J$, an ordinal set $q\subseteq\lambda$ and an arbitrary bound $\zeta$. The asserted transitive model contains $q$ and lies in $\mathrm{HOD}^U(q)$. Its set-height alternative must clear both $\lambda$ and $\zeta$ and be inaccessible in $U$. A construction at the alternative class height is interpreted instance by instance.

For $t\in D=\mathrm{HOD}^U$, the bijection from $\rho$ onto the transitive closure of $\{t\}$ exists in $D$. Its ordering can put $t$ at zero even in the singleton case. The pair code is absolute since the predecessors of a pair lie in the square of a bounded ordinal. Below an infinite cardinal all finite iterations stay below it, by the size of the predecessor sets, including finite predecessor sets at $\omega$. The bound can be increased to include $\rho$ and the codes. The relation is decoded on $\rho$ itself, which preserves a root with no incident edges. The definition of $q\in D$ can be substituted into each hereditary definition, giving $N\subseteq D$. Every internal subset of the field in $N$ has the well-foundedness test available in $D$. The two transitive collapses agree, so $t\in N$. The restriction of the universal quantifier to $N$ and bounded absoluteness suffice for the matrix of F:bounded.

For $A_1$, the ambient choice axiom supplies the countable list of rank-satisfaction codes for the entries of an ambient sequence in $H^U$. One stream encodes that list. Heredity for each entry supplies heredity for the graph, so a chain built outside for a serial relation in $H^U$ belongs to $H^U$. This verifies the $\mathrm{DC}$ assumption of F:hod. Its other inputs are $D\subseteq H^U$, the inner-model axioms from Intro, and the given witnessing rank of $H^U$. Thus the transferred witness is for the ground assertion $\Psi_\sigma$ for the fixed sentence. The receiver supplies $J$ in $A_2$ exactly as required. The consistency implication at class height uses finitely many relativized instances for any proposed contradiction.

## RD02 · Systems, ranks and the label

*Hsystem and Hbounded, lines 82–181. Used at lines 224–241, 415–441, 578–640 and 1281–1409.*

The finite domains are increasing tuples, including the empty tuple. A truth set for several terms is tested after projection from the increasing union of their seeds. Collection and choice on the set of successful tuples give the existential step of Łoś. Restricting values of possible predecessor terms to the transitive closure of the range with one default bounds the predecessor collection. A descending sequence would have simultaneous evaluations on all its adjacent tests, contradicting Foundation. Normality exhausts the predecessors of each singleton by smaller singletons, in their actual order. The identities below $c$ and the seed $c$ then give the critical point and its normal measure.

The terms with functions into $V_c$ give all and only the elements of the image of $V_c$. This yields the entire transitive rank of height $\gamma=i_F(c)$ and the ordinal $\gamma$ from a set relation. Since $c$ is inaccessible, the number of terms is at most $\tau\cdot 2^c=\tau$. The inaccessible $\gamma>\tau$ in the target puts its successor cardinal calculation for $\tau$ inside this rank. Every ordinal below $a(F)$ thus has a term, so $|a(F)|^B\le\tau$ and the upper inequality in (E2) is strict. An inaccessible rank above $\tau$ contains every candidate and the collapse calculation. Countable lists of individual seed tests have rank below $\tau$ by regularity. Critical subsets and functions suffice for normality and projection. This gives both directions of the claimed absoluteness.

## RD03 · Cutting back a witness and removing a family

*Hshort and Herase, lines 183–241. G-main lines 128–194.*

For an embedding with $j(c)>\tau$ and target containing $V_\tau$, the increasing enumeration of the coordinates of a countable family of tests has rank below $\tau$. Its countable order type and the pattern specifying the tuples are fixed by $j$. In the target the original enumeration satisfies the image tests with that pattern. Reflection gives one assignment to $c$ for the whole list. Evaluation at the seeds gives a factor $k$ whose range contains each ordinal below $\tau$. Induction fixes those ordinals. Inaccessibility of $\tau$ in the transitive inner models lets the domain model enumerate each nonempty rank below it using fewer than $\tau$ indices. Mapping the enumeration gives surjectivity on the corresponding target rank, and induction on ranks gives pointwise fixation. If $i_F(c)=\tau$ at an isolated target, measurability there would make the common $V_\tau$ contain unboundedly many inaccessibles, a contradiction.

This construction uses ordinal seeds. In the convention of G-main a restriction of the resulting map to a transitive rank of seeds strictly above a requested height and below its critical image yields the same lower rank and predicate trace, by the evaluation factor fixing that transitive set. Conversely the map of the set witness of G-main can be restricted to the ordinal seeds of Hshort. The use of cofinally many isolated targets leaves room for these strict bounds. At a Woodin cardinal the derived systems for those targets have rank below the cardinal.

For erasure the comparison is first with the *internal* target $M_F\subseteq B$. Each of its witnesses $G$ at the same support has all its critical tests and countable lists in the common $V_\tau$. Its small-term relation and collapse are the same in the two models, even if its critical point differs from that of $F$. Applying (E2) internally gives $a(G)<a(F)$. This removes a minimizing family exactly when the internal admissibility test implies the old one. RD07 checks that implication for the actual families.

## RD04 · The two Woodin tests

*Hwoodintest, lines 243–334. Consumed at lines 346–347, 1876–1886 and 1945–1998.*

In the predicate test a tagged singleton puts the critical point above a prescribed bound. A tagged graph forces closure below the critical point by using agreement on an offending old graph entry together with a critical image larger than its value. Agreement at the entry for $c$ itself gives $j(f)(c)=f(c)$ with a witness covering the needed rank.

For the converse, constant functions force unbounded measurable critical points. A cofinal sequence indexed by $\alpha<\delta$ contradicts closure for the function having value $\alpha$ at zero and the sequence at successors. Thus $\delta$ is inaccessible and the isolated targets are cofinal. If predicate strength fails at every $c$, the first failed isolated target $s(c)$ and the next inaccessible $f(c)$ are set computations. The closure assumption transports to $j(f)''j(\kappa)\subseteq j(\kappa)$, giving
\[
 \kappa<\tau=j(s)(\kappa)<\rho=j(f)(\kappa)<j(\kappa).
\]
Agreement on $V_\rho$ transfers isolation of $\tau$. Inaccessibility of $\rho$ in the target suffices for $\tau+\omega<\rho$. The restriction $F$ below $\tau$ lies there, with the same tests and small-term collapse. Using $j(T)\cap V_\kappa=T\cap V_\kappa$ for those terms gives the internal image of $j(T)$ the very trace of $i_F(T)$ below $\tau$. The factor identifies this trace with $j(T)$ there. This contradicts the transported first failure. The entire predicate $T$ can be outside $V_\delta$.

## RD05 · Bounded definitions and the initial comparison

*Hrecords, Hlocality, Hunanimity and Hmove, lines 336–535.*

For strong cardinals the choice of the least inaccessible height above $v$ with a rank satisfying $\mathrm{CS}$, when it exists, transfers the absence of such a smaller rank above $v$ into $B$. In the other case the absence holds in $U$ by the same test. For Woodin cardinals $B=U$. Both have a measurable below $v$ for the later hull calculation, and unbounded measurables above. The cutoff also places $q$ below the fixed part of every comparison map.

The construction of $L_\beta$ precedes the record at $\beta$, since a query over a level uses a strictly smaller position. Each (E4) test at $d<\beta$ reads activity strictly below $d$. Thus (E5), including its endpoint $d=c$, can use $L_\beta$ without recursion at its own position. Failure is a property of the quadruple and the indicated earlier records. The larger rank verifies all of them by Hbounded. An earlier position below a marker has both supports and spare inaccessible ranks below that marker. At an unmarked position a missing first witness suffices. This also proves locality at the eventual Woodin cut.

The two copies come from the same countable collapse with a measurable cutoff above the disputed levels of appearance. The cutoffs and wellorders are elements carried by the maps. A carried wellorder is externally well-founded via its internal ordinal isomorphism. The comparison checks all cross-pairs on common arguments, including inputs appearing arbitrarily late in the hierarchy. At an agreed earlier position, nonempty retained families then give identical predicate values on all common tests. At a common marker the restrictions of data in $L_\beta$ used for (E4) belong there by bounded definitions at a later level still below the limit $\beta$. Induction on the levels through $L_\beta$ therefore gives agreement of permission even when the two roots differ.

## RD06 · Jumps and chronological agreement

*Hpreserve, lines 537–612 and 634–656. Also used in Hcopy at lines 1281–1289 and 1383–1425.*

The predecessor in (E7) is the first crossed position with *strict* inequality. Equality of the new critical point to an earlier position skips that index. For $j<i$ chosen by (E7), $c_i<p_j$ implies $c_i+\omega<\tau_j$. Persistence of the earlier rank gives the full critical functions and truth sets in common between exit and predecessor. The internal calculation at the exit and the mixed ultrapower consequently have identical small-term collapses. In particular
\[
 i_{j,i+1}(c_i)=\gamma,\qquad
 V_\gamma^{M_{i+1}}=V_\gamma^{\operatorname{Ult}(M_i,E_i)},\qquad
 \gamma>\tau_i.
\]
The new cutoff is above $\gamma$ because the predecessor cutoff exceeded $c_i$. This remains valid if the exit position exceeds that predecessor cutoff. Inaccessibility of $\gamma$ in these calculations lets the successor read the target's bounded tests at $\tau_i$. This argument avoids any need for the mixed successor to be a subclass of the exit.

A distinct later marked position on a given side exceeds the previous *used* support, since the next marker is a limit of inaccessibles and the previous first support, or both supports after a key move, still have their defining properties. Given any such old support and a limit with cofinally many moves, choose a branch successor with position strictly larger. Subsequent branch edges have critical point at least that position by (E7). The old support and the ranks below it are then fixed pointwise, using enumerations of length below the critical point. Every member of the corresponding limit rank has a representative in that rank at a late node. This proves agreement in both directions. A side stationary at a settled position uses its next move above the position for the same calculation, or keeps the last model. Thus chronological agreement also holds when a later branch jumps over intermediate moves.

## RD07 · Changes at a repeated position

*Hpreserve, lines 604–640. Consumed at lines 763–769, 980–1007, 1406–1410 and 1630–1646.*

A marker move uses the first support. Internal absence from Herase transfers to the mixed successor by the common rank at $\gamma$. A key move uses the second support and preserves the marker. The earlier-level and activity tests for permission are unchanged. Each new candidate belongs to the common rank at $\gamma$ and hence is available in the internal target. RD03 restores it to the exit with its label unchanged. Conditions (E3) use the joint seed for $c,t$, with duplicates merged, and singleton tests below $\eta$. These tests use identical critical subsets. Hence the candidate belonged to the same key in the exit. The chosen key becomes empty and other candidate families can shrink, even though their minima may change.

A repetition can only be a key move at the same second support $\tau$. On that side each such move decreases the ordinal computing the successor cardinal of $\tau$ to the new $a(E_i)$. Infinite repetition would give an infinite descending sequence on at least one of the two sides. A one-sided marker removal, or the simultaneous removal allowed at a restart, leaves both unmarked. These facts justify rescanning at the same position and the strict cofinal approach to a limit used in RD10.

## RD08 · Published countable tree input

*HMS, lines 658–707. Used at lines 715–753 and 1438–1506.*

I checked the published text of D. A. Martin and J. R. Steel, [*Iteration trees*](https://doi.org/10.1090/S0894-0347-1994-1224594-7), *Journal of the American Mathematical Society* **7** (1), January 1994, 1–73. The version read was the [page-labelled transcription of the journal article](https://www.academia.edu/88536074/Iteration_trees), including its journal heading, pp. 6–11 and 26–29. The direct publisher page images were inaccessible. The transcription has OCR defects. The critical strict inequality is readable in Theorem 4.3 and is repeated in the proof on p. 29. I also checked the countable statement against [Martin, *Determinacy of Infinitely Long Games*, Exercise 7.4.4, pp. 407–408](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=408) as corroboration. The journal article supplies the theorem. I found no applicable published correction to the statement.

The convention check is as follows.

* On pp. 6–8, passing between finite subsets and their increasing enumerations preserves the four extender requirements. Hsystem supplies complete ultrafilters and projections. A term below a specified coordinate is equal on a large set to a lower singleton, giving the coordinated projection after adjoining its seed. The simultaneous assignment goes into the critical point and is order preserving. Strength is the rank containment bound calculated in the exit. Definition 1.0 also agrees with the function test in RD04.
* Definitions 1.1–1.4 on pp. 8–9 use a transitive model with a distinguished ordinal. Full ZFC supplies separation, collection for formulas using power set, and collection on the distinguished rank. Agreement through $\xi$ uses equality of the ranks of height $\xi$. The tree on actual moves has root zero, predecessors wellordered in increasing index order, successor nodes exactly at successor indices, and cofinal predecessors at limits. The extenders belong to the carried distinguished ranks. The exit and predecessor agree on $V_{\operatorname{crit}(E)+1}$. The edge maps are canonical full ultrapower maps and limit maps are from the direct limits.
* Definition 1.6 takes the minimum of exit strengths on $[j,i)$. Definition 1.8 on p. 10 adds two to the supremum of all later critical points crossing a fixed exit, with empty supremum zero. The hypothesis of Theorem 4.3 is this plus-two condition. The additional normality convention of Definition 1.9 is unnecessary.
* The convention on p. 11 uses downward closed chains with no last member. The maximality test excludes the strict predecessor set of **every** node, including a terminal limit node. Definitions 4.1–4.2 on p. 26 require an elementary map into the same target rank with the specified root composite. For a jumping successor the composite uses the branch to its predecessor followed by the new edge.
* Theorem 4.3 on p. 27 applies to a countable tree on a countable premouse with an elementary root map into an actual rank carrying the distinguished ordinal. It excludes maximal noncofinal branches realizable over that root map. Part (a) gives a realizable cofinal branch at limit length. Part (b) uses a strictly earlier predecessor and $\operatorname{crit}(E)+1<\rho^T(j,i)$. The statement in H restricts the latter application to the current exit. These are the journal bounds and branch convention used for both applications below.

## RD09 · Applying the countable theorem

*Hstep, lines 709–754. Hhistory, lines 1438–1506. See RD14 for construction of the second target.*

In the first application the countable transitive root maps into $(V_\Omega^B,\in,\theta)$. The measurable cutoff lies below $\theta$ and gives room for both supports and the extender in the carried rank. Every edge crossing exit $k$ has critical point strictly below $p_k$ by the strict predecessor rule and nondecreasing positions. Thus the supremum plus two is at most $p_k+2<\tau_k$, including repetitions. At a strict jump to $j$ the inequality $c_i+1<\tau_j\le\rho^T(j,i)$ follows from the same bound and monotonicity of the supports on the side.

A current-node move has a separate realization. For a realization $\sigma$ of the exit, the countable list of image positive tests, including full-domain tests covering all seeds, belongs to the true inaccessible target rank by regularity. One simultaneous assignment evaluates every term there, using complements for negative tests. Łoś gives elementarity and evaluation on constants gives the required composite. This also handles boundary erasures.

Any maximal noncofinal realized branch would give a different realizable choice at its earlier limit supremum. The chosen predecessor set there fails the maximality test. Hence the theorem applies through the first competition, including the response at that limit. The next portion begins at fresh roots with commuting realizations. In the second application all countability and target-rank requirements are internal to $K[g]$, with target $(V_{\bar\Delta}^{K[g]},\in,\bar\Omega)$. Copying preserves the crossing and strict jump bounds. A competitor there would restrict to one at a prior source limit by RD14. Neither application of the theorem requires a result at uncountable length.

## RD10 · Alternating exits and the omitted intervals

*Hsplit, lines 758–820.*

At a limit with two distinct cofinal well-founded branches the supremum $d$ of positions also bounds all used supports, strictly on each individual exit. Conversely the supports dominate their positions. Branch successor cutoffs and monotonicity of ordinal images put $d$ in both models. RD06 gives a common $Z=V_d$. A function on $d$ used in (E9) need only belong to both models.

A branch is closed below its supremum. Its first node above a missed limit point would be a successor with a predecessor bounding the earlier nodes, or a limit with predecessors arbitrarily far above the missed point, both impossible. Alternating first later nodes after a split therefore gives successors and must be cofinal, since a bounded supremum would be shared. Each next edge crosses the preceding exit, and the edge two later has predecessor at or beyond the earlier successor. Rule (E7) gives $c_{n+1}<p_n\le c_{n+2}$. Omitting the first auxiliary node gives $c_n<c_{n+1}$ as well. The inequality allowing equality at $c_{n+2}$ suffices. All these are key moves with cofinally many retained markers in the common rank.

For a common $w:d\to d$ choose representatives on both branches. The predecessors of the selected edges go arbitrarily far up the respective branches. The composite from the predecessor of edge $m$ fixes ordinals below $c_m$ and omits $[c_m,p_m)$ on ordinals, since the first step moves $c_m$ past $p_m$ and later steps have critical point at least $p_m$. Once both representatives are available, $w(\xi)$ for $\xi<c_n$ is in the range of each such map for $m\ge n$, by evaluation at the fixed $\xi$. The omitted intervals cover $[c_n,d)$, proving the eventual closure for all those arguments simultaneously.

## RD11 · Consequences of a split in the two constructions

*Hstrongbranch and Hcommonpass, lines 822–926.*

In the strong case the set $S$ of critical cardinals with witnesses at all isolated targets below $d$ is computed identically in the two models. Cofinal markers leave an inaccessible verification rank above each such target and below $d$. If $S$ is bounded, the function of first failed targets with zero default is common. Closure at $c_{n+1}$ gives
\[
 c_n<w(c_n)<c_{n+1}<p_n
\]
for large $n$. The exit at $e_n$ shortens to this isolated target. The witness and its verification below $p_n$ belong to the common rank, contradicting failure. For unbounded $S$, closure under the next-member function makes a late $c_n$ an inaccessible limit of $S$. Members of $S$ below $c_n$ are measurable by their first witnesses. Every requested strength below $c_n$ can therefore be reached at an isolated target below $c_n$ and verified there by Hbounded. This yields $V_{c_n}\models\mathrm{CS}$ contrary to the absence transferred from the true root. This argument rules out competing well-founded branches in the strong case.

In the Woodin case fix a quadruple in both models. The next critical point $\mu=c_{n+1}$ is marked by shortening its own exit witness. The current marker $p_n$ remains measurable and exceeds $\mu$, so both supports for $\mu$ lie below $p_n$. Closure of $c_n$ and $\mu$ under $f,g$ gives the required input bounds. A representative of $f$ in the predecessor has domain at least $c_n$, and closure, fixation and injectivity identify its restriction with $f\upharpoonright c_n$. The corresponding set trace is $P\cap c_n$. The first edge moves $c_n$ above $p_n$ and the tail fixes $c_n,t=f(c_n)$ and each ordinal below $\eta=g(c_n)$. Hence (E10) holds at the first edge. Critical-rank agreement makes this the same as the internal test in the exit.

It remains to check permission at the *smaller* position $\mu$. The function of first failure levels below $d$, with zero default, is common since the earlier levels and activity tests are shared. Permission at $p_n$ gave a failure at each $\xi\in[c_n,\mu)$ in $L_{p_n}$. These are genuine entries for that function. Its closure at $\mu$ brings all the failures into $L_\mu$, including the one at $\xi=c_n$. The shortened witness at $\tau_1(\mu)$ retains (E10) and proves activity for (E4). Passage requires existence of a candidate. No assertion that the restriction is still minimizing is needed.

## RD12 · The comparison induction, erasures and restarts

*Hcomparison, lines 928–1089. Completion at lines 1679–1702.*

The lower bound $a_0$ is unmarked. At the initial value $v_*$ the bound on critical points is built into the definitions. Above $v_*$, (E5) applied at $d=a_0$ excludes every key critical point $\le a_0$ under the second starting condition. This excludes equality as well. Elementarity then preserves that condition, and lower record agreement persists by RD06. The induction parameter is the maximum of the true images of the two cutoffs in the same target rank.

When one side has a competition, its cofinal moves make $d$ a strict upper bound on earlier positions on both sides. All proposed cutoffs are at least $d$, including an eventually stationary one because every scan was below it. At equality, each position below $d$ has already been below a later discrepancy. Full cross-pair agreement there persists under later moves. This justifies the stop and equality through $L_d$.

If all proposed cutoffs exceed $d$, the erasure at $d$ is a current-node move even when both sides erase. It preserves the earlier records and removes its marker. In a model making this move the new collection of subsets of $d$ is contained in the old one by internality. Each old subset is recovered as $i(x)\cap d$, and restricting the image graph to $d\times d$ recovers each old function on $d$ into $d$. This is preservation in each model separately. There is no need to equate the two collections.

Suppose both competing responses on side $r$ fail (E11) after this operation. Their least offending markers $\beta_s$ are measurable and give the second starting condition with lower bound $d$. Both responses map the carried parent cutoff to the *same* true ordinal $\pi_r(b_r)$ by root commutation. Their new cutoffs have strictly smaller images. This proves strict descent even when the competing side had the larger original image. At the subsidiary stop, the level at the smaller final cutoff still contains a failure at $d$ by elementarity. The level and the earlier passage tests are common. Subsidiary critical points exceed $d$ and are inaccessible in their predecessors, hence exceed $d+\omega$. RD06 and the direct-limit representative argument preserve both models' data on $d$ and fix them. The common failure is thus present in the original competing responses, contradicting RD11.

One response satisfying (E11) suffices. A first opposite key move with critical point at most $d$ requires a failure at $d$ at a common marker above $d$. Agreement through the corresponding level and on earlier tests would put that same failure on the selected side. Thus all future moves on both sides have critical point above $d$. Rule (E7) makes the new roots compulsory. At a countable accumulation of restarts the roots form a cofinal chain on a moving side and their coherent realizations define the limit realization on representatives. A side with bounded moves retains its last node. With no marker to erase the next ordinary successor takes place directly, preserving the absence of idle stages.

## RD13 · Why a countable-history test is available

*Hlast and Hclub, lines 1091–1245.*

Put $\Gamma=\omega_1^B$. Unboundedly many moves on each side are necessary because a stationary cutoff would give a countable bound on positions, each repeated only finitely often. Regularity places any descending sequence in a cofinal branch limit, together with its countably many membership witnesses, at a single stage. Thus finding the branch suffices. If restarts are unbounded, RD12 gives it. Otherwise take the last portion, starting at the bounded accumulation when there is no last restart. On this portion every actual limit choice is unique among realizable responses over the fixed root. Different maps realizing the same branch cause no difficulty.

For the remaining case the normal measure below $v$ provides a common homogeneous set for all formulas by induction on tuple length, diagonal intersection over initial tuples and countable intersection over formulas. The Skolem language can name the two full root maps. For a term whose ordinal value lies below the first point of a final block, normality makes its value constant on measure many successive-block choices with the earlier points fixed. Indiscernibility transfers equality to arbitrary separated blocks. A later block handles overlapping ones. Hence for $\xi<\Gamma$ only countably many values occur below $d_\xi$ in the hull, since only finitely many earlier indices, the term and the pattern remain. At limit indices the final block can begin at a smaller point above all the earlier arguments. With no final block the bound itself can be moved down. This proves continuity including $e_\Gamma=\Gamma$. The collapsed club consists of $K$-inaccessibles indiscernible for the named data.

The countable transitive starting models are fixed by the collapse, whereas the target parameters and maps may change. In particular $\bar v>\Gamma$. For every $y<\Gamma$, the family in $K$ of dense subsets of the enumeration forcing for $y+1$ has size in $K$ below a later club point. That ordinal is countable in $B$, so a generic in $B$ through any condition exists. Both relevant higher inaccessibles in $K$ survive this forcing, by the possible ordinal values at each argument of a short name and the bounded families of names for the successive ranks. The resulting upper realization target in $K[g]$ is the actual rank $W^*=V_{\bar\Delta}^{K[g]}$. Its named element $W=V_{\bar\Omega}^K$ is the ground set needed for the source realizations.

## RD14 · The copy, including the endpoint of its support

*Hcopy, lines 1247–1426. Hhistory, lines 1438–1462.*

The countable hull defining $t:Y\to W^*$ includes every member of each root image. Relativizing to the named ground gives the two elementary factorizations through $S$. In $Y$ the height $\nu$ of $S$ is inaccessible, $S[k]=V_\nu^Y$, and the forcing, filter and common base stay below the copied critical points. These statements are about sets and their images.

At a copied exit, the internal ultrapower of $S_i$ by $F$ has the same forcing and every condition is fixed. Its subclass relation to $S_i$ gives genericity over that target. The lift interprets the image names at the same $k$. The test for $X$ on a seed $a$ is that some ground row $T_r$ for $r\in k$ belongs to $F_a$. Ground sets of tables for all finite arities allow this definition inside $S_i[k]$. Evaluation of functions of the form $u\mapsto f(u)^k$ reaches every interpretation of a name $[a,f]_F$ in the lifted target, so its critical image remains strictly above the support. Bounded agreement and Hbounded verify the extender in $Y_i$. When the predecessor differs, the common ground $V_{c+\omega}$ contains the bounded name families and the tables for subsets of the forced $V_c$. Thus the two upper models agree on $V_{c+1}$, as required in RD08.

The identification of $h(S_j)$ with the ground ultrapower needs surjectivity. A representative function into the ground has rank below $\nu_j$ by regularity, hence belongs to $S_j[k]$. For each argument choose a condition in $k$ deciding the value to be an old element. The graph of this choice lies in the common $V_{c+1}$ since each entry has rank below $c$. Completeness and $|P|<c$ give a single condition on a large set. Its ground row is an equivalent old term. This proof allows the values of the representative to have high rank in the ground.

For the mixed copy use $\sigma_i$ on the seed and $\sigma_j$ on the function. Truth sets in the predecessor lie in the critical rank where those maps agree. The result is elementary, commutes on constants and embeds the source successor into the well-founded upper model. On small terms the copied evaluation agrees with the internal calculation in the exit. Crucially $\gamma=i_{E_i}(c_i)>\tau_i$, so the ordinal $\tau_i$ itself has such a term, although it is outside the seed domain. This gives exact endpoint agreement, also for repeated supports, without assuming continuity of the copy there. Limit agreement follows by choosing an edge strictly above the old support and using representatives as in RD06.

On an upper branch realized over $t$, the realizing map carries the image of $S$ to $W$. Restriction to this carried set is elementary by relativization. Composition with the branch copy and then the uncollapse on $W$ realizes the corresponding source branch over its fixed $\pi_s$. This argument applies to any proposed alternative branch on the same indices. It is the implication required for the maximal-branch test in the second application of RD09.

## RD15 · Obtaining the cofinal branches

*Hhistory and completion of Hlast, lines 1464–1552.*

The joint recursion in $K[g]$ is on countable histories there. It allows a formal stop and uses a set bound for auxiliary choices. In $B$ one checks inductively that source choices up to a proposed stop agree with the actual comparison. Any earlier maximal noncofinal realized upper branch would give a competing prior source choice by RD14. Thus inside $K[g]$ the countable theorem supplies each required strict jump or limit, with current-node moves covered separately. Deterministic successor tests are absolute on the transitive source sets. This proves existence, and root commutation plus uniqueness of realizable source responses identifies every history carrying the positive realizations.

For the color of $u<z<y$ one asks about a predecessor in $(u,z)$ of the node $m_s(y)$ reached at comparison stage $y$. The collapse counts **comparison stages**, so the history need only run through $y$ even if a side is stationary for long intervals. Every condition has a generic through it in $B$. Consequently a top-forcing test in $K$ with the named data gives the correct color for every triple. Indiscernibility makes the color constant on the club. At a limit closure point of the actual move enumeration, $m_s(y)=y$. With $y$ also a limit point of the club, a predecessor above a chosen earlier club point and another club point above that predecessor show the color is true. Varying the lower argument cofinally and using branch closure gives a common club chain on the two trees. RD13 then gives well-founded limits. This argument uses only countable applications of RD08.

## RD16 · Termination and recovery of unanimous answers

*Htermination and completion of Hunanimity, lines 1556–1702.*

In one countable hull of the whole comparison let $u=X\cap\Gamma$. Closure under both stage enumerations gives node $u$ on each side at stage $u$. Earlier positions are cofinal in $u$, and the final branches contain $u$ by closure. Each element of either final model in the hull has a representative in the hull below $u$. Conversely the earlier countable models are pointwise in the hull and the maps carry all those representatives into it. Equality and membership are decided by the direct system. Thus the two maps from node $u$ are restrictions of the same uncollapse $\pi$. Both send $u$ to $\Gamma$ and fix smaller ordinals. The first edge on each final branch out of $u$ must have critical point $u$, since its own critical point moves and later critical points are at least its position.

An exceptional erasure of critical point $u$ could occur only at stage $u$. Bounded competition stages have a bound below $u$ by elementarity. Unbounded competition stages accumulate at $u$ and give a forced chain of restart roots cofinal in each side's indices below $u$, leaving a unique response there. This excludes the exceptional case.

For simultaneous first edges, the disputed test set belongs to both predecessors and the seed is fixed by both remaining tails. The tests give contradictory membership answers in the single $\pi(z)$. For different stages, an earlier marker at $u$ would be absent on the opposite side, yet its later key witness shortens to give that marker. If the earlier edge used a key at $\beta>u$, the opposite side either lacked candidates or erased them by moving at that key, even if the move is off its final branch. Chronological preservation gives continued absence. At the same time the marker and, for Woodin records, permission remain.

For a Woodin key, $h,x$ are in both models at node $u$ by the first used support above $u+\omega$ on the later side and agreement with the earlier predecessor. The possibly higher $y$ persists from the earlier stage into the later exit. Both tail composites give the same $\pi(h)(u)$ and $\pi(x)\cap\eta$. Fixation below the respective positions and the critical-rank calculation recover precisely (E3) in the later exit. In either construction the later witness itself at equality of positions, or its restriction to the earlier second support at a larger position, is a candidate for the erased key. This contradiction covers both classes.

At termination use the dispute transported to the side with smaller cutoff. Membership of its inputs in common levels makes them available on the other side. One retained witness there has to agree with both opposite answers on the first side. This proves (E6), including for late inputs, and completes the induction of RD12.

## RD17 · Inheritance and the advertised heights

*Hhierarchy, Htrace, Hstrong, Hwoodin and completion of Hmodel, lines 1704–2001.*

Reflection for a finite subformula list uses background bounds on the least stages of witnesses, iterated through $\omega$. Together with the bounded appearance stages for all internal subsets, this gives the expanded separation and replacement schemes and Power Set. Predicate traces on sets allow internal recovery and wellordering of the levels. The ordinal indices in those wellorders and transitivity give the required hereditary definability. At a set cut all these arguments take place in the indicated inaccessible rank, where the earlier levels agree by Hlocality.

The trace system is collected on the internal power sets by the expanded axioms. RD16 makes each component the trace of any one retained candidate, including on late subsets. For a countable list of internal tests the finite assignment tree belongs to the model. Its nodes include the level number to handle repetitions. A branch in the background rules out any decreasing ordinal ranking in the model. Internal choice therefore yields an internal branch, as needed for simultaneous completeness.

In the strong case take a marker $\beta$ above an appearance stage of $V_\tau^N$ for the requested isolated target in $N$. The candidate comes from the background strong cardinal. The hierarchy recomputed in its ultrapower uses the same fixed parameters and agrees through $L_\beta$, so contains the required rank. The factor out of the internal trace ultrapower fixes all ordinals below $\beta$ and then the common rank there by the enumeration argument of RD03. This gives rank coverage and strict movement past $\tau$, allowing shortening inside $N$ even if isolation was specified only in $N$.

In the Woodin case passage with empty set and zero functions gives unbounded markers below $d$, and closure with a lower bound equal to the domain length of a putative short cofinal sequence rules out singularity. For a first failed target $t=f(c)$, the bound $g(c)$ covers the tagged membership relation, the predicate entries and the exact endpoint $(t,\nu(t))$ of the rank enumeration. The singleton tests on $P\cap c$ give agreement of $i(P)$ up to this bound. The endpoint makes both initial enumerated ranges transitive. The identical coded membership relation then gives the same collapse on $\nu(t)$ and the predicate tag gives the required trace. Shortening at the isolated $t$ contradicts failure. This uses only the internal trace system, which has rank below $d$.

If $D_\delta$ is unbounded, the cut at the specified background Woodin $\delta$ is an inaccessible height in $U$ and yields unbounded internal Woodins. Otherwise the bounded $D_\delta$ leaves room for a critical point above it for each quadruple from the full hierarchy. The next-club-point graph gives stationarity of markers. Closure under first failure indices yields permission at a marker $\beta$ above $c,f(c),g(c)$. The required tagged data at lines 1986–1989 are the entry for $f(c)$ and set tests below $g(c)$, all bounded in rank below $\delta$. The predicate itself may have rank $\delta$. A witness reaching past these entries and the second support restricts to a candidate, giving passage for the original quadruple. This covers later appearing quadruples. Thus the full-height case has unbounded Woodins as well. For strong cardinals the initial choice of $B$ supplies the two height alternatives. In both constructions the lower bound $v$ ensures the strict height requirements of RD01.

## Disposition

Review completed 2026-12-24 03:35:34 UTC. I found no unresolved mathematical objection in RD01–RD17 for the identified text. The published countable theorem and its conventions match both applications. The source limitation is the use of the journal transcription identified in RD08. I found no ambiguity affecting these applications after checking the relevant definitions, theorem and proof passages. This is an independent mathematical review of the specified text and interfaces. It supplies no separate verdict on the other modules or the complete release.
