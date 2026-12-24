# PC. Simultaneous measurability through the diagonal derivative

**Conclusion.** I found no unresolved objection to ChML:compare or the two set model conclusions of ChML:main. The proof uses unboundedness at a uniform family of definable classes, the regressive labeling on one set of ordinals and the agreement of bounded derivative calculations. It does not need a single model realizing all possible measurable cardinals.

## PC1. Scope

I checked §37, including the changes to the spacing hypothesis in §5 and the use of §36 with set parameters. I wrote Diagram and have also checked its application to the lower bound in §36. This reading uses the results on finite diagrams, tail measures, records and wellfounded iterations as stated. I check their hypotheses and the arguments that change or combine them here. The upper bound from ChStart and ChEnd has a different premise and is not required in §37. I use the definition of $R_\sigma$ in Intro, with the rank taken in the universe asserting it.

The texts used have the following SHA-256 digests.

```
d34eb454cca8787d7df4b1a41821068a2cde8679976f2b92e740ebd367cbeade  ChEnd.tex
5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97  ChStart.tex
92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9  Chang.tex
90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a  D.tex
95e50d269ca245bd3e88a42c435fe75b5d20c011381c2cbda98f34911119acdd  Diagram.tex
f72a02151288ad4b65ba2e2fcdad446c6d162569e080b06debb9ce6f369a1695  Intro.tex
7f4f335be20c552615788ac75cdc762799d1477fe9b5c48f2210d100255e8ccc  Limits.tex
11566dfb77cb460d7f219a5cec72b2063b9a56f46ca63850e6c252f3776f8b84  Lower.tex
```

## PC2. Obtaining points of the definable classes

Fix $U\models\mathsf{ZF}+\mathsf{DC}+R_{\sigma_{\rm diag}}$ and let $C=C^U$, $B=\operatorname{HOD}^C$. ChLow:measure and ChLow:limits use the diagram in $U$. The guard at $V_\eta^U$ suffices because the rank contains every function from $\omega$ into a given set there by the finite rank margin. L:bounded needs dependent choice to obtain a descent in a set quotient with no minimal element in some nonempty subset. Countable choice supplies representatives and, together with Collection, the names for any given sequence in L:closure. The history test of L:formula supplies actual stage histories, with a satisfaction table at every index. In particular ChLow:stages has the free history test and exact pairing matrix it uses. K:stages gives the inner model $C$ by finite formula reflection using bounds on first appearances. Thus $C$ has all the streams of $U$ and satisfies $\mathsf{ZF}$, sufficient for D:parameter inside $C$.

Write $T=T^B$. To test Limits lines 79–87 let $\chi(\xi,b)$ be one fixed formula and $b\in B$. Suppose

$$
           Y=\{\xi\in\operatorname{Ord}:B\models\chi(\xi,b)\}
$$

is unbounded in $B$. In $U$ this is a definable class by relativization, and it is unbounded since $B$ contains every ordinal. Take a successor index $a_0$ with $h_{a_0}$ above any given bound. Given $a_i$, take the first member of $Y$ strictly above $h_{a_i}$, then the first successor $a_{i+1}$ whose projection is strictly larger still and whose interval after $a_i$ is at least as long as the preceding interval. At the first step require just strict increase. The projections are unbounded, and one can make the interval long enough by taking the next index past $a_i$ plus the required length. These least choices give an $\omega$-sequence in $U$. This checks the nondecreasing length condition of ChLow:finite even if the members of $Y$ are very far apart.

For $\lambda=\sup_i h_{a_i}$, the tail measure of ChLow:measure makes $\lambda$ measurable in $\operatorname{HOD}^C(r)$ for the associated set $r$ of eventually equal streams. By D:parameter that model is a set forcing extension of $B$, giving $\lambda\in T$. The parameter $r$ and forcing may change at each application. The class $T$ is fixed by the forcing definition in the same $B$ throughout.

For each $\nu<\lambda$, some $Y$-member above $\nu$ is strictly below $\lambda$. It is an ordinal of $B$ and satisfies the specified relativization. Thus $B$ sees that $\lambda$ is a limit point of its class. This works even if $\lambda$ is regular in $B$ and has countable cofinality in $U$. If $B$ sees $Y$ closed under nonzero ordinal limit points, it sees $\lambda\in Y$. The proof works uniformly in $b$ for this one formula. It does not quantify over truth for arbitrary formulas over $B$.

## PC3. Uniformity and the diagonal closure step

For a fixed definition of $X$, in the model computing $X$ form $A=X\cap(\delta+1)$ by Separation and recursively compute the decreasing sequence through $\alpha$ on subsets of $A$. To compute a successor at a point $\xi\le\delta$ one needs just the previous set through $\xi$. At a limit the intersection commutes with restriction. Induction therefore proves compatibility at both coordinates when increasing the bound and the length. This gives one formula $D_X(\alpha,\delta)$ for $\delta\in X_\alpha$. In particular this works for arbitrary ordinal indices, and for $X_*$ by placing $\delta$ in both coordinates. The definition uses set recursion for each pair of ordinals.

To check Limits lines 89–112 it suffices to apply PC2 to the following definable families in $B$. For an ordinal parameter $\alpha$ for which all $T_i$ with $i<\alpha$ are unbounded, let $F(i,\nu)$ be the least member of $T_i$ strictly above $\nu$ for $i<\alpha$. Use $D_T$ in this definition. Let $Y_\alpha$ consist of the limit ordinals $\delta>\alpha$ satisfying

$$
          (\forall i<\alpha)(\forall\nu<\delta)\ F(i,\nu)<\delta .
$$

These classes are given by one formula with parameter $\alpha$. In $B$ one obtains a member above each bound by starting above $\alpha$ and that bound, increasing past all values on the current square with $i<\alpha$, and taking the supremum after $\omega$ steps. Replacement bounds the values on each square. Each pair of arguments is covered at a finite stage. At a limit point of $Y_\alpha$, each pair is covered at a smaller member, proving closure.

If $\alpha$ were least with $T_\alpha$ bounded, PC2 would give arbitrarily large $\delta\in T\cap Y_\alpha$. Starting with $\delta\in T$, induction gives $\delta\in T_\beta$ through $\beta=\alpha$. At each successor the closure condition supplies unboundedly many preceding-stage members below $\delta$. The intersection rule handles limit failures, including limits of large cofinality. This contradicts boundedness. The base case uses the unboundedness of $T$ itself.

Now use the same closure construction with all indices, requiring $i,\nu<\delta$. Its definition is again a single formula. For arbitrarily high $\delta\in T$ satisfying it, induction reaches $\delta\in T_\delta$. Thus $T_*$ is unbounded. Apply PC2 directly to $T_*$ to get $\Lambda\in T$ with $T_*\cap\Lambda$ unbounded. For fixed $\beta<\Lambda$, all members $\xi$ of this intersection above $\beta$ belong to $T_\beta$ since $\xi\in T_\xi$. The same induction puts $\Lambda$ in $T_\Lambda$. This derivation needs only the three explicit definitions just given, and sets of ordinal parameters can be used uniformly in the first. The least-failure argument is legitimate in $B$ because the relation $D_T$ was defined before choosing any failure.


## PC4. The comparison with labeled domains

D:record makes every element of $T$ inaccessible in $B$. In particular $B$ has the unbounded inaccessibles needed by D:iteration. For a set $d$ as in ChML:compare the families of least rank records form a set by Replacement on $d$. Choose the initial inaccessible rank containing the records, the labeling function and the relevant level calculations. The function may be carried independently of the predicates of the hierarchy.

The key test is at a slot $\delta$ that is itself a limit of the available domain $e$. Its initial segment need not be bounded. In the current structure and its extension by the chosen record, the transported labeling is regressive on $e\cap\delta$. Restriction to a subdomain preserves boundedness of each fiber below every member of that fiber. Elementarity transports this statement to the whole new domain, including positions outside the pointwise image. The bounds are about given sets of ordinals, so they persist to the extension. If $e\cap\delta$ is positive for the full normal measure there, one fiber $s$ below $\delta$ is positive. On $s$, the function $\xi\mapsto\sup(s\cap\xi)$ is regressive. A positive constant fiber with value $\gamma$ would contain $\gamma<\xi<\zeta$, forcing $\sup(s\cap\zeta)\ge\xi>\gamma$. This contradiction uses unboundedness of positive sets in the extension. It requires no assumption of ambient regularity of $\delta$ in the outer comparison universe.

The seed test D:R3 now gives $\delta\notin p(e)$ at the moving step. Below $\delta$ the old domains and the power sets at earlier slots are unchanged. Elementarity transports the signs even for records whose forcing names have high rank. At a limit of later moves, representatives and fixation below the successive critical points still give the old power sets at protected slots. Thus the disagreement ordinals strictly increase. The pressing-down argument of D:compare uses countable structures in an outer choice universe and representatives for the disagreement ordinal and, at a double move, the distinguishing common subset. On the repeated representatives, a padding side would fix the earlier ordinal while the moving side increases it. In a double move the images of the subset would disagree at the old seed, fixed thereafter. Neither case needs a bound on the whole initial domain below a slot.

In D:unanimity the lift by D:iteration uses the same given records. It permits cutting the longer transported domain to the shorter initial segment at the supremum of the successors of its members, even when this bound is itself a limit of slots. No record at a retained slot is lost. Both hierarchies have identical unary domain predicates and identical signs on common queries. The labels never enter these predicates. Taking the union of two families for the same domain also preserves the existence of one such labeling. Finally D:hierarchy uses this unanimity to obtain the trace measure at each slot on all internal subsets. With empty base its internal wellorder gives Choice. These are exactly the conclusions needed for one $N$ on the selected set $d$. No classification of all normal measures in $N$ is used.

## PC5. The selected positions and induction in the two models

I checked the two potential losses in thinning $T$ below $\Lambda$ in Limits lines 114–150.

* If $\xi\in T\setminus T_*$, the first failure of membership by index $\xi$ must be at a successor $\beta+1$, since the sequence decreases by intersection at limits. Hence $\beta<\xi$. For a fixed such $\beta$, every point of the corresponding fiber belongs to $T_\beta$ and has bounded $T_\beta$ below it. The fiber is therefore spaced even when its points have large cofinality. The replacement $\beta\mapsto\beta+2$ is strictly increasing and stays below each inaccessible being labeled. The two reserved labels give separate spaced fibers for isolated members of $T_*$ and for $\Lambda$. All three sets and the function belong to $B$ by the uniform recursion.
* For $\xi\in d$ and $\beta+1\le\xi$ with $\xi\in T_{\beta+1}$, take the first $\zeta\in T_\beta$ strictly above both $\beta$ and a given bound below $\xi$. Such a $\zeta<\xi$ exists. All earlier $T_\beta$ points below it are bounded by the specified threshold, so $\zeta\notin T_{\beta+1}$. Since $\beta<\zeta$ it follows that $\zeta\notin T_*$. Thus the necessary witnesses occur in the first set of $d$ even if many members of $T_*$ were removed. The same least-above calculation with $T_*$ gives cofinally many members of the second set below $\Lambda$.

Write $M$ for the measurables of the single $N$ from PC4. In $B$ use the formula $D_M$ relativized to this definable $N$. Induct for all $\xi\in d$ with $\alpha\le\xi$ that $\xi\in T_\alpha$ implies $\xi\in M_\alpha$. The base is simultaneous measurability. At the successor just considered both $\xi$ and the chosen $\zeta$ satisfy the preceding induction hypothesis. This supplies the preceding membership of $\xi$ as well as unboundedly many $M_\beta$ points below it. Each witness is an ordinal of $N$, so unboundedness holds there without the external enumeration. Limits use the identical index ordinals in both intersection tests. This argument permits additional measurables in $N$.

## PC6. Absolute rank conclusions

Each selected isolated member $\xi$ of $T_*$ below $\Lambda$ is in $M_\xi$. They are cofinal there and $\Lambda$ is measurable in $N$. For $V_\Lambda^N$ use its inaccessibility in $N$. For the second cut take $\Theta>\Lambda$ in $T$. It is inaccessible in $B$ and in $N$, since counterexamples to cardinality or regularity would persist in $B$, as would an injection into a smaller power set witnessing failure of strong limit in the choice model $N$.

Below either cut $\gamma$ the subsets, measures and short completeness tests at each smaller ordinal have rank below $\gamma$. The set $M\cap(\delta+1)$ is therefore computed correctly for each $\delta<\gamma$. The recursion through $\delta$ on that set has rank bounded by $\delta$ plus finitely many steps for infinite $\delta$. Agreement follows by uniqueness, or by induction on the stages. This proves the diagonal test agrees below the cut, including at $\Lambda$ in the larger rank. The fixed theorem on satisfaction of the recursive axioms of $\mathsf{ZFC}$ at an inaccessible applies in $N$. Set satisfaction is absolute back to $U$. Thus the first rank has unbounded $M_*$ and the second has a measurable limit of members of $M_*$. In particular each member of $M_*$ already lies in $M_1$. The argument gives no bound on the Mitchell order of a measure.

