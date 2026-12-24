# UC. The finite diagram under dependent choice

**Verdict.** I find the lower bound of ChLow:main valid for the diagram with the stage specification in ChLow:stages. The argument produces a transitive set model of $\mathsf{ZFC}+\mathsf{CM}$ from $\mathsf{ZF}+\mathsf{DC}+R_{\sigma_{\rm diag}}$. In particular its use of the hypothesis of $E_3$ does not require the ambient measurable cardinals.

## UC1. Scope and inputs

I wrote Diagram. This reading checks the use of that chapter in Lower, including the guard, the collapse, the exact formula tests needed to obtain elementary maps on the stages, and the transfer of the lower bound to the stated theories. I also checked the interval argument, the measure and the final rank as applications. I use D:parameter and D:choice as established results, checking their hypotheses here. I do not assume the positive large-cardinal premise of ChStart or the term presentation used for ChEnd.

The component texts used have these SHA-256 digests.

```
464fa39f9c220af72c314b66152f76c0110bbb0ab55144429e367d56e37f4898  ChEnd.tex
5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97  ChStart.tex
92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9  Chang.tex
90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a  D.tex
69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936  Diagram.tex
914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9  Intro.tex
d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73  Lower.tex
```

The assembled chapters checked for the explicit stage coding, the uniform definition and the rank conclusion have the following SHA-256 digests. Line references below use the component texts above. The mathematical labels also apply in the assembly.

```
95e50d269ca245bd3e88a42c435fe75b5d20c011381c2cbda98f34911119acdd  Diagram.tex
27b054b8197bb04bd91119c67a41a3cf60352fcb0fde4d8da1fa67a99f6352a9  Lower.tex
```

## UC2. The rank and the small tests

In Lower lines 16–21 only the ambient rank case of L:guard is required. Write $V_\eta^U\models G\land P_0(p)$. The guard gives a limit height and the actual $\omega$. For each nonzero ordinal $\gamma$ through the candidate $\Omega$, all graphs of maps $\omega\to\gamma$ lie within this height. Their ranks are bounded by $\max(\omega,\gamma)$ plus a fixed finite number. The existence of such a surjection is therefore absolute in both directions. For wellordered targets the least excluded nonzero ordinal is the true $\omega_1$ in $\mathsf{ZF}$.

The same rank estimate at the transitive set $M$ coded by $p$ puts every function $\omega\to M$ in the rank. Small lists are graphs between countable ordinals, and all their finite tuples, label pairs and patterns have enough room below $\eta$ since $\max(\Omega,\operatorname{rank}(p))<\eta$. At successor positions one tests for successor values on these small lists. The tests on the structures in $\Phi$ are literal relativizations to $M$. Thus especially the history assertion and the formula $\psi$ are tested in exactly the same set, even though their unrelativized versions can involve much larger sets. This proves $P_0(p)$ in $U$ without a wellordering of $M$ or the alphabet.

## UC3. The collapse in $\mathsf{ZF}+\mathsf{DC}$

I checked the following potential uses of stronger choice in Lower lines 23–36.

1. For L:compress a countable union of ranges is countable by countable choice. Its limit points arise from cuts of a countable wellorder, so adjoining them preserves countability. A successor-place value of a constituent list cannot become a limit of smaller points in this closure, since it has cofinality different from $\omega$. Inverse compression therefore gives small lists. Extending the enumeration continuously beyond its last point is an ordinal calculation. A single existential test on names needs just one witness from $M$ and one small name for it, by surjectivity. Applying the common enumeration to this name restores the parameters.
2. For L:bounded take an upper name with maximum $q<m+\omega_1$. The predecessor prefix through $q$ has a last place $r$, by continuity and the initial zero. Replacing later values by $q+\nu$ at $r+\nu$ for $\nu>0$ gives a list with maximum less than $q+\omega_1\le m+\omega_1$. Joint compression with the original names permits clause 4. Thus every predecessor has a representative in the bound, including a distinguishing predecessor for unequal names. A failure of wellfoundedness in this set quotient gives a descending sequence by dependent choice. Countable choice lifts its terms to names. Compressing their lists simultaneously contradicts Foundation in $M$. The transitive collapses agree by predecessor closure and uniqueness of set recursion.
3. The collapsed value of an arbitrary name is first-order definable by the bounded calculation. Consequently Collection on a countable list of values gives a set of candidate names, and countable choice suffices to select one per entry. The map induced on the small structure by one common compression fixes each natural number and preserves the function and evaluation tests. Since the small preimage list belongs to $M$, its image is exactly the given list. This verifies the closure part of L:closure. The strictly increasing successor projections give an unbounded class of ordinals by Replacement on each set length. Transitivity gives all ordinals, hence the class $N$ contains all ambient streams.
4. The first part of K:stages holds in this setting. The stages are definable sets, with increasing transitive union containing all ordinals and streams. For any fixed finite family closed under subformulas, bound the first appearance indices of required witnesses for tuples in a stage by Replacement. Iterating the bounds through $\omega$ yields reflection without choosing witnesses. This gives Separation and Replacement in the union. Bounding the appearance stages of the subsets of a fixed set that occur in the union gives its internal power set. This supplies the transitive inner model $C\models\mathsf{ZF}$ needed here. No class satisfaction predicate for $C$ is required.


## UC4. Exactly which tests on stages suffice

For ChLow:stages the coding of the formula in L:formula matters. Knowing only the sentence that some history exists at each ordinal would give no rule for sending a specific history. Use the formula

$$
 \forall\xi\,(\operatorname{Ord}(\xi)\longrightarrow
                   \exists H\,\operatorname{Hist}(\xi,H))
$$

with $\operatorname{Hist}(\xi,H)$ in $\Phi$ and both variables free. The graph $H$ on $\xi+1$ returns at each $\tau\le\xi$ the ordered pair of the stage and its satisfaction table. Use the exact Pairing matrix $\forall t\,(t\in z\leftrightarrow(t=x\lor t=y))$ in $\Phi$ and code finite assignments by nested ordered pairs ending in $\varnothing$. This is the specification checked in the assembled L:formula.

The histories transferred to $N$ are genuine. All finite assignments and syntax codes exist there by finite set operations and all ordinals being present. Truth on a set stage follows by induction on formulas, with false existential sentences on the empty stage. At each definition step the explicit existence clause of L:formula produces the subset for each code and parameter assignment even before there is any proof of Separation in $N$. Its converse excludes extra subsets outside the prescribed base. All streams are present, and finite paths suffice for the transitive base. Stage induction now identifies every entry of every such history with the true one. This gives $C\subseteq N$.

For the maps of Lower lines 38–52 allow set parameters defining $e$. A successor position of a list may have a limit value of uncountable cofinality. Its image still has uncountable cofinality since a countable cofinal sequence there would pull back to one here by choosing the least dominating indices. Strict increase and continuity handle limit positions. Thus $e$ preserves lists and all joint patterns. By L:collapse it yields a well-defined $j_e$ preserving the finite tests, including equality and membership in both directions. If $e$ fixes everything through $a$, then any list and its image have identical restrictions through $a$. Clause 4 applied by triple compression fixes each predecessor of $h_a$.

Apply $j_e$ to a genuine history as an element of $N$. The free history test makes its image a history through $j_e(\xi)$. The pairing matrix ensures actual preservation of unordered pairs, hence of ordered pairs and the chosen finite assignments. The image of the graph entry at $\xi$ belongs to the new graph, so its uniqueness gives

$$
              j_e(C_\xi)=C_{j_e(\xi)},\qquad
              j_e(S_\xi)=S_{j_e(\xi)}
$$

for the satisfaction tables $S_\xi$. For every formula number and finite parameter assignment, membership in the first table agrees with membership of the transformed code in the second, since the natural numbers are fixed and each assignment transforms entrywise. This gives elementarity of the restriction into the target stage, with no assertion of surjectivity or full elementarity on $N$. The finite list of formulas implementing these tests remains of the form allowed by ChStart and ChEnd.

## UC5. The interval comparison

For ChLow:finite the nondecreasing interval lengths ensure every translated copy fits. All boundaries $a_i$ are successors. Continuity at a limit within an interval follows from preservation of offsets, and at $\sup_i a_i$ the image intervals are cofinal. Everything beyond this supremum stays fixed. This checks both $e_n$ and every $g_s$.

I tested the joint pattern for lists meeting adjacent intervals, infinitely many intervals, and also the supremum itself. In the pair $(e_{n+1},e_n)$ the two copies from block $n$ lie respectively in $I_n,I_{n+1}$. Both copies from the next block lie in $I_{n+2}$. Earlier blocks remain earlier in both lists. For $(g_s,g_{s\cup\{n\}})$ with $n\notin s$ the split copies lie in $I_{2n},I_{2n+1}$, and any later block has both copies in a strictly later interval. Within every unsplit block the offsets agree across copies. Points outside the intervals match in both lists, including the common supremum. Thus the order of the ordinal values is independent of the bits other than $n$, including equality when the block is unused.

For a fixed name for $\alpha$, the set of strict comparisons and the preferred larger sides are definable on $\omega$. Initialize the corresponding bits to these larger sides and all other bits to zero. If there are infinitely many strict comparisons, changing each in turn to its smaller side yields a descending sequence of ordinals by Replacement on the successive finite modifications. This requires no additional choice. The conclusion is eventual constancy for each ordinal separately.

## UC6. The parameter and the measure

The sequence $z$ of Lower lines 117–124 is an ordinal stream, so $C$ contains it and can form $r$. The map $j_n$ sends $z$ to the stream obtained by deleting the $n$th entry. Evaluate the supremum in a transitive stage containing $z,\lambda,r$ and $\lambda^\omega$. Its target stage is at least as high, since $j_n$ is strictly increasing on the ordinals. The supremum test gives $j_n(\lambda)=\lambda$. All candidate streams are present in the target, so the test of eventual equality defines precisely the actual tail class of the deletion stream. These tail classes coincide for every $n$. The argument requires constancy of the images of $r$, even though this common image can differ from $r$.

For $x\in B_r$, use the uniform formula of D:parameter decoding an ordinal definition by rank, formula number and finite ordinal tuple with the allowed parameter $r$. Reflect this one formula and uniqueness over $C$ to a stage $C_\xi$ containing $x$ and the parameters. UC4 transfers the definition to $C_{j_n(\xi)}$. The stage index and the ordinal data eventually stabilize by UC5, and the images of $r$ are constant. Hence the image of $x$ eventually stabilizes. This avoids any reflection scheme varying with arbitrary definitions of $x$.

Given $f:\lambda\to\alpha$ in $B_r$ with $\alpha<\lambda$, take $m$ with $\alpha<z(m)$. For sufficiently large $n>m$ the two images of $f$ under $j_n,j_{n+2}$ coincide, and both maps fix all ordinals below $\alpha$ by clause 4. The first map takes $z(n)$ to $z(n+1)$ and the second fixes $z(n+1)$. Preservation of the graph at a stage containing it gives $f(z(n))=f(z(n+1))$. Thus all such functions are eventually constant on $z$. In particular no injection into a smaller ordinal is possible. Even if $a_0$ is finite, $z(0)>\omega$ since $j_0$ moves $z(0)$ and fixes every ordinal through $\omega$.

The eventual membership test for $X\in\mathcal P(\lambda)^{B_r}$ is unchanged with any member of $r$ replacing $z$. Hence it defines the proposed measure in $C$ from $r$ and ordinals. The measure belongs to $B_r$ by hereditary definability of its members. Characteristic functions give the ultrafilter property, and strict increase gives nonprincipality. For a list of length $\gamma<\lambda$ in $B_r$, the first omission function with default $\gamma$ takes values below $\gamma+1<\lambda$. If the list consists of measure-one sets, any stabilized value below $\gamma$ contradicts eventual membership in that particular set. Thus the intersection has measure one. This proves internal completeness without intersecting all the corresponding external tails.

## UC7. From possible measurability to a set model

Apply D:parameter in $C\models\mathsf{ZF}$ with the single fixed parameter $r$. This gives $B_r$ as a set forcing extension of $B=\operatorname{HOD}^C$, regardless of whether $r$ itself belongs to $B_r$. The forcing truth lemma for measurability yields $\lambda\in T^B$. Taking $a_0$ arbitrarily high and the subsequent intervals of length one already gives unboundedly many such ordinals. This is a statement about the single class $T^B$, since the forcing may vary with the ordinal.

The hypotheses for D:choice now hold in $B$. Its uniform construction with the empty real gives a definable $D\models\mathsf{ZFC}+\mathsf{CM}$ containing all ordinals. To see the last recursion of Lower lines 190–203 explicitly, after $a_i$ take the least $D$-measurable above $h_{a_i}$. Choose a successor $a_{i+1}$ with projection above that measurable and at least $a_i$ plus the previous interval length, requiring also $a_{i+1}>a_i$. Unboundedness of the projections permits least choices. This gives the required nondecreasing lengths and cofinally many $D$-measurables below the new $\lambda$.

By UC6 the new $\lambda$ is measurable in the corresponding $B_r$. Cardinality and regularity descend to $D$, and a failure of strong limit in $D$ would by Choice there give an injection into a smaller power set, still such an injection in $B_r$. Thus $D$ sees $\lambda$ inaccessible. In $D$ the single set-satisfaction theorem for ranks at inaccessibles gives all the recursive axioms of $\mathsf{ZFC}$ at $V_\lambda^D$. The measures and tests below $\lambda$ belong to that rank. The resulting transitive set has the same satisfaction relation in $U$, yielding ChLow:main and, with the definition of $E_3$ in Intro, the stated consistency lower bound.

## UC8. Further limits in the assembled ChLow:limits

Keep the hypotheses of ChLow:main. For any fixed definable unbounded class of ordinals the least choices in UC7 work equally with a member of that class between each pair of projections. Starting arbitrarily high and applying UC6 gives arbitrarily large limit points in $T^B$. This applies to $T^B$ itself because forcing the fixed statement of measurability is definable in $B$. If a single $K$ as in the corollary exists, all the individual measurability assertions needed for each such limit hold in $K$. To see their cofinality, for each smaller ordinal choose just one larger witness still below the limit. Its membership in $K$ is automatic for an ordinal, and no external countable cofinal sequence has to be in $K$.

Independently of the additional hypothesis on $K$, keep the same $D$ throughout. Using the class of measurables of $D$ yields arbitrarily high inaccessible limits of measurables of $D$ by UC7. This latter class is again definable in $U$, so the argument can be repeated with it. At the resulting $D$-inaccessible $\lambda$, membership in this class below $\lambda$ is absolute to $V_\lambda^D$, since the relevant power sets, short maps, measures and their tests are in the rank. This verifies the set model conclusion under the hypotheses of ChLow:main.

