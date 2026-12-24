# Comparison of Chang stages · Working derivations

These derivations accompany **Comparison of Chang stages** in the [manuscript](../manuscript/sequence-hod.pdf). The [claim ledger](ChE-ledger.md) locates each assertion. Work in the choice universe $W$ of the [support construction](ChA-notes.md). The full and shorter extender lengths are $\Theta$ and $\theta_*$, with $\theta_\nu<\theta_*$ for every preliminary level $\nu<\omega_1$.

## ChE01 to ChE02. Labels, descriptions and traversals

Keep three orders distinct. Members of $B$ are actual indices $\nu$ for the critical points $\kappa_\nu$. The place of $\nu$ in $B$ is the countable ordinal $\operatorname{ot}(B\cap\nu)$. Ordinal values of terms using these positions, taken below the formal top, form the generally much larger order $O_B$. We compare cuts in this last order. When a cut is denoted by $i\in O_B$, the stage $A_i(B)$ is formed at the ordinal $\operatorname{ot}(O_B\cap i)$ in the collapse. A stream on $O_B$ is translated by this same order collapse on the full trace, then its range predicate is restricted to the stage under consideration. Thus a predicate can be used at a cut even if some of its entries lie beyond the cut.

An individual parameter is given by a finite tree of definitions over smaller domains as in ChD:stages. Each node carries a defining domain label, a formula, finitely many predicate streams and its immediate parameter descriptions. The labels decrease along branches. Consequently a finite collection of such descriptions, including any extra predicate lists in a test, uses finitely many streams and finitely many individual indices. The same applies to a description at the global top, since every member of $C^W$ occurs at a set stage.

At a gap head $d$ of a limit suitable list the final consecutive tail has order type $\omega$. Use the same convention for the last gap, whose head is $\Omega$. At every head choose a successor $b_d$ in the tail. The retained traversal support is

$$
 \widetilde B=B\setminus\bigcup_d[b_d,d).
$$

By ChD:cuts a small set of places meets each final tail boundedly, equivalently the corresponding indices are included in some such support. Given the data above on $B$, take one permitted support for each stream and finite supports for all other labels, including the current cut if below the top. The finite union remains small. Each $b_d$ can be taken strictly past every point of that union in its tail. This simultaneously keeps all the data on $\widetilde B$.

## ChE03 to ChE04. Extra positions and lengths

Let $D\supseteq B$ also be limit suitable. Every old internal head $d$ belongs to $D$ and has uncountable cofinality, so $D\cap d$ is bounded there. The formal last head belongs to both conventions. Choose a successor $b'_d\ge b_d$ in the tail of $D$ below $d$. This is possible because $D$ contains $b_d+n$ for every $n<\omega$.

At this head the part of $D$ after the traversal and before $d$ splits into two pieces,

$$
 D\cap[b_d,d)
 = (D\cap[b_d,b'_d))\ \cup\ \{b'_d+n:n<\omega\}.
$$

All new indices of $D$ occur in the regions $[b_d,d)$, since all omissions of $B$ occur there. These regions are disjoint. A new head $c$ cannot be in $B$, since any member of uncountable cofinality would have been an old head. It must belong to the first piece, as every index of the second piece is a successor.

Immediately before $b_d$ insert copies of the first piece in order, with $\omega_1$ additional positions immediately before each new head $c$ there. Call this latter interval the filler at $c$. Give every insertion the shorter extender $F$ and retain the full old bounds. All chosen block lengths are less than $\kappa$ even as computed in $M$. Indeed the arrangement at any pivot is a countable wellorder of singletons and $\omega_1$-pieces. Its type and the subset of places requiring $\omega_1$-pieces have a real code. The model $M$ contains the code and computes its wellorder type and $\omega_1$ correctly. It computes the indicated sum below its $\omega_2$, and the ordinal sum is absolute.

Write $N$ for this expansion. By [the finite block calculation](ChH-notes.md), the terms on any finite group of old positions and their respective insertions have exactly the old ordinal trace on that group. These identifications agree under finite enlargements. Terms on the traversal support keep their actual values since they avoid the pivots. On $N$ test stream supports after assigning every insertion to its old pivot. Entrywise use of the finite trace equality, with countably many choices in $W$, identifies the permitted streams on $N$ with those on $B$. This gives $A_i(N)=A_i(B)$.

## ChE05 to ChE06. Matching ordinal traces and stream families

Keep all positions of $N$ except the fillers. The resulting list matches $D$ as follows.

| Indices in $D$ | Matched position of $N$ | Bound |
|---|---|---|
| $\widetilde B$ | Same old position | $\Theta$ |
| $D\cap[b_d,b'_d)$ | Insertion for that index | $\theta_*$ |
| $b'_d+n$ | Old position $b_d+n$ | $\Theta$ |

In the second line all positions are assigned the shorter bound, including those for indices which already belonged to $B$. Denote $D$ with the displayed bounds by $D^*$. Write $N^-$ for the calculation using the retained positions and requiring smallness on their preimages in $D$. In particular $N^-$ uses the terminal bounds at the new heads.

Ordinal labels of $N^-$ are actual labels from $O_N$. Transferring a finite term to its matched positions preserves every component test and works in both directions by ChA:maps and ChH:expansion. Hence matching induces an increasing bijection

$$
                 \sigma:O_{D^*}\longrightarrow O_{N^-}.
$$

If different terms give the same label, their equality is a finite test on the union of their supports, so the image is independent of the term used. By definition the stream families correspond under this map. The resulting calculations agree in collapsed coordinates. In particular all comparisons along $\sigma$ hold without induction on formula complexity.

Every stream permitted on $N^-$ is permitted on $B$. At each old head $d$, smallness of the preimage support gives a bound on the $n$ used in $b'_d+n$. After matching, the only additional position that can appear from $b_d$ onwards in that old tail under projection is $b_d$ itself. This leaves a bound at $d$. Conversely, if data of $B$ are supported on $\widetilde B$, they can be read on both $D^*$ and $N^-$. This support is suitable and thus small for both $B$ and $D$. Its positions match themselves and have full bounds. Their ordinal values are unchanged by expansion, so $\sigma$ fixes all labels of these data.

## ChE07 to ChE08. The new terminal intervals

Fix finitely many ordinal labels and permitted streams in $B$. The equality for $N$ gives representations in the full expansion with small projected support. At each new head $c$ the used filler positions form a countable subset of $\omega_1$. Take $\delta_c<\omega_1$ bounding this subset strictly, with zero allowed for an empty subset. Put

$$
 r_c=\delta_c+\omega,\qquad s_c=\sup(D\cap c),\qquad
 D^+=D\cup\bigcup_c [s_c,s_c+r_c).
$$

The addition starts at the first omitted ordinal of that gap. Since $\operatorname{cf}(c)>\omega$, the countable interval and its supremum are strictly below $c$. If $c$ belonged to the region for $d$, then $s_c$ is at least the first omitted ordinal of the old $B$-gap ending at $d$, because $D$ contains $B$. Consequently the addition also lies in $[b_d,b'_d)$.

To see that $D^+$ is a completion, write $D$ as the completion of a suitable $S$. Let $v_c$ be the start of the old consecutive tail of $D$ with supremum $s_c$, choosing $v_c$ zero or a limit. Then $v_c\in S$, since completion only adds successor ordinals. The portion of $S$ in $[v_c,s_c)$ is a nonempty finite initial segment, by predecessor closure and because closure forbids reaching $s_c$ cofinally. Add to $S$ each interval $[v_c,s_c+\delta_c]$ including its last point. The added points satisfy the predecessor and approximation requirements. A limit across infinitely many added intervals is a limit of old endpoints $c\in S$ and belongs to $S$. Thus this new countable set is suitable. Its completion is exactly $D^+$, since completing from the last point reaches all finite successors and stops before $s_c+\delta_c+\omega$.

The final interval $[s_c+\delta_c,s_c+\delta_c+\omega)$ is cofinal in the new terminal tail. All newly used positions in that gap come before this interval. This is why the enlargement includes the extra $\omega$ positions even if a used segment has a last point.

## ChE09 to ChE11. Keeping the expansion and inverse labels fixed

The full expansion computed with $D^+$ has the same order and assigned extenders. Before each head $c$ the old filler of length $\omega_1$ now reads as $r_c$ retained positions followed by another filler of length $\omega_1$. The sum $r_c+\omega_1$ equals $\omega_1$, and every one of its positions uses $F$. All old retained positions occur at the same places in the expansion. In particular their projection to old pivots is unchanged.

Denote the enlarged retained calculation by $N^+$ and its isomorphism by $\sigma^+$. Each old finite term on the $D^*$ side is still a term on $(D^+)^*$ with the same actual indices and the same seed bounds. On the retained side the term still uses the identical positions of $N$. This proves

$$
 O_{N^-}\subseteq O_{N^+},\qquad
 (\sigma^+)^{-1}(i)=\sigma^{-1}(i)
       \quad (i\in O_{N^-}\cup\{\Omega\}).
$$

At the new heads no old support meets the newly added final interval. At old heads no terminal tail changes. Hence the old permitted streams remain permitted, and the inverse identity applies to each of their entries. For the newly selected terms the used filler positions lie below $\delta_c$ in each filler. At old heads the projected support was already small, so in particular the used $b_d+n$ have bounded $n$ at each $d$. They have preimages $b'_d+n$ with that same bound. This gives permitted representations for the selected data in $N^+$.

For a witness $y_0$ in $A_i(B)$ use this calculation on its defining labels and streams, where $i$ is an old retained cut. Their order relations are unchanged in the larger retained trace. They therefore give a valid description in $A_i(N^+)$. Its substitution back into $A_i(B)$ gives precisely the chosen description. All of this can be done before knowing the comparison at $i$.

The changes in countable place numbers between $D$ and $D^+$ have no effect on the inverse-label identity. The [width comparison](ChD-notes.md) applies separately at each countable order type. Each use compares two bounds on a single list by a common deciding guide for that list. The same $\theta_*$ exceeds every preliminary level needed in either use.

## ChE12 to ChE13. Induction on cuts and syntax

Use $\mathsf P(i,\varphi)$ for truth agreement from $A_i(B)$ to $A_i^\infty$. Use $\mathsf Q(i,i',\varphi)$ for truth agreement from $A_i(N^-)$ to $A_i(B)$ when $i'=\sigma^{-1}(i)$. Both statements range over all configurations with those cuts and all descriptions and permitted predicates. The induction ranks are

$$
 \begin{aligned}
 \mathsf P &\quad (i,\operatorname{complexity}(\varphi),0),\\
 \mathsf Q &\quad (\max\{i,i'\},\operatorname{complexity}(\varphi),1)
 \end{aligned}
$$

in lexicographic order. The second coordinate can count all logical operations. When $j<i$ is a retained label then $\sigma^{-1}(j)<i'$ and therefore
$\max\{j,\sigma^{-1}(j)\}<\max\{i,i'\}$. Thus at either comparison all earlier source cuts are available with all formulas. For the enlarged retained configuration this argument uses $\sigma^+$, whose inverse on $i$ is still $i'$.

ChD:atomic gives well-defined substitution on individual descriptions and transfers equality, membership and each indicated unary predicate. It uses lower cuts for the tests of the definitions of the outputs. Those defining formulas need not be subformulas of the current test. This explains the precedence of the cut coordinate. Boolean operations and upward existential transfer use strict decreases of complexity at fixed cuts.

For set cuts the whole argument uses set satisfaction, uniform in formula codes. After all these cases, at $\Omega$ fix the formula family and take its closure under subformulas. In the global calculation use the individual relativizations to $C^W$. Both comparison indices of an auxiliary top case are $\Omega$, so here induction on complexity with the same last coordinate suffices. The lower-cut argument is unchanged since the defining domains for individual parameters are sets.

## ChE14 to ChE16. The two existential steps

Take $\varphi(x)=\exists y\,\psi(x,y)$ and carry the same predicate list throughout, under each indicated label map.

For $\mathsf P$ choose a traversal keeping $x$, all predicate data and the given cut. A witness in $A_i^\infty$ has a description whose ordinal terms use countably many positions. Include them and all of $B$ in a suitable list and complete it to $D$. The witness description is now permitted in $A_i(D)$ and gives back the chosen witness on substitution into the global calculation. Apply $\mathsf P(i,\psi)$ to get the matrix in $A_i(D)$. The existential transfers to $A_i(D^*)$ by ChD:width, since the original parameters and cut are on the traversal. Transport a witness from this shorter calculation by $\sigma$. The original labels are fixed, so the required auxiliary assertion for its matrix is $\mathsf Q(i,i,\psi)$. This has lower complexity than the current test. It supplies the desired witness in $A_i(B)$.

For $\mathsf Q$ start from a witness in $A_i(B)$ and enlarge the retained part to carry its description. Since the inverse cut is unchanged, $\mathsf Q(i,i',\psi)$ on the enlarged part is available at lower complexity. This puts the matrix in $A_i(N^+)$. Take its existential and return by $(\sigma^+)^{-1}$ to the actual list with reduced bounds. The route back to the original retained part is

$$
\begin{aligned}
 A_{i'}((D^+)^*)&\longrightarrow A_{i'}(D^+)
     \longrightarrow A_{i'}^\infty\\
 &\longrightarrow A_{i'}(D)
     \longrightarrow A_{i'}(D^*)
     \longrightarrow A_i(N^-).
\end{aligned}
$$

These arrows indicate directions of truth transfer. The first and fourth use ChD:width. The second and third use $\mathsf P(i',\varphi)$. It comes earlier whether $i'<i$ or $i'\ge i$, in the latter case by the last induction coordinate. The actual indices, labels and predicate streams of the parameters agree across the two larger calculations by the inverse identity, giving a single tuple of descriptions in $A_{i'}^\infty$. The final transfer is the original $\sigma$.

This completes the comparison of ChD:comparison. Applying ChD:term gives the simultaneous term presentation for the critical sequence. The status test in that application concerns whether the actual index at each place is a nonzero limit ordinal. All list enlargements in this comparison contain zero.
