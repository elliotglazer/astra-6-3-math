# ZD · Comparison of Chang stages

## Scope and result

**Pass for ChE at the text identified below.** I checked the comparison at set cuts and at the formal top, the match of the two alphabets of seeds, the enlargement used to expose witnesses, and the resulting term presentation for the finite diagram. I found no unresolved mathematical objection in this scope. The argument works in the choice universe $W$ of ChA, which satisfies ZFC with a proper class of strong cardinals. The conclusion about the top is a scheme for prescribed finite families of formulas. One such family suffices for the diagram.

This is a nonauthor mathematical reading of ChE. I contributed ChD. The checks here include how the surrounding lemmas apply and the conditions under which the diagram can use the conclusion. I take the underlying iteration, forcing and block theorems as inputs, without certifying all the arguments in those chapters or the remaining parts of the diagram theorem.

### Texts used

SHA-256 digests identify the TeX texts. Line numbers below refer to these texts.

| File | SHA-256 |
| --- | --- |
| `ChE.tex` | `5e9fae306d2c4843e61a0cd71be2ef7598eb849484cf99efa3539dbe511214f5` |
| `ChA.tex` | `ed4efe6102ab30215711b2bdd101900be31c3fee75af5b88f126b115e63c96e4` |
| `ChD.tex` | `882bca90672ac25af43b0df845c66a3862e6f0164b7e84e48a3376bb795cf689` |
| `ChG.tex` | `4fd8841d1044cf574428ba280be0e08357f82d3f6e34324a17ec87fe03d5434a` |
| `ChH.tex` | `21bba50d63acc8b0f2efe4eef708561740119813e5a842329c61ad74fa860d45` |
| `ChQ.tex` | `69b21ecf81009bd2e7dde1ef866e2be0e107df598e0b6502699e60b930126b65` |
| `Chang.tex` | `92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9` |
| `Diagram.tex` | `2ff624f04611f95c050154c3c67806d3d4ec7c14029e299fc42c9197715d1f72` |

## ZD1. Coordinates, supports and allowed comparisons

ChE 1–42, ChA:terms, ChA:maps, ChA:hulls, ChD:positions, ChD:cuts and ChD 111–167, 258–302.

There are three relevant orders. Members of $B$ are positions of the full iteration. The order $\zeta$ of these positions indexes the columns after collapse. A cut label $i$ is itself a value of an ordinal term, or the symbol $\Omega$. For $i\in O_B$ the domain in the stage calculation has index $\operatorname{ot}(O_B\cap i)$. A change of list can change this last ordinal even when it keeps the label $i$. The comparison uses actual labels.

A full ordinal expression uses a function $\kappa^n\to\kappa$ in $M$ and a finite tuple of pairs of positions and seed labels. Arity zero, repeated positions and shared seeds are allowed. Order and equality use a common finite support with the last used position tested innermost. Shortening the seed bound from $\Theta$ to $\theta_*$ retains exactly the same component tests on the allowed labels. ChA:terms and ChA:hulls also give exhaustion. In particular one may work past a prescribed set of positions in the full iteration. Later maps fix all ordinal outputs already below the critical point. This proves stability of an old expression when more positions become available and the expression retains its bounds.

Here every limit suitable list contains zero, as specified before ChD:positions. A marked cut is a limit in the list of columns. A small support uses only a bounded part of the final consecutive $\omega$-tail at every mark. For finitely many permitted streams first choose joint representations of their entries within their respective small supports. The finite union of those supports and any finite set of positions is still small, so one may choose every successor $b_d$ strictly after all the used positions on its tail. This yields the same traversal for every defining label, parameter stream and external predicate in a single test. It also accommodates the cut itself if the cut is an ordinal label. Arbitrary countable unions of small supports would not be justified by this reasoning.

## ZD2. The order match and the projection of streams

ChE 44–133, ChH:terms, ChH:pivots and ChH:expansion.

Fix $B\subseteq D$. At each old internal head $d$ we have $\sup(D\cap d)<d$ by countability of $D$ and $\operatorname{cf}(d)>\omega$. The old top is still the final head. A successor $b'_d\ge b_d$ exists on the corresponding final tail of $D$ because $D$ contains the whole old sequence $b_d+n$ for $n<\omega$. A new head $c$ cannot be an old position. If it were, its uncountable cofinality would have made it a head in $B$. Thus it lies in a unique omitted interval of $B$, after $b_d$ and before $d$. It must precede $b'_d$ because the positions of $D$ from $b'_d$ up to $d$ are all successors. This covers the terminal interval too.

Consequently the middle intervals $D\cap[b_d,b'_d)$ together with the tails $b'_d+n$ account for exactly the complement of $\widetilde B$ in $D$. Moving the former to the retained insertions and the latter to $b_d+n$ gives an order isomorphism onto the available positions. In particular an old position of $B$ in a middle interval now uses a short insertion on this side of the match. Its original long position is used for a tail entry. Treating both occurrences as the same position would break the alphabet match. Empty middle intervals and equality $B=D$ cause no problem.

At an old pivot the required block is a countable ordered sum of singletons and copies of $\omega_1$. Its pattern has a real code in $M$ by ChA:model. The true $\omega_1$ and the resulting order type are computed there, with order type below $(\omega_2)^M<\kappa$. The individual lengths meet ChH's bound. No generic construction with an uncountable list of columns is involved. ChH:expansion applies with long labels at all old positions and $F$ at every insertion. Its finite group assertion identifies the ordinal values obtainable on a finite set of old positions and their blocks with the old values on those positions. Its compatibility under enlarging finite supports is essential here. For a term with previous position $\alpha\in D[a]$, the added blocks have pivots outside $a$, so the upper bound $K_P(\alpha)$ of ChH:products equals $\alpha$ by ChH:pivots. This gives one identification on the union, including for a stream whose separate entries need many different finite groups.

In the retained sublist the labels are still values in the whole expansion. Comparing the expressions on the matched positions uses the same finite component tests in both directions. Hence the match gives a bijection $\sigma:O_{D^*}\to O_{N^-}$ preserving order. The stream test on $N^-$ is the pullback of the smallness test on $D$ at **all** its marks. Thus the two calculations are literally identical after collapse. For the separate inclusion into $B$, at each old $d$ the contribution from a small support among $b'_d+n$ has bounded $n$. Every other contribution at or beyond $b_d$ on this tail projects to $b_d$ itself. This gives smallness after projection, and ChH:expansion transfers the stream to $B$. Finally the full positions of $\widetilde B$ avoid every pivot. The fixation clause of ChH:expansion applies there, which is exactly the part of the match later required to fix parameters, predicates and a cut.

## ZD3. Enlarging the retained part without moving the inverse cut

ChE:expose, ChE 135–237.

A potential obstruction is that incorporating a new witness may move $\sigma^{-1}(i)$, making the later induction unavailable. I checked the construction on actual ordinal terms, including terms with arguments after a newly exposed piece.

Choose representations in the full expansion $N$ of all the requested labels and stream entries, small after projection to $B$. In a filler at a new head $c$ their used positions have a countable strict upper bound $\delta_c<\omega_1$, since the chosen representations use only countably many finite terms. Zero is possible for an unused filler. Set

$$
s_c=\sup(D\cap c),\qquad r_c=\delta_c+\omega,\qquad
D^+=D\cup\bigcup_c[s_c,s_c+r_c).
$$

The following checks distinguish this extension from merely adding the used positions.

1. The additions lie strictly below $c$ by its uncountable cofinality. They are in the old omitted intervals of $D$, hence pairwise disjoint. They belong to the same middle interval as their head, since $s_c$ is at least the beginning of the corresponding gap of $B$. The endpoint $s_c+r_c$ is still omitted.
2. For a suitable $S$ completing to $D$, the start of the old final tail at $c$ belongs to $S$ because that start is zero or a limit. Adjoin the whole tail and $[s_c,s_c+\delta_c]$ to $S$. The old tail approaches $s_c$. All further required predecessors and approaches to countable limits are available in the consecutive piece. An accumulation across infinitely many pieces is a limit of intervening endpoints $c$ in the closed set $S$. Thus this enlarged set is suitable. Its completion fills the final $\omega$ positions through all finite successors of $s_c+\delta_c$, giving exactly $D^+$. No new head appears. Even when $c$ starts the final tail for some old $d$, the addition is strictly before $c$ and leaves that tail intact.
3. The initial $r_c$ positions of the former filler can serve as the retained insertions for these new positions. The remainder still has type $\omega_1$. The identity $r_c+\omega_1=\omega_1$, with the same width $F$ throughout, identifies the two full expanded orders, including projection to the same pivot. The correspondence of the full ordinal orders with $O_B$ is then unchanged by uniqueness of an order isomorphism of wellorders.
4. Old retained matches keep their positions in this common expansion. On $D$ itself the actual indices and bounds of every old expression persist, although their column numbers in $D^+$ can differ. Evaluating in a full iterate beyond both sets gives the same preimage values by ZD1. Therefore $(\sigma^+)^{-1}$ and $\sigma^{-1}$ agree on every old retained label and on the old streams entrywise. The top goes to the top throughout.
5. At $c$ the old positions strictly below $c$ were all below $s_c$ and the requested extra positions are strictly before $s_c+\delta_c$. Hence both kinds of supports are bounded below the new omitted supremum. At an old $d$ the projected bound controls $n$ in $b_d+n$ and therefore in $b'_d+n$. This verifies every mark for both support assertions. The case of no new heads requires no enlargement.

For a concrete test take $B=\omega$, $D=\omega\cup[\omega_1,\omega_1+\omega)$, $b_\Omega=1$ and $b'_\Omega=\omega_1+1$. The new head is $c=\omega_1$. The positions $1,2,\ldots$ in the middle region all project to the single old pivot. Using these positions together passes the projected bound in $B$ but fails the bound at $c$ in $D$. If the exposure uses the first $\omega$ positions of the filler, take $\delta_c=\omega$. Then $D^+$ adds $[\omega,\omega\cdot3)$. The old middle positions below $c$ and the exposed ones lie below $\omega\cdot2$, leaving a full final tail before the new omitted supremum. The column number of $c$ changes from $\omega$ to $\omega\cdot3$ and the actual index $c$ stays fixed. This tests the difference between the two stream bounds and the inverse-label identity.

All defining labels of a witness below $i$ remain below $i$ after this exposure. Substituting its displayed description back into the old calculation returns the indicated value. This fact uses the syntax and order of the defining domains. It requires no current-cut comparison of the enlarged and original systems.

## ZD4. Applicability of width change

ChE 224–227, 332–336 and 366–389, ChD:streams, ChD:width, ChG:generic, ChG:transfer, ChQ:pending.

Both $D$ and $D^+$ are countable in $W$. Their short widths are $\theta_*$ even when old columns change numbers, and all their preliminary levels are below this common bound. In each use of ChD:width the list, its order type and its marks are fixed throughout that one comparison. Only some labels have their bounds changed. A stream used on the short side remains permitted on the long side with those same representations.

I checked that the width lemma supplies truth for an entire existential with parameters and predicate symbols. The ground forcing sentence of ChD 467–486 computes a set of streams, stage domains, validity of the given descriptions and the specified truth test. ChG:transfer covers countably many finite terms by a common guide, so it covers even streams appearing as predicates inside the descriptions. The marks are fixed and the ground array space is taken by the two embeddings to the corresponding ground spaces of the two targets.

Here the exact stream test matters. For the forward implication of ChD:streams, ChQ:pending gives decisions at every refinement with the required tips. In the converse, one finite support $f$ suffices for the entire ground array. ChG:generic and ChG:lifts supply refinements on $e\cup e_n$ with one fixed finite $e$. Each unique output is then in the subhull on $f\cup e\cup e_n$. The resulting union of supports is small, as required. This avoids inferring stream permission merely from membership in a forcing extension. The auxiliary countably closed forcing in ChG:guides leaves the ground countable lists unchanged. The two invocations for different order types later in the proof are separate. There is no need for a common decision, or a map between generic extensions, across those invocations.

## ZD5. Induction and the atomic tests

ChE:comparison, lines 241–310, ChD:atomic, ChD:comparison.

Let $P(i,\varphi)$ be comparison from $B$ to the global construction. Let $Q(i,i',\varphi)$ be comparison from $N^-$ to $B$, where $i'=\sigma^{-1}(i)$. Both assertions quantify over every admissible choice of their data. At set cuts the primary induction keys are $i$ and $\max(i,i')$, respectively. Complexity is secondary and $P$ precedes $Q$ in a tie. Using only the source cut for $Q$ would leave a problem if the inverse cut were larger.

For a retained $j<i$ both $j<i$ and $\sigma^{-1}(j)<i'$ hold. Hence the maximum strictly decreases. This gives the comparison for **all** formulas at lower source cuts, including formulas of higher complexity than the present one. That strength is needed to make descriptions independent of their choice. At the largest defining domain of two descriptions, represent their outputs as subsets defined by $\eta(t)$ and $\xi(t)$. Earlier outputs can be used as parameters there. The two tests are

$$
\forall t\,(\eta(t)\leftrightarrow\xi(t)),\qquad
\exists z\,\bigl(\xi(z)\land\forall t\,(t\in z\leftrightarrow\eta(t))\bigr).
$$

The second is membership of the first output in the second, by transitivity. The analogous test for being a transitive set of ordinals gives ordinality. Comparing with the canonical description of an ordinal at its own label determines its image. Injectivity on labels now handles every predicate $P_s$, including when some entries of $s$ are at or above the current cut. At the empty stage there are no members to compare. Thus ChD:atomic gives the maps needed before either existential argument, even for the enlarged configurations.

The set assertions use only satisfaction for set domains and quantification over set codes for terms and lists. A set cut in the global hierarchy uses all countable subsets of its ordinal as predicate traces, including the empty trace. The top is treated after these set cases. A matching with a top coordinate has both coordinates top. Induction on subformulas of a fixed finite family, with relativization of each to the definable global class, suffices there. All lower comparisons needed to evaluate descriptions have already been proved. Boolean operations and the forward existential implications then use only the proper subformula assertions.

## ZD6. The two downward existential implications

ChE 312–394.

Write $\varphi(x)=\exists y\,\psi(x,y)$, allowing external predicate symbols throughout.

**For $P$.** Keep the parameters, the predicates and the ordinal cut if present within $\widetilde B$. A global witness has a finite definition tree with finitely many streams by ChD:stages. Choose ordinal representations of every entry and defining domain, which needs countably many positions. ChD:cuts first puts these positions and $B$ into a suitable set and then completes it to $D$. Thus the witness streams have a suitable common support in $D$. Reading the descriptions there and using $P(i,\psi)$ for this $D$ gives the matrix with the witness. ChD:width transfers the existential to $D^*$. The specific global witness need not have short representations. By ZD2 the match fixes the data for $x$, the predicates and $i$, so the new witness has its matrix on the retained side with inverse cut also $i$. Now $Q(i,i,\psi)$ is available at strictly smaller complexity and gives the required existential on $B$.

**For $Q$.** Start with a witness on $B$ and expose its description by ZD3. The enlarged retained configuration has the original cut pair $(i,i')$. Thus the matrix transfers to $N^+$ by $Q(i,i',\psi)$ at smaller complexity. Pull back by $\sigma^+$ and take the existential. The inverse identity keeps exactly the parameter descriptions and predicate streams that came from $D^*$. At the fixed cut $i'$ the remaining chain for this existential is

$$
(D^+)^* \longrightarrow D^+ \longrightarrow \text{global} \longrightarrow D \longrightarrow D^* .
$$

The end steps use width in the indicated directions. The two middle steps use $P(i',\varphi)$. It is available at a lower primary key if $i'<i$ and by the tie rule if $i'\ge i$, also at the top. Each side evaluates the tuple from its own descriptions. The two full-list descriptions have identical actual labels and streams in the global calculation, which justifies passing between them there. Finally $\sigma$ transports the result to $N^-$. Neither implication assumes the assertion it is proving.

## ZD7. Exact output for the finite diagram

ChE:terms, lines 396–405, ChD:stages and ChD:term, Chang 17–97, Diagram 89–150 and 342–478.

The predicates in ChD add every countable set of ordinals, and pairing codes recover streams with their order and repetitions. ChD:stages and K:stages give equality of the two global unions with $C^W$. This leaves the original Chang recursion of K:stages intact as the one mentioned by the stage-history formula of L:formula. Equality of the intermediate domains of the two recursions is unnecessary.

I checked the following requirements of L:input.

* The full critical sequence is continuous, strictly increasing and unbounded by ChA 308–320 and ChA:hulls. Every ordinal has an expression at a sufficiently late set stage. A countable list of ordinals can use one such stage above all its entries.
* Finite definition trees equipped with ordinal expressions and lists of expressions for their predicate streams use a set alphabet. Positions are designated on countable order types. The evaluations on actual supports use only set iterations and set-stage recursions in $W$, giving their set restrictions by Replacement. The seed with label $\kappa$ gives the individual coordinate projection. The finite-tree description of each member of $C^W$ and the suitable-cover assertion of ChD:cuts give generation.
* For two finite tuples one must preserve the whole joint pattern, including shared positions, unused places of the supports, constituent supports, argument places and the status of being a nonzero limit. A finite union of suitable supports is suitable. If zero is missing from a nonempty union, its first point must be a nonzero limit. Hence adding a dummy zero can be done consistently in both unions. For the empty union use zero alone.
* At a successor place of the union, a successor index follows its immediate predecessor. A limit index there must have uncountable cofinality, leaving room for the preceding $\omega$-tail. At a limit place the index is the supremum of earlier ones. Thus completing both unions gives identical column order types and marks and preserves all corresponding argument places. The full calculations collapse to the same iterate with the same family of small supports. The given descriptions agree in these coordinates. Applying the top comparison twice yields equality of the truth values in $C^W$ for the whole fixed family $\Phi$.

In particular the evaluation on small lists and the set-sized families of replacements used in L:extract are available in $W$. The distinguished projection at the beginning of an interval can use the two indices $0,\omega_1\cdot\xi$ for the allowed successor-position values $\xi>0$ of a two-place list. The second index then has uncountable cofinality, so those indices do form a suitable support. The compression of a witness while fixing countably many already small lists requires agreement for each finite test with the corresponding fixed entries. The simultaneous finite-tuple conclusion covers exactly those tests. For the conditional use in L:strong the construction runs inside each indicated $W$ satisfying ZFC with a proper class of strong cardinals. Its streams and countability hypotheses are internal to that universe.

**Outcome.** The two comparisons supply the hypotheses of ChD:term and hence the term presentation in L:input with the required set restrictions. The proof uses no unrestricted truth predicate for $C^W$ and no comparison of arbitrary forcing extensions across different lists.
