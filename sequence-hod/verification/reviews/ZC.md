# ZC. The tableau order and the Prikry decisions

**Verdict.** I found no unresolved objection in the specified texts of ChB and ChF. In particular the product projection applies before substitution across a cut, and the one-point argument gives the claimed direct extension for every retained point. The stronger conclusion on all larger supports uses ordinary openness. The applications checked here satisfy that restriction.

## ZC1. Scope

This is a mathematical reading under Protocol A of ChB:T1–T8 and ChF:closure, ChF:fusion, ChF:uniform and ChF:prikry. I checked the input from ChA on profiles and bounded ultrapowers, and the uses of the order and decision statements in ChQ, ChG and ChD. The review of these four other chapters is confined to those dependencies. All cardinal and rank arguments about the forcing below take place in the transitive choice model computing it. In particular a moved measure is used with the lists of its own source.

The texts used have these SHA-256 digests.

```
ed4efe6102ab30215711b2bdd101900be31c3fee75af5b88f126b115e63c96e4  ChA.tex
2f6539cb6d3b3c6d74a242d46f608bf186d71cd865a4cc9032c22884aad560d7  ChB.tex
feaa0b4105beeff9a0e79fb90bf9bac5e3e58a67691cc8422bcdac79d36f91b1  ChF.tex
69b21ecf81009bd2e7dde1ef866e2be0e107df598e0b6502699e60b930126b65  ChQ.tex
4fd8841d1044cf574428ba280be0e08357f82d3f6e34324a17ec87fe03d5434a  ChG.tex
882bca90672ac25af43b0df845c66a3862e6f0164b7e84e48a3376bb795cf689  ChD.tex
```

## ZC2. Profiles, records and endpoints

ChA:cuts, ChA:model and ChA:capture supply the profile in ChB lines 17–50. The embedding target contains the derived normal measure on $\kappa$. For each $\alpha<\kappa$ that target has a measurable strictly between $j(\alpha)$ and $j(\kappa)$, giving the required limit of measurables by elementarity. A measurable above $\kappa$ must have an inaccessible strictly between it and $\kappa$. This puts the preliminary cuts below the next measurable. These calculations transfer to $M$ since the witnesses at the relevant small ranks belong to the common $V_\rho$.

For ChB:T1 consider the target of the $\eta$th column. For $\mu<\theta_\eta$ all subsets of $\mu$, all possible measures on $\mu$ and tests of $\mu$-completeness have hereditary size below $\theta_\eta$ by strong limit. Cardinality and cofinality at smaller ordinals also have witnesses there. For an earlier $i$, its profile table has hereditary size at most $\theta_i$ by coding members of $H_{\theta_i}$ by relations on smaller ordinals. Assignments have bounded range by $\operatorname{cf}(\theta_i)>\lambda$. For each smaller range bound the number of functions on subsets of $J_\lambda$ of size at most $\lambda$ stays below $\theta_i$, by strong limit and $\lambda^+<\theta_i$. Taking the union gives the asserted bound on the space of assignments. The entire earlier list fits under $\Lambda_\eta$, even at a limit column.

There is no need to compare the full transitive targets of the two computations of the earlier ultrapower. A relation between representatives in the smaller calculation gives the same relation in the original computation. This precludes a descending chain. For terms into $V_\lambda$ the representatives and all tests agree, and each predecessor has such a representative by changing values off the measuring set. This gives the same collapse on the needed part, including the earlier captured seeds. The ordinal terms into $\lambda$ compute the same image of $\lambda$. This checks the scope of the agreement used in ChB:T1 and later in ChF:fusion.

For ChB:T2 the earlier assignments and tables together have hereditary size at most $\Lambda_k$. The fixed data include the domains and enumerations in the rows above $k$. The one exceptional assignment in column $k$ has at most $\lambda$ values, bounded by the cofinality of $\theta_k$. Its smaller rows are recovered by restriction. This proves both bounds in T2, including the single parameter bound used for the exchange of assignments.

A possible endpoint obstruction is overlap of consecutive blocks at an infinite ordinal. ChB lines 208–217 give the required $g=\max(d(s)\cap t)+1$. For example, if the preceding tip is $\omega$ the first new row is $\omega+1$. This agrees with the insertion rule. The critical point still belongs to an empty profile. A sample of smaller critical point $\mu<\lambda$ has rank below $\chi(\mu)<\lambda$ since $\lambda$ is a limit of measurables. Conversely the critical point occurs in the record. Thus the two cutoffs on records agree. Even when no next measurable exists above the last tip, the principal data have fixed sets of possible entries and all sampled records lie in $V_\kappa$, so this is set forcing.

## ZC3. Domain maps and thinning

For ChB:T3 compose the maps on a common assignment cell. Their common enumeration indices are exactly those below the smallest domain size. The row restriction rule survives composition because the intermediate value of a defined transfer belongs to the corresponding smaller row domain. This checks the undefined cases as well.

At the $k$th seed, if the old size is less than $\lambda$ the entire enumeration length is fixed. For old size $\lambda$ precisely the old indices below $\lambda$ are used in the lower enumeration. Every such index is fixed individually. Thus the map on $j_k(D)$ is inverse to $j_k$ on $j_k[D]$ and undefined elsewhere. Even after changing the enumeration of an extension $D'\supseteq D$, the two partial maps agree on the entire moved old domain because

$$
                   j_k[D']\cap j_k(D)=j_k[D].
$$

This is stronger than agreement on a previously defined input. Allowing an undefined input to become defined could change a zero into a different literal.

For ChB:T4 use increasing height. After the earlier $A_i$ have been chosen, the test at $T\uparrow h$ uses

$$
                  j_h(A_i)\cap V_\lambda=A_i\qquad(i<h).
$$

Every earlier point is fixed. Conversely a member of the left side already belongs to the source, is fixed, and satisfies the original membership test by elementarity. The rank cutoff in the target includes precisely the points of critical point below $\lambda$ by ZC2. The profile tests there are the old tests by T1, and $(T\uparrow h)\uparrow i=T\uparrow i$. This verifies both clauses of ChB:B at the candidate and the prescribed lower critical bound. The proof works with a previously fixed coherent initial interval and with any further test true at this seed. It also gives completions of the empty principal data.

## ZC4. Insertion and normalization

For ChB:T5 a transferred argument lies in the indicated domain of the lower sample $v$. Both this argument and any literal read from the open column have rank below the higher critical point. An old explicit entry cannot be overwritten, by disjointness in its cell. In the identity

$$
                 (S/v)\uparrow l=(S\uparrow l)/v
$$

the two sides have the same explicit conversions through row $l$ and the same assignment and enumeration columns $k+1$ through $l$ in rows above $l$. In particular no explicit function above a sample's height is introduced. This is exactly the identity needed at the higher fusion seeds.

On the left of the insertion, deleting rows at fixed indices commutes with the seed calculation and with the critical cutoffs. On the right the parameter $v$ is fixed in each test where it occurs. The old lower family with the additional bound $\lambda_v<\lambda_u$ is large since the bound is true at the seed. Its contracted image contains the required seed in the corresponding ultrapower by the displayed identity. At an intermediate higher sample the old upper cutoff is that sample's critical point. The two strict bounds give exactly the new surviving family. This verifies the argument separately at the principal record and at each sample, also when either new interval has no internal positions.

The substitution in ChB:T6 terminates by strict decrease of row indices. Earlier tip data have rank below every critical point in the block. Thus the same transformation applies to the principal seed and to all sampled records, preserving ChB:B. An earlier substitution used either a fixed out-of-range test or a displayed earlier entry. That test persists, or that entry persists up to further substitutions at smaller rows. A reference to a pending assignment remains unresolved until the domain receives an explicit entry. This verifies idempotence and permits normalizing only at the end of a chain of insertions.

For interchange within a block let $i<k$ and take the two original records $u,v$ with $\lambda_u<\lambda_v$. Inserting $k$ first retains $u\downarrow k$, whereas inserting $i$ first retains $v/u$ before normalization. The middle blocks agree by projection and the same two critical cutoffs. For a higher row $r>k$ and a column $\nu\le i$, a defined transfer through $v$ belongs to $D^v_{k\nu}$ by nesting. The computation is

$$
 \pi_{v,u}^{k\nu}\bigl(\pi_{S,v}^{r\nu}(\xi)\bigr)
                         =\pi_{S,u}^{r\nu}(\xi).
$$

Here one first restricts the row in the second transfer, then uses composition. If either transfer is undefined the result after substitution is zero. At $\nu=i$ the literals agree by nesting of the assignments in $u$. At $\nu<i$ the resulting references have the same target. The check works for every higher sampled record as well as the principal one. In separate blocks the only interaction is by substitutions already justified. This establishes interchange with the original labels tracked, as needed for ChG:lifts.

## ZC5. Direct comparisons and prescribed witnesses

In ChB:T7 compare older explicit entries after substitution using the newer earlier tips. Along a chain this agrees with just the last substitution by induction on the row read. Graph inclusions and the restrictions of partial maps then compose, giving transitivity. For completion of prescribed principal extensions, use the old seed as witness to the new one at each height, with the identity of ZC3 checking ChB:D. The earlier normalization data are fixed. ChB:T4 can impose these tests while selecting coherent samples.

For two pairs $v',v$ and $u',u$ with the required order of heights and critical points, lift any old argument $\delta\in D^v$ to an argument in the old principal domain via the surjection on the defined part. By ChB:D it still maps to $\delta$ in the new configuration. Compare the two composite maps there, applying ChB:D also to $u',u$. This proves ChB:E including any undefined case. The witnesses for the two points can be chosen independently.

Consequently the left comparison after inserting $v',v$ uses the projected witnesses and ChB:E. On the right ChB:D and agreement on old open assignments verify every converted principal entry, and ChB:E verifies the corresponding sampled entries. The surviving domains inherit the old map tests. The normalization argument of ZC4 gives the comparison in the other blocks too. One can therefore push direct strengthenings past insertions to the end of a finite path. With T6 this gives every prescribed order of the new tips, every intermediate support, and direct comparison at equal support. The case $k=g$ and all common rows above $k$ are included in ChB:D.

## ZC6. Product projection and exact lifting

The scope of ChB:T8 matters. It allows any individually normal left part and formal right part with the prescribed bound, even when there are further substitutions across the cut. In particular ChF can use the right record $T_i/v$ before performing substitutions from the left. The map $(l,r)\mapsto N(l\cup r)$ preserves supports by union. A lower move may trigger more upper substitutions. A right insertion maps to the insertion at the normalized point. Direct comparisons persist under the extra substitutions because the comparisons use the new earlier tips, and the assignment domains and enumeration maps do not change. Conversely an insertion lifts using any preimage sample, by the pointwise transformations in ZC4.

For a direct lift first take the new left part. Proceed in increasing order of right tips. On the old explicit domains restore the old formal entries after substitutions with the already lifted **right** tips only. Keep the remaining new entries. Their unresolved references cannot become resolvable in the right order, since the relevant tip critical points and function domains are the same as in the normalized new data. Full normalization gives the required principal record and the restoration does not touch any pending domain.

For the samples take all pairs $y,w$ admitted by the normalized comparison of the new $Q_0$ with the old $P_0$. Every new $y$ has such a $w$ since any preimage of the normalized old witness works by persistence of substitution. Restore as for the principal record. All resulting $v$ have the domains and enumerations of $y$, so their mutual domain tests hold. At the principal seed use $Q_0\uparrow h,P_0\uparrow h$ and the inverse map calculation. This proves largeness there.

The delicate point is largeness at **each** restored $v$, where $\mu=\lambda_v$ can be below the principal critical point. Use the two lower families cut to $V_\mu$ and the local requirement

$$
                \pi_{y,y_0}\restriction D^w=\pi_{w,w_0}.
$$

Indeed for an input in the old principal domain, the new principal transfer to $y$ equals the old one to $w$ there. If undefined, both composites are undefined. Otherwise the common value lies in $D^w$ so the displayed test applies. This gives the principal comparison for $y_0,w_0$ by composition. Thus the local restorations already belong to the required lower family before passing to the ultrapower. The local test uses the common earlier profile of $v,y,w$. In its $i$th ultrapower use $y\uparrow i,w\uparrow i$. They belong to the moved cut families by ChB:B, satisfy the moved local comparison by ZC3 and restore to $v\uparrow i$. All earlier tips read during restoration are fixed by the rank bound. This proves the required largeness without discarding a specified normalized image.

It follows that even with several formal right blocks the path lifts one step at a time with the exact image. The size estimate is for the entire left cone with its fixed last critical point $\lambda_k$. The next measurable above $\lambda_k$ lies strictly below the smallest selected right critical point $\lambda_R$. All left records have rank below that bound. Forming the sampled sets and finite lists still gives a common bound strictly below $\lambda_R$. Inaccessibility of $\lambda_R$ gives the strict size inequality needed for ChF:uniform.

## ZC7. Direct closure and the fusion data

ChF:closure uses chains of length below the smallest tip critical point. For one tip $\lambda$ take the graph unions. Inclusions, disjointness and the size bound persist, and the range in each column stays bounded since the cut has cofinality $\lambda^+$. New domain enumerations are harmless by ZC3. At the new seed every old index is fixed, so the direct tests can ask for a separate old witness for each term of the sequence. Coherent thinning gives the lower bound. With several tips first bound the preceding blocks and renormalize all terms and all samples in the current chain against that same prefix. This gives a direct chain by persistence and preservation of the maps. Normality can be imposed in the seed test for each new family. At length exactly $\lambda$ the graph union remains legitimate. The proof of fusion does not use direct closure at that length.

For ChF:fusion take one tip $t$ and $g\le\gamma<t$. There are exactly $\lambda$ original choices $v\in A_\gamma^0$ since they lie in $V_\lambda$ and their critical points exceed any prescribed smaller bound on a large set. The recursion through these choices keeps $T_i\uparrow\gamma$ and $A_\nu^0$ for $\nu\le\gamma$ fixed, including the crossing assignments and enumerations in rows above $\gamma$. At limits below $\lambda$ the old lower families serve unchanged since all their transfer cells are fixed. Only higher families need new witnesses.

At the stage for $v$, the lower part is the same $p_v$ throughout. Direct density on the two-tip stratum and ZC6 supply $p'_v,r_v$ with projected pair in $D$. On the right the entries converted from crossing domains are still formal or literal exactly as in $T_i/v$. There is no earlier tip in this one-tip right order. Copying back the remaining explicit entries, and the assignments and enumerations above $\gamma$ in the surviving columns, therefore extends $T_i$ and contracts by $v$ to precisely $R_v$. Keeping crossing assignments on their original domains avoids any clash with the copied explicit entries. Apply ZC5 above the frozen lower families. At this stage one only needs the graph extension for the later comparison with $R_v$.

The common lower block is

$$
       p^*=j_\gamma(v\mapsto p'_v)(T_0\uparrow\gamma).
$$

At this seed the map $v\mapsto p_v$ gives the old lower rows with precisely the projections of $A_\nu^0$ for $\nu<\gamma$, by ZC3. The comparison holds in the target by elementarity. It holds in the source because the earlier profile, assigned values, domain data, subsets of $V_\lambda$ and earlier tests are covered by ZC2. If $\gamma=g$ only the explicit lower entries are needed.

Join those new lower rows to the old crossing assignments and enumerations, taking the union of the remaining upper graphs. For $\nu<\gamma$ the crossing assignments were already restrictions of the assignment in row $\gamma$, so the inclusion persists. Column $\gamma$ has no assignment at or below row $\gamma$. The same checks apply to $\sigma(v)$ obtained using the lower principal part of $p'_v$. Evaluating at the old seed gives ChF:seed because the higher assignment tags were retained. Whenever $w=\sigma(v)$ is eligible, $T^*/w$ extends the graphs of $R_v$ since the conversions depend only on the unchanged crossing data. This last statement does not require injectivity of $\sigma$.

## ZC8. The three simultaneous tests

Throughout the new thinning the usual witnesses to the starting condition hold at the seeds. The extra tests are ordered as follows.

1. Below $\gamma$, require a sample's projection to be in the lower family of $p^*$. This is true at the seed by restriction of $T^*$.
2. At $\gamma$ choose the **same** $v$ witnessing $w=\sigma(v)$, the original direct comparison and the containment of all the projected lower families in the corresponding families of $p'_v$. At the seed take $v=T_0\uparrow\gamma$. The domain comparison follows from ZC3 and the containment follows from step 1 since the critical cutoff there is $\lambda$. For the retained $w$ choose one such $h(w)$. Its lower block has the principal data of $p'_{h(w)}$ with only smaller sample sets. Identity witnesses give direct strengthening.
3. At $\eta>\gamma$ the test concerns every retained $w$ with critical point below that of the candidate $y$. At $y=T^*\uparrow\eta$ in the $\eta$th ultrapower this is the bound $\lambda$. Hence each quantified $w$ is an actual member of $A_\gamma^*$ and $j_\eta(h)(w)=h(w)$ since both records have rank below $\lambda$. The map sending $v$ to $r_v$ gives $j_\eta(r_{h(w)})$ at this argument. These right conditions use the same profile at $\eta$ as $T^*$. Now

$$
                  y/w=(T^*/w)\uparrow\eta .
$$

The witness $R_{h(w)}\uparrow\eta$ therefore belongs to the correct moved right family. It verifies the graph and transition comparisons by ZC7 and ZC3. This is a single test with a bound depending on the candidate. Merely intersecting $\lambda$ independent large sets would not be justified. When there are no positions between $\gamma$ and $t$ this last family of checks is empty.

The contractions in the third test exhaust the right families after adding $w$ by ChB:T5. Thus both factors directly strengthen the chosen pair. Projection and direct openness give $s^*+w\in D$. For fewer than $\lambda$ colors choose a witnessing color at each $w$ and one large fiber by completeness of the seed ultrafilter. Thin later sets coherently. Each surviving immediate insertion is only directly strengthened, as required.

## ZC9. Exact supports and decision

In ChF:uniform the induction parameter is the size of the **target** support $b$, simultaneously for all interval orders. At $b=d(s)$ a single direct refinement suffices. At the next size first handle a starting support with an existing nontop cut. Both target supports after splitting are nonempty and strictly smaller. The pullback of the direct-dense union is direct-dense by exact lifting, since any extension witnessing density has unchanged support. Direct openness follows from monotonicity.

For a lower target condition $x$, the right colors are pairs $(i,y)$ with $y\le^* x$. The size of the entire lower cone and the number of original colors are both strictly below the minimum selected right critical point. The right sets are direct-open, and their union is direct-dense by applying product density to $(x,z)$ at any given right condition $z$ of the target support. The smaller induction instance on the right applies. Run this procedure for each $x$, keeping all earlier conclusions on further direct refinements. The length, including the bounds needed at limits and the end, is allowed by ZC6–7. The final right condition now works with a direct refinement of every lower $x$ in some color. This proves direct density for the new lower test, so the smaller left instance gives a single color. Exact lifting returns the result on the full stratum.

For one starting tip thin the new position first to critical points above the number of colors. Any condition on the resulting two-tip stratum directly refines such an insertion, so its minimum selected critical point still exceeds the color bound. Apply the selected-cut case at the same target size. This makes the union of the requirements $P_b(u)\subseteq D_i$ direct-dense on that two-tip stratum. They are direct-open by inclusion of cones. ZC8 gives one color for all immediate insertions, and ZC5 permits this position to be exposed first. The two uses of induction at the same size are thus ordered.

For ChF:prikry, on each support use the open dense set $D$ and the failure color of having no direct refinement in $D$. Their union is direct-dense. There are only countably many finite supports and all direct moves keep $k(s)$ fixed. At the final direct bound an ordinary extension in $D$ supplies a support on which the failure color is impossible. The intermediate support property and **ordinary** openness give the conclusion on every larger support. For a sentence use the two signs and failure to have a direct decision. Density of decisions supplies a successful support. Extensions containing this support are dense below the resulting bound, so the bound forces the common sign.

## ZC10. Interfaces to later uses

* In ChQ:substitution and ChQ:refine, the substitution of open-column data uses the single bounded parameter of ChB:T2. Earlier profile tests are absolute by T1. Matching preserves all domain and enumeration data, and requires actual equality of the open-column assignment whose value can be written by ChB:C. For the sampled quadruple with common critical point $\mu$, the map from $j(T)$ to $w\uparrow k$ uses precisely the old enumeration indices below $\min(\mu,|D^T|)$. Thus its defined domain is $j[\operatorname{dom}\pi_{T,w}]$, even when $T$ has larger critical point than $w$. The old-domain equality in ZC3 together with ChB:D gives the required restriction. ChQ:guides also uses the freedom to rechoose enumerations and require separate direct witnesses at a single seed. Countable intersections there are legitimate.
* In ChQ:projection one can insert all missing zero-budget positions since there are only finitely many. The exposure order in ZC5 then gives a direct refinement of a matched insertion, with positive budget on every remaining live column. Working backwards along a finite representative path gives a raw lift strengthening the specified quotient condition. This weaker form of lifting suffices here. For ChQ:decision let $Y$ be the raw preimage of the positive sign. A raw condition with positive class belongs to $Y$ and forces the raw generic to meet $Y$. A raw condition with negative class is incompatible with every member of $Y$ by monotonicity. A quotient refinement forcing a sign contrary to the raw decision would lift to a raw refinement contradicting it.
* In ChG:lifts and ChG:generic the designated points are ordered by both position and critical point. Successive downward projections retain the required rows. The old-image identity in ChG:input, also on the rows below the new tip, uses the enumeration test of ChB:T3. The prescribed witnesses are allowed by ChB:T7. ChB:T6 permits moving the insertions on a given finite subset to the beginning while tracking the other labels, so arbitrary finite enlargement gives an actual refinement. For the dense argument in ChG lines 264–296 the set $X$ is ordinary open dense. One first decides the finite tuple in the quotient and then enters the open dense value of the representing function. A raw lift may strengthen this class further, which preserves both clauses. ChF:prikry therefore supplies the required finite test on **every** larger support. The guide argument needs a representative meeting this raw requirement.
* ChQ:pending and ChD:streams use all quotient refinements exposing a given finite set, including refinements outside the constructed filter. A pending top input either becomes a literal, or is forwarded by ChB:C to a tip where nesting places it in the corresponding assignment domain. The latter is disjoint from the explicit domain. The domain persists until conversion, including through changes of representative. Exposure of its own column therefore leaves a literal. This suffices for the universal array test in ChD. The reverse implication there uses the actual refinement on enlarged finite supports from ChG:generic.

These checks cover the raw forcing, its two decision conclusions and the stated applications. They do not supply a separate verification of the subsequent Chang model comparisons.
