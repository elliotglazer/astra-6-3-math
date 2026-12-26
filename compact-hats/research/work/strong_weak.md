# Regular cuts in the finite hat game

## A finite sequence of inaccessibles

The following is relative to the forcing and singular transfer results of *Finite hat games at every cardinal* (abbreviated FHG) and the Cohen calculation in *Four-player hats and strong compactness* (CHSC). No claim about strong compactness follows from this result.

**Claim.** Fix a nonnegative integer d. From GCH and at least d+1 strongly inaccessible limits of strong cardinals, the draft construction yields a rank satisfying ZFC with at least d strongly inaccessible cardinals and the fair finite-list estimates at every cardinal simultaneously. In particular there is no winning strategy at any of those inaccessibles. The construction can also be stopped in the full extension with fairness through the first d inaccessible limits and with one more inaccessible above them.

**Ground sequence.** Write η₀<⋯<η_d=η for the first d+1 inaccessible limits of strong cardinals. Choose the sequence κ_i recursively as the least strong greater than the earlier supremum λ_i and the index i, with λ₀=ω, as in FHG. For every t among the η_j, regularity and unboundedness of the strongs below t give κ_i<t for i<t and λ_t=t. Conversely, if λ_α is regular for a nonzero limit α≤η, it is an inaccessible limit of strongs. Strict increase and continuity at limit indices give α=λ_α=η_j for some j. Write S={η₀,…,η_{d−1}} for the exceptional proper cuts.

Run the original forcing through η, including its final finite-condition Cohen forcing F. Call this extension W. Use the GCH parameters of FHG. Minimality of η in that construction served to exclude regular proper limits in its game induction. The extender admissibility, normal reflection, two orders, Prikry, quotient and scale proofs use only the inequalities and size bounds on the sequence, not the singularity of every proper limit. In particular the local scale theorem uses b_i>λ_i at any proper limit i, also at i∈S.

**Regularity at an exceptional cut.** We detail an extra check since the final regularity proof for η cannot simply be used for an arbitrary ordinal below η in the entire system. Fix h∈S and work on a cone having h active. The projected lower system strictly below h has length h, with inaccessible ceiling b_h>h. Within this system repeat the adjacent-cut argument of FHG, now for i,i+1<h. Its initial upper factor starts at i+1 and has all its branching indices <h. A direct strengthening therefore bounds a name for an ordinal below h to a ground set of size <h, by the finite tree and ground regularity of h. The argument iterates through κ_i names by direct closure. The inert vector and H_i retain closure through κ_i, and the remaining product has chain condition below κ_i, just as in the short-code and preservation lemmas. Thus the lower system alone preserves regularity of h. Its ceiling being strictly larger than h does not enlarge the branching sets, since at index k<h there are at most κ_k objects in a fixed condition.

In the full system before F, each map h→Θ_h already belongs to this lower extension on the cone, by the local-cardinal coding lemma of FHG. A cofinal sequence of length δ<h in h could be padded to such a map. Consequently h remains regular in the full extension. The ccc forcing F preserves this conclusion. The estimates 2^{λ_i}≤Θ_i<κ_i for cofinally many i<h give the strong limit property. Every other nonzero proper limit λ_t stays singular by its old short cofinal sequence and the preservation of the κ_i. The original top argument still shows that η stays inaccessible. The scale lengths, the Θ_i, the T_{i,e}, the maps and the packing equalities in W are the same as in the final preservation section of FHG, including 2^{λ_t}=Θ_t at every nonzero proper limit. Here the last equality uses only the increasing family of length Θ_t and Θ_t^{λ_t}=Θ_t.

**New forcing.** Over W, in increasing order of h∈S, force with
\[
               A_h=\operatorname{Fn}_{<h}(\Theta_h,2)
\]
computed in the current model. These are finitely many iterations. At each step h is inaccessible, the forcing is <h-closed and h⁺-cc and has size Θ_h. It preserves cardinals and cofinalities. Larger designated inaccessibles remain strong limits by counting names, since Θ_h<κ_h is below the next such inaccessible. For the size calculation, Θ_h^h=Θ_h persists after earlier factors by the general counting argument below. No later factor adds a sequence of length <h over the extension at this step.

For each i≥h, a name for a function λ_i→Θ_i is coded by at most λ_i·h=λ_i triples of a domain point, a condition in A_h and a value, using deciding antichains. Hence Θ_i^{λ_i}=Θ_i persists. For i<h, all codes involved at i have length <h. Strong limit and singularity at intervening singular limits persist, either by closure below h or by the size bound <λ_t above h. Local eventual separation of distinct rows persists, and the regularity of each T_{i,e} still gives a bound for all pairs in a new set of fewer than T_{i,e} rows. At a singular limit t, discard the finitely many h<t and a bounded initial segment through them. On this tail every new function in the relevant product is pointwise bounded by an old function at each of the earlier forcing steps, since its factor cardinal T_{r,e} exceeds h and deciding antichains have size ≤h. Forcing at h>t adds no such functions. The old scales restricted to the tail therefore remain cofinal and increasing modulo bounded sets. The same cardinal estimates preserve η as inaccessible.

**The induction.** Fix finite n≥2 and m≥1. At each i<η we obtain a Good_{n,m} family W_i on Θ_i of size at most Θ_i, with the stronger size <T_{i,2} at zero and every successor. At zero the original proof is unaffected. At h∈S the hypothesis of CHSC's inaccessible Cohen calculation holds for this n,m because every previous admissible stack length is covered by the cofinal sequence of earlier Good families. These estimates on lengths <h hold already just before A_h and are unchanged afterward by <h-closure and strong limit coding. More explicitly, the count of possible stacks, strategy tables and finite lists at any fixed γ<h gives codes of length <h. Also Θ_h≥h^{+(n−1)} by the preserved local scale cardinals strictly between h and Θ_h. CHSC gives the fair estimate on Θ_h. Its proof in fact produces a family of size ≤Θ_h, needed here. Fix a dense family A of size ≤h from its first factor, and use as the other candidates all copies of the generic second-factor stack indexed by h^{+(n−1)}. Every losing deal in the proof uses only this union. A purported contrary list on the union can also be extended arbitrarily to all stacks and tested by the same proof, with the same candidates. Thus W_h has the required size. Later factors do not alter it or its estimate.

At a nonexceptional proper limit t discard an initial segment through the largest h<t in S when one exists. All remaining limit calls of the FHG transfer are singular. Formally one may reindex the remaining interval by its order type, beginning at an index r₀ past the discarded segment. For any positive reindexed r, its earlier supremum is the original earlier supremum at r₀+r. At its new index zero the weaker exponent ω is enough. All scale lengths and endpoint calculations remain valid by the preceding count. The original singular transfer therefore applies on this tail.

Here is the verification at successors. On a cone fix the normal values at 0,i,i+1 and all h∈S with h≤i. In the FHG intermediate model M_i the remaining orders originally factor as
\[
  Q_i \times R_i,\qquad
  Q_i=\operatorname{Fn}_{<\Theta_i^+}(\Theta_{i+1},\Theta_i),
  \qquad R_i=P_i\times\mathcal D_{b_i}(\Theta_{i+1})\times F.
\]
Here and throughout, fixed parameters allow the indicated cone versions. In M_i, writing γ=Θ_i⁺, the first factor is <γ-closed with 2^{Θ_i}=γ and the second is γ-cc. The finite iteration of A_h for h≤i can be included in R_i. Indeed, if R' is the current γ-cc lower forcing, the decision fact of the FHG successor lemma shows that over the R'-extension the Q_i factor adds no sequences of ground ordinals of length ≤Θ_i. Consequently A_h is the same order in that lower extension as after the product, since h≤Θ_i and Θ_h≤Θ_i. Its γ-cc in the lower extension follows, for instance, from its h⁺-cc and the inaccessibility of h there. These properties follow in the lower extension by the same no-new-sequences observation and the calculation in the full extension. The lower forcing R'*A_h is γ-cc. A name for a lower condition can be taken to depend only on R', giving the product presentation Q_i×(R'*A_h), and induction proves the assertion. This argument needs neither that all lower names were present before R_i nor that the single order A_h was originally computed in the ground.

Every h∈S with h>i is strictly greater than i+1, and Θ_{i+1}<h. The corresponding later factors add no code for a new deal, family of size Θ_{i+1}, or strategy on this length by strong limit coding. The previous family of size ≤Θ_i has a code of length Θ_i and so already exists in the augmented lower extension, where its Good property holds by downward absoluteness. The original successor transfer gives the required family, with the same bound below κ_i<T_{i+1,2}. This completes the induction. For n=1 the ordinary finite averaging argument suffices on the full stack space, so no induction is needed.

Finally pass to V_η of the extension. Every relevant game and its strategy tables at a fixed smaller length are absolute to this rank, and the Θ_i are cofinal in η. This proves the claim.

**Scope.** This argument gives models for arbitrary fixed finite d. It does not assert that a single such model has internally infinitely many inaccessibles. In particular the limiting case of an inaccessible with unboundedly many inaccessible predecessors requires another argument. The finite iteration cannot simply be replaced by a full-support product at a singular accumulation point.

## A regular-limit transfer without adding Cohen subsets

This independent combinatorial result has top **position** cardinal K. It removes the need for a final extra Cohen forcing at a single regular endpoint where one only wants to play at K.

**Hypotheses.** Suppose K is strongly inaccessible, ⟨κ_i : i<K⟩ is strictly increasing cofinal in K, λ_i is its earlier supremum (λ₀=ω), and the local position cardinals Θ_i and maps
\[
  h_{i,e}^{u}:\Theta_{i+1}\longrightarrow T_{i,e}
  \quad(u<T_{i,e})
\]
have the FHG singular-transfer hypotheses at indices below K on a tail. In particular, every nonzero limit t<K on that tail has λ_t singular strong limit and Θ_t=2^{λ_t}, Θ_i^{λ_i}=Θ_i, and λ_i<T_{i,e}<Θ_i<κ_i with the T_{i,e} regular. For each seat e there is a scale of length Λ_e in the product of the T_{i,e}, modulo bounded sets. The lengths are distinct regular cardinals greater than K. Cofinally many i have Good families W_i on Θ_i of size less than every T_{i,e}.

**Conclusion.** There is a Good family on K of size at most max_e Λ_e. The same argument permits any fixed upper bound on the average score in place of the fair bound, provided it holds for each earlier W_i.

**Construction.** Discard the indicated bounded segment. For each Λ_e take S_e to be all δ<Λ_e of cofinality ω and fix a strictly increasing cofinal sequence U_δ of length ω in δ. List all finite subsets of Λ_e in length Λ_e as a_γ. Intersect S_e with the club of δ closed under a fixed coding of finite subsets by their indices. Every proper initial segment of U_δ has a code <δ. A plan P is a finitely supported assignment of labels from Λ_e to finite binary strings as in FHG, with P₀,P₁ the two subplans. There are countably many plans on any countable set of labels.

We define L^P_{t,i}(x)∈Θ_i for i≤t<K and x∈Θ_t. Change the original definition by tagging each result in Θ_i with its case, using a fixed injection of 3×Θ_i into Θ_i. Write J_i for this injection.

* If t=i, return J_i(0,x).
* If t=r+1>i, return
\[
 J_i\left(1,L^{P_0}_{r,i}\big(h^{f^e_{P(\varnothing)}(r)}_{r,e}(x)\big)\right).
\]
* At a limit t>i, choose d=d(t,i)=max(i,ℓ_t) as in FHG with cf(t)<λ_{ℓ_t}. For this (t,i) choose a cofinal sequence of ranks b(t,i,ξ)∈[d,t), ξ<cf(t), and an injective encoding x↦(x_ξ) with x_ξ∈Θ_{b(t,i,ξ)}. The usual restriction coding works, taking the ranks sufficiently large. For each d fix a single injection B_d into Θ_d of the disjoint union of the vector spaces {}^ρΘ_d for all ordinals ρ≤λ_d. This exists by the packing equality. In particular this packing records length and is common to **all** upper calls that use the same d. Return
\[
 J_i\left(2,L^{P_1}_{d,i}\left(B_d\left(
      (L^{P_0}_{b(t,i,\xi),d}(x_\xi))_{\xi<\operatorname{cf}t}
      \right)\right)\right).
\]

For each x<K start its evaluation at the least t=t(x,i)≥i for which x<Θ_t. Such t exists since the Θ_t are cofinal in K. For each δ∈S_e pack the evaluations over all plans on U_δ into a single F_i^{e,δ}(x)∈Θ_i. Use the candidate stacks w∘F_i^{e,δ} over the earlier Good families, seats and labels. Their number is at most max_e Λ_e.

**Thresholds.** For fixed labels of the other seats and fixed list, the actual requested positions X_i for seat e, over all visible W_i choices, have cardinality at most max(ω,|W_i|). For each finite set of labels a_γ, collect the incoming arguments at every successor hash rank r across the plans on that set, all i≤r and x∈X_i, starting each at its own t(x,i). The arity proof is unchanged. A single evaluation uses the rank r hash at most λ_r times, regardless of the starting rank. In a limit call with d>r only the post-packing recursion can reach r, and for d≤r only the parallel symbol calls can, with their number ≤λ_d≤λ_r. Thus fewer than T_{r,e} inputs are collected at r. Write b_γ(r)<T_{r,e} for a sufficient threshold and choose H_e(γ) with b_γ eventually strictly below f^e_{H_e(γ)}.

Choose δ_e in decreasing order of Λ_e, intersecting the clubs of closure under all H_e from the as yet unspecified smaller labels. As in FHG there are fewer than Λ_e such tuples. For the final labels and each finite initial segment of the corresponding ladder, some higher ladder point β dominates the threshold for its code, eventually in r. There are countably many such statements, so their cutoffs have a common bound <K by regularity. This avoids any need for a ladder longer than K. Fix a Good i above this bound. At any r≥i and for any current finite plan on the relevant ladder one may now choose a label from that ladder making the local hash injective on all its current incoming arguments.

**Separation of unequal ranks.** For the pair of computations starting at x≠y in X_i, use the stronger induction that two distinct pairs (t,x) and (u,y), with a common bottom i, can be separated by choices inside the designated, still unassigned subplan. Here x and y are the incoming symbols and the relevant evaluations are calls arising in the original two computations. Induct on max(t,u).

* Unequal cases are separated by their tags. For two identity cases use the distinct inputs.
* For two successor cases, if the ranks agree, choose the current hash label to preserve the difference of their inputs. If the ranks differ, the child ranks already differ, regardless of the current label. The first child can now separate the two distinct pairs.
* For two limit cases let d,d' be their post-packing ranks. If these differ there is no obligation on the parallel first child. Freeze it and use induction on the post-packing pair. If d=d' and the lengths differ the common packing already distinguishes the resulting symbols. If d=d' and the lengths agree, then at some coordinate the rank-symbol pairs differ. Indeed the two cofinal rank sequences have different suprema if t≠u, and for t=u the symbol encoding is injective. At this coordinate the first child gives distinct values by induction. Freeze that whole child. The common packing preserves the difference, and induction in the disjoint second child then preserves it down to i.

Every selected recursive comparison has strictly smaller maximum rank. Only finitely many labels are prescribed and each later choice leaves already fixed incoming symbols unchanged. This follows from the same child-order rule as in FHG. Therefore one of the packed plans separates the original positions, simultaneously giving injectivity of F_i^{e,δ_e} on X_i for each e. The pullback game on W_i is legal and has identical scores, proving the conclusion.

**Application.** In the GCH construction with η the least inaccessible limit of strongs, choose an inaccessible ceiling B>η and a system of length η at this ceiling, using the same strongs and anticipating the larger parameter. This application assumes the availability of such a B. The scale calculation then has exactly its stated hypothesis B>λ=η. The adjacent preservation and top regularity proof still apply since the branching bounds use only the critical points. The independent ccc F preserves the scales. Thus there is a fair family at the inaccessible η in that extension without any last-stage η-Cohen forcing. Alternatively the same transfer applies at any one of the proper regular cuts h∈S above, before forcing with A_h and after the earlier finitely many A's, by discarding their bounded initial segment. The new family at h alone does not carry the subsequent successor proof, which requires a family on Θ_h.

## Why the finite iteration does not immediately generalize

Here is a precise collapse test for a tempting extra forcing. In a model with singular strong limit K of cofinality ρ, take an increasing cofinal sequence of regular cardinals h_j<K for j<ρ with ρ<h₀. Suppose there is a family D cofinal in ∏_j h_j modulo bounded sets. Force with the full-support product of the partial binary functions on h_j of domain size <h_j. Choose μ_j<h_j cofinal in K and at coordinate j partition h_j into h_j many disjoint blocks each of size μ_j. For any condition, the indices of blocks it touches at coordinate j are bounded below h_j. Given any ground X⊂K, choose d∈D eventually strictly above these bounds (increase the bounding function first). On a tail the blocks indexed by d(j) are untouched. Extend simultaneously on all these blocks to write X restricted to μ_j. In the extension the tail readings at (d,j₀) recover X. Thus the ground power set of K has size at most |D×ρ| in that extension. In particular if |D|<2^K in the ground, this product collapses the ground 2^K. This does not prove that every iteration fails, but illustrates why the finite proof supplies no unrestricted support rule.

## Positive theorem for almost strong compactness

This argument uses the pcf and row lemmas of *strong_pcf.tex*. The first uses Shelah's [Guide, Note 6.7(B)](https://shelah.logic.at/files/224013/E12.pdf#page=18) and [Cardinal Arithmetic, Chapter II, Claim 1.5A](https://shelah.logic.at/files/94577/355.pdf#page=10). In particular the cofinality θ below is uncountable. For the local terminology see [Goldberg, Definitions 2.17–2.18](https://arxiv.org/pdf/2007.04812#page=8).

**Theorem.** Let κ be an uncountable limit cardinal. Let λ>κ be a singular strong limit of regular cofinality θ with ω<θ<κ. Suppose for every uncountable cardinal τ<κ there is a τ-complete fine ultrafilter on [λ]^{<κ}. For each cardinal 0<m<κ and every γ<κ, there is a singular strong limit L of cofinality θ with γ<L<κ and Win_m(L). In particular every almost strongly compact limit cardinal has Win_m(κ) for every 0<m<κ, by taking λ equal to the θ-th iterate of beth starting from κ.

**A useful stronger conclusion.** For all sufficiently large τ<κ, each τ-complete fine ultrafilter on [λ]^{<κ} has ultrapower M with the ordinal equality
\[
                        (2^\lambda)^M=(\lambda^+)^V.
\]
The proof first excludes arbitrarily high completeness among exceptions, without assuming the failure of a game. This sharpening is independent of m and γ.

**Setup.** Let δ=(λ⁺)^V. For any of the stated ultrafilters let j:V→M denote its transitive ultrapower. The identity seed a contains j″λ and has internal cardinality below j(κ), so j(κ)>λ. Hence τ≤crit(j)≤κ. A critical point is measurable, by deriving the measure from the critical point itself. In particular κ is strong limit, since either it is measurable or the critical points are unbounded in κ. Given any such ultrafilter with τ>θ, the map
\[
     x\longmapsto\{\alpha<\delta:e(\alpha)\in{}^\theta x\},
     \qquad e:\delta\hookrightarrow{}^\theta\lambda ,
\]
pushes it to a τ-complete fine ultrafilter on [δ]^{<κ}. The injection exists since λ^θ=2^λ. The image of each x has size at most |x|^θ<κ, and for any fixed α the θ coordinates of e(α) belong to x on a measure-one set by fineness and completeness.

We shall use the following elementary compactness observation. For any family (B_α : α<δ) of nonempty sets, each of size at most σ<κ, if every subfamily on <κ indices has a transversal then the whole family does. Choose a fine ultrafilter on [δ]^{<κ} of completeness >σ, available by the preceding paragraph. For each w in its domain choose a transversal t_w on w. Define t(α) to be the unique value t_w(α) attained on a measure-one set. Existence follows from fineness and completeness and uniqueness from the ultrafilter property. For two different indices the two corresponding measure-one sets intersect, giving distinct chosen values.

**The internal-power claim.** For any j with critical point μ>θ, M contains all θ-sequences of ordinals from V. Thus λ stays singular of cofinality θ and remains strong limit. The internal power equals the internal λ^θ, and the latter counts every ground θ-sequence from λ, so the internal power ordinal is at least δ.

Suppose for contradiction that there are counterexamples to the equality of arbitrarily high completeness. For each i<κ choose such an ultrapower j_i:V→M_i with critical point greater than max(θ,|i|). Write its internal power as η_i>δ. The ordinal δ is regular in M_i. By the pcf lemma in M_i there is a family
\[
         (A^i_\alpha:\alpha<\delta),\qquad
         A^i_\alpha\subseteq\lambda,\quad |A^i_\alpha|\le\theta ,
\]
every subfamily on at most λ indices in M_i having a transversal. In V the family is free on every set of ≤|i| indices, because an enumeration of that length is in M_i by ultrapower closure. All the families may be selected in V by choice from the corresponding sets of witnesses.

**Singular κ.** Choose an increasing cofinal sequence (i_s : s<cf κ) of infinite cardinals below κ. Form
\[
              B_\alpha=\bigcup_{s<\operatorname{cf}\kappa}
                        \{s\}\times A^{i_s}_\alpha.
\]
Every B_α has size at most max(cf κ,θ)<κ and lies in cf κ × λ. Every set of <κ indices admits a transversal using one sufficiently late tag. Even κ many indices can be handled by partitioning them into pieces of sizes ≤i_s and using tag s on piece s. Compactness gives a global transversal and hence an injection of δ into cf κ × λ, a contradiction.

**Regular κ.** Push a fine ultrafilter of completeness >θ on [λ]^{<κ} to a uniform θ⁺-complete ultrafilter W on κ by x↦sup(x∩κ). Regularity guarantees that each supremum is below κ. Fineness gives all tails, hence uniformity. Put
\[
 C=({}^\kappa\lambda)/W,\qquad
 B_\alpha=\{[g]_W\in C:\{i:g(i)\in A^i_\alpha\}\in W\}.
\]
Each B_α has size at most θ. Fix enumerations of all the nonempty A^i_α in length θ with repetitions. Any representative g as above agrees on a measure-one set with one fixed column of those enumerations, by θ⁺-completeness. Also |C|=λ. Every g:κ→λ is bounded modulo W by some member of a fixed θ-term cofinal sequence in λ, again by θ⁺-completeness. For each bound β<λ there are at most |β|^κ<λ possibilities for functions taking values below it, by the strong limit property. The union over θ bounds has cardinality at most λ and all constant functions give the reverse inequality.

For any w⊂δ of size <κ, choose on every sufficiently late i a transversal of the sets A^i_α for α∈w. Each α now has a function recording its chosen value at those i, with arbitrary defaults earlier. These functions give pairwise different W-classes in the respective B_α, since any two values are distinct on a tail. Again the local result even holds for |w|=κ, by enumerating w and using its first i indices at step i. Compactness now gives an injection of δ into C, impossible.

This proves the asserted eventual equality for both cases.

**Reflection.** Choose a fine measure from the theorem of completeness high enough to give the equality and with critical point greater than max(θ,m,γ), using a successor cardinal below κ greater than all three ordinals. In its ultrapower M the stacks of length λ have a list of ordinal length δ. Every proper segment of the list has cardinality ≤λ externally. The column argument of *strong_pcf.tex* constructs in V a θ-row of m-element homogeneous sets eventually serving each stack of this segment. Each individual m-set, and then the row, belongs to M by closure. Choice inside M supplies all the rows. The two-maxima lemma gives Win_m(λ) in M. The witness λ is strictly between j(γ)=γ and j(κ) and has cofinality j(θ)=θ. Elementarity gives the desired witness in V.

**Successors.** If κ=μ⁺ satisfies the same fine-measure hypothesis and μ is uncountable, taking τ=μ gives a fine measure whose critical point is μ, since κ is not measurable. Such an ultrapower is closed under μ-sequences as well. For a list ⟨[f_i] : i<μ⟩ use the class of the pointwise sequence and restrict the resulting list of length j(μ) to μ. Thus the internal free family in the argument above is already free on every set of <κ indices. For θ,m<μ the same compactness argument applies directly, since μ is measurable and |x|^θ≤μ^θ=μ for x∈[λ]^{<κ}. The reflected witness is below κ for fixed parameters below μ. No assertion for m=μ follows by this argument.

## Separating the two uses of completeness

The compactness needed for a global transversal may come from a different source than the embedding used to produce the internal family. A cardinal ρ is tall in the sense of [Hamkins, Tall cardinals](https://onlinelibrary.wiley.com/doi/10.1002/malq.200710084) if it has elementary embeddings j with critical point ρ, arbitrarily large j(ρ), and transitive target M closed under ρ-sequences from V.

**Corollary.** Let κ be uncountable regular and λ>κ singular strong limit of cofinality ω₁. Suppose that there is a countably complete fine ultrafilter on [λ⁺]^{<κ}. Suppose also that either κ is tall or κ is a limit of tall cardinals. Then for every 0<m<κ the winning singular strong limits of cofinality ω₁ for m guesses are unbounded below κ. Thus the result holds for regular ω₁-strongly compact cardinals which are tall or limits of tall cardinals. Only embeddings reaching past λ are needed.

**Proof.** The fine ultrafilter is automatically ω₂-complete. Its well-founded ultrapower has measurable critical point, so it fixes all ordinals up to ω₁. Intersections of ω₁ measure-one sets contain the identity seed after taking images. Hence the small-set transversal compactness above holds for sets of size ≤ω₁. Its projection by x↦sup(x∩κ) is a uniform ω₂-complete W on κ.

Fix m and γ<κ. In the tall case take an embedding j of critical point κ with j(κ)>λ and κ-closed target M. If its internal power exceeds λ⁺ of V, its internal family from the pcf lemma is free on all external sets of <κ indices by closure. Small-set compactness gives a contradiction. The row argument then reflects a witness above γ.

In the limit case for each i<κ choose such an embedding with critical point ρ_i strictly between max(γ,m,ω₁,i) and κ and j_i(ρ_i)>λ. A single embedding with internal power ≤λ⁺ suffices, by rows and reflection below ρ_i. Otherwise all embeddings yield families A^i_α as in the regular case of the preceding theorem and the same W-combination contradicts compactness. Choices here may be taken from the sets of families satisfying the indicated external freeness requirements. In particular no choice over a proper class of embeddings is necessary.

A singular limit of tall cardinals is likewise covered when the available fine measure has completeness strictly above max(cf κ,ω₁), using disjoint tags in place of W.
