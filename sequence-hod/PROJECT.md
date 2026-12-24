# Project scope · Under large cardinals, $\mathrm{HOD}_{\mathrm{Ord}^\omega}$ is locally arbitrary

Which first-order sentences can hold in a rank of the sets hereditarily definable from countable sequences of ordinals? The main targets compare the consistency strength of such assertions. The local results specify which sets and which presentations can be retained in a realization.

**Release 1.1.0** belongs in `sequence-hod/` of `elliotglazer/astra-6-3-math` at tag `sequence-hod-v1.1.0`. The [manuscript](manuscript/sequence-hod.pdf) and its [TeX source](manuscript/sequence-hod.tex) give the proofs. Identifiers below are TeX labels. The [claim inventory](verification/CLAIMS.md), [source checks](verification/SOURCES.md), [release record](verification/RELEASE.md) and [research handoff](RESEARCH.md) accompany the paper publicly.

The verification standard is **Protocol_A tracked author verification**. Mathematical inputs are arguments in the manuscript and identified published results with checked applications. No essential computation or software oracle enters the proof. Typesetting and file checks serve reproducibility. Public materials exclude private communications, confidential data and third-party texts without redistribution rights.

## Statements and conventions

Fix any first-order sentence $\sigma$ of set theory. In the model making the assertion, let $R=R_\sigma$ mean that $(V_\alpha,\in)\models\sigma$ for some ordinal $\alpha$ with $V_\alpha\ne\varnothing$. Comparisons are for each fixed sentence. Consistency implications use translations of finite proofs. Class assertions are read formula by formula.

* In $U$, write $H^U=\mathrm{HOD}_{\mathrm{Ord}^{\omega}}^U$. Then $x\in H^U$ exactly when each member of $\mathrm{TC}(\{x\})$, including $x$, is uniquely definable in $U$ from finitely many ordinals and one stream $\omega\to\mathrm{Ord}$ of $U$. The stream may vary from member to member. Write $H$ for the current model's class. Ordinary $\mathrm{HOD}$ uses ordinals alone and $\mathrm{HOD}_p$ allows one fixed additional set parameter.
* $\mathrm{CM},\mathrm{CW},\mathrm{CS}$ mean unboundedly many measurable, Woodin and strong cardinals respectively. Measurability requires a nonprincipal ultrafilter on an uncountable cardinal closed under intersections of every smaller ordinal length. Put $T_0=\mathrm{ZF}+\mathrm{DC}+\mathrm{CM}$.
* $\mathrm{SVC}(X)$ says every nonempty set is a surjective image of $\eta\times X$ for some ordinal $\eta$. Write $\mathrm{SVC}$ for existence of such an $X$ and $\mathrm{KW}$ for $\mathsf{KW}^{*,\omega}_1$, the analogous surjection assertion from $\mu^\omega$ for some ordinal $\mu$. All power sets and function spaces are internal.
* $\Psi_\sigma$ asks for a set forcing, an automorphism group, a normal filter of subgroups and a condition forcing $\mathrm{DC}+R$ in the interpretation by hereditarily symmetric names. This interpretation satisfies ZF. $D$ is a symmetric ground of $M$ if $M$ is a symmetric interpretation in some set extension of $D$. It is an ordinary ground if $M$ itself is a set-generic extension of $D$. Either ground may lack choice. $D(a)$ is the least inner ZF model containing $D$ and $a$.

## Four rank comparisons

**Measurables** (`M:external`, `M:internal`, `M:simultaneous`). Prove equiconsistency of $E_1,E_2,E_3$ and separately of $E_3,I$.

$$
\begin{aligned}
E_1 &= \mathrm{ZFC}+\mathrm{CM}+[H\models R],\\
E_2 &= \mathrm{ZFC}+\mathrm{GCH}+\mathrm{CM}+[H\models\mathrm{SVC}+\mathrm{CM}+R],\\
E_3 &= T_0+R,\\
I &= T_0+R+[V=H].
\end{aligned}
$$

The strength of $E_3$ must also suffice for $E_2$ with $\exists p\,(V=\mathrm{HOD}_p)$ outside, $H$ a ground of $V$ and $H\models [V=H]$ internally.

**Woodin and strong cardinals** (`M:woodin`, `M:strong`). For each $T\in\{\mathrm{CW},\mathrm{CS}\}$ separately, prove equiconsistency of

$$
\begin{aligned}
A_1(T)&=\mathrm{ZFC}+T+[H\models R],\\
A_2(T)&=\mathrm{ZFC}+T+\Psi_\sigma,\\
A_3(T)&=A_1(T)+\mathrm{GCH}+[H\text{ is a symmetric ground of }V].
\end{aligned}
$$

In $A_2$, $T$ is required in the choice ground. For the reversal (`Hmodel`, `Htransfer`), given $U\models\mathrm{ZFC}+T$, ordinals $\lambda,\zeta$ and $q\subseteq\lambda$ in $U$, obtain a transitive $N\models\mathrm{ZFC}+T$ definable from $q$ and ordinals, with $q\in N\subseteq\mathrm{HOD}_q^U$. Its height is all ordinals or a $U$-inaccessible above $\max(\lambda,\zeta)$. The witness to the $\Sigma_2$ test for $\Psi_\sigma$ is represented by a pointed membership relation on an ordinal, retaining its field.

## The local power theorem

In `A:power` let $N\models\mathrm{ZF}+\mathrm{DC}+\mathrm{SVC}(X)$, $X\ne\varnothing$. Prescribe any measurable $\lambda$ of $N$. Require in $N$ that there is no injection $\lambda\to\mathcal P(X)$. As an alternative to this injection bound take $X=V_\alpha^N$ for a nonzero limit $\alpha$ and require $\Theta^N(X)\le\lambda$, where $\Theta$ is the least nonzero ordinal onto which $X$ does not map. Iterate $\mathcal P$ from stage zero $X$, taking the union of all earlier stages at each nonzero limit.

Require a single set symmetric system over $N$ giving all six conclusions.

1. $N\subseteq M\models\mathrm{ZF}+\mathrm{DC}$, with the same $\mathcal P^\gamma(X)$ for every $\gamma\le\lambda$ and the same $V_\lambda$.
2. In $M$, $\lambda$ remains a cardinal and $\mathcal P^{\lambda+1}(X)$ and $\lambda^\omega$ admit surjections each way. There are a nonempty family $Q\subseteq\lambda^\omega$ of strictly increasing cofinal streams and a surjection $F:Q\to X$ with $M=N(Q,F)$.
3. $M\models\mathrm{SVC}(Q^{<\omega})+\mathrm{KW}$.
4. A choice set extension $W$ of $N$ contains $M$ and adds no countable lists from $Y=((\omega\times X)^\omega)^N$. Every $W$-countable subfamily of $Q$ is covered by a subset of $Q$ in $M$ wellorderable there.
5. One $A\in M$, $A\subseteq\mu^\omega$ for some ordinal $\mu\ge\lambda$, gives $M=N(A)=D(A)$ for every inner $D\subseteq N$ with $N=D(X)$. For transitive $X$ allow $\mu=\lambda$.
6. If $N\models\mathrm{CM}$ then $M\models\mathrm{CM}$.

## Rank and model realization

All rank transfers allow any prescribed ordinal $\alpha$, including zero.

* `D:real`. In $\mathrm{ZF}+\mathrm{CM}$, uniformly in each real $r$, obtain a choice inner model $C_r$ containing $r$ with unbounded measurables, each with a unique normal measure. Within one universe the model depends only on the Turing degree and satisfies $C_r=\mathrm{HOD}^{C_r}_r$. For $D=\mathrm{HOD}^{C_r}$, require $C_r=D(r)=D[g]$ by forcing of $D$-size below every measurable of $C_r$, each still measurable in $D$.
* `C:rank`, `C:prep`, `C:enlarge`. In $U\models\mathrm{ZFC}+\mathrm{CM}$ find an inner $N\subseteq H^U$ satisfying $T_0+\mathrm{SVC}$ agreeing with $H^U$ on $V_\alpha$ and its power set. Starting from any $V\models T_0$, obtain in a set extension a model $M=D(A)$ of $T_0+\mathrm{SVC}+\mathrm{KW}$ retaining these two sets of $V$, with $A$ a set of streams and $D\models\mathrm{ZFC}+\mathrm{CM}$ a symmetric ground. If $V\models\mathrm{SVC}$, one can retain $V\subseteq M$.
* `E:external`, `F:realize`. For any $M\models T_0+\mathrm{SVC}+\mathrm{KW}$ obtain an outer $U\models\mathrm{ZFC}+\mathrm{GCH}+\mathrm{CM}$ with $M\subseteq H^U\models\mathrm{SVC}+\mathrm{CM}$ and $V_\alpha^{H^U}=V_\alpha^M$. For any set-symmetric $M\models\mathrm{DC}$ over $D\models\mathrm{ZFC}+\mathrm{CM}$ obtain the rank equality in a set extension $U\models\mathrm{ZFC}+\mathrm{CM}$ of $D$ in a common outer universe, with GCH available if $D$ has eventual GCH. Whole-model equalities have the additional presentation hypotheses of `E:exact` or `F:exact`.

## General comparison and its hypotheses

For a fixed first-order cardinal property let $C$ assert unbounded occurrence. Assume the following uniformly in choice universes (`G-criteria`).

1. **C1.** Each instance is measurable or a limit of measurables.
2. **C2.** At every ground cardinal $\kappa$, forcing of ground size below $\kappa$ preserves and reflects the property at $\kappa$.
3. **C3.** From every ground with $C$, for every ordinal $\rho$, definable tame class forcing with set parameters allowed can preserve $V_\rho$ and give $C$, $V=\mathrm{HOD}$ and eventual GCH.

Under these hypotheses prove equiconsistency of the following four theories (`F:general`).

$$
\begin{aligned}
T_{\rm sym}&=\mathrm{ZFC}+C+\Psi_\sigma,\\
T_{\rm ord}&=T_{\rm sym}+[V=\mathrm{HOD}],\\
T_{\rm par}&=\mathrm{ZFC}+C+\mathrm{GCH}+\exists p\,(V=\mathrm{HOD}_p)+[H\models R],\\
T_{\rm in}&=\mathrm{ZF}+\mathrm{DC}+R+[\mathrm{HOD}\models C].
\end{aligned}
$$

Each gives a consistency implication to $T_{\rm rank}=\mathrm{ZFC}+C+[H\models R]$. The general assertion without further assumptions is one-way. Corollary 13.7 additionally proves $\mathrm{Con}(T_{\rm rank}+\text{the }\Omega\text{ conjecture})\Rightarrow\mathrm{Con}(T_{\rm sym})$ when $C$ gives unbounded Woodins and is preserved by set forcing. This includes the stated case of limits of Woodins under C1–C3. The conjecture is in the same starting model as the rank assertion. No preservation of consistency strength on adjoining it is claimed. These comparisons also hold on removing eventual GCH from C3 and GCH from $T_{\rm par}$ together. With C1 and C2 alone, this weakened $T_{\rm par}$ is equiconsistent with $T_{\rm sym}+\exists p\,(V=\mathrm{HOD}_p)$. For the implication from $T_{\rm sym}$ to $T_{\rm rank}$ it suffices that $C$ entails $\mathrm{CM}$ over ZFC and persists under set forcing (`F:short`).

Verify C1–C3 for measurability, Woodinness, strongness, supercompactness, ordinary extendibility and $C^{(n)}$-extendibility for each fixed $n\ge1$ (`G-small`, `G-prepare`, `G-extendible`). For critical points in the $I_3,I_1,I_0$ formulations of `G-rank` the targets are $\Sigma_2$ definitions, C1 and C3. An application of `F:general` to these properties would additionally require C2.

For a $\Sigma_2$ property whose unbounded occurrence persists under set forcing, `G-local` targets C3 without eventual GCH. Full C3 here assumes a definable tame preparation preserving any prescribed rank and giving $C$ and eventual GCH. `G-VP` treats the first-order Vopěnka scheme with set parameters, its equivalence to unbounded $C^{(n)}$-extendibles at every fixed positive degree, two-way transfer by set forcing and a common preparation.

## One projection and structural validity

**`J:projection`.** Under C1–C3 the consistency strength of $T_{\rm par}$ is unchanged by requiring $H$ to be a ground of $V$ and

$$
H\models R+\mathrm{DC}+\mathrm{CM}+\mathrm{SVC}+\mathrm{KW}+[V=H]+\mathsf{An}.
$$

In the asserting model, $\mathsf{An}$ requires for every ordinal $\lambda$ and every family $Z\subseteq\mathcal P(\lambda)$ an ordinal $\tau$ and a well-founded Boolean code $c$ such that

$$
\forall x\subseteq\lambda\quad
\left(x\in Z\ \longleftrightarrow\ \exists w\subseteq\tau\ [c(x,w)=1]\right).
$$

Both $\tau$ and $c$ may depend on $\lambda,Z$. Nodes are wellorderable, leaves test individual bits or constants, and operations are complement and wellordered union.

**`C:atoms`, `J:structure`.** For each full second-order sentence in a finite signature, validity over all set-sized structures is a $\Pi_2$ assertion with the same provability in

$$
\begin{gathered}
(\mathrm{ZF}-\text{Foundation})+\mathrm{DC}+\mathrm{CM},\qquad T_0,\qquad
T_0+\mathrm{SVC}+\mathrm{KW},\\
T_0+\mathrm{SVC}+\mathrm{KW}+[V=H]+\mathsf{An}.
\end{gathered}
$$

On a domain $S$, each arity $m$ uses the full relation sort $\mathcal P(S^m)$, with $S^0$ a singleton. There is no restriction on quantifier alternation.

## The Chang model

In $U\models\mathrm{ZFC}$ take $C=L(\mathrm{Ord}^\omega)^U$, the least transitive inner model of ZF containing all ambient streams. Use $C_\gamma$ for a construction stage. For a full choice rank write $W=V_\lambda^C\models\mathrm{ZFC}$.

* **Global assertion.** If $U\models\mathrm{CM}$ then $C\models\neg\mathrm{SVC}$, ruling out the substitution of $C$ for $H$ in $E_2$. Above uncountably many ambient measurables the full stream space on an ordinal has no wellorder in $C$.
* **Ranks.** If $W$ has uncountably many measurables below a cardinal $\tau$ there and $W\models|\tau^\omega|=\tau$, show that $|\lambda|^U=|\tau|^U$. For any measurable $\kappa$ in $W$ show that $|\lambda|^U=|(\kappa^+)^W|^U=|(2^\kappa)^W|^U$. If $|\kappa|^U<|\lambda|^U$, require $2^\kappa=\kappa^+$ in $W$ and agreement with the ambient successor of $|\kappa|^U$.
* **Selection.** For each normal measure $\mu$ on $\kappa$ in $W$, let $\beta$ be the first ordinal such that some $\kappa$-indexed family of nonempty subsets of $\beta^\omega$ in $C$ has no selector in $C$ on any member of $\mu$. Prove existence, $\lambda\le\beta<((2^{|\kappa|})^+)^U$, and that $\beta$ is a singular cardinal of $C$ with cofinality $\omega$ or $\kappa$ there.
* **A strong-cardinal sentence.** Let $\sigma_{\rm str}$ assert that some $V_\lambda$ satisfies $\mathrm{ZFC}+\mathrm{CS}$ with a strictly larger limit ordinal present. Prove the restrictions above on a witness in a rank of $C$. From ZFC with unbounded strong cardinals and an inaccessible limit of strong cardinals derive the consistency implication to $E_3(\sigma_{\rm str})$.

These are the targets of [K01–K12](research/K-ledger.md). The size equalities alone give no contradiction when cardinals of the rank have the same size in $U$. Sections 25–35 give an obstruction independent of those equalities.

## Chang rank separation

Write $E_1^C(\sigma)=\mathrm{ZFC}+\mathrm{CM}+[C\models R_\sigma]$. There is no SVC assumption in this comparison. Define $\mathsf J$ by asking for a witness in the sense of Hsystem at $(\kappa,\rho)$, where $\rho$ is the first inaccessible above $\kappa$. This is one normalized, coherent system of $\kappa$-complete ultrafilters on finite tuples, with simultaneous countable completeness. Its ultrapower $j:W\to Q$ satisfies $j(\kappa)>\rho$ and $V_\rho^W\subseteq Q$. The tests of Hbounded express this in first-order set theory.

* **The diagram.** Use L:lists, L:formula and L:code for the finite syntactic specification of the test $P_0(p)$ on a set of labels, a distinguished label, a transitive set and the function giving values on small lists. Put $P=\exists p\,P_0(p)$ and $\sigma_{\rm diag}=G\land P$. The guard $G$ asserts that there is no last ordinal, there is a least nonzero limit ordinal $w$ and there is a least nonzero ordinal which is not the range of a function on $w$. In any choice universe $U$ prove $P\leftrightarrow R_{\sigma_{\rm diag}}$ and show that no $p\in C^U$ passes the test in $U$.
* **Construction.** From $\mathsf J$ in $W$ derive $P$ in $W$ and $\mathrm{ZFC}+\mathrm{CM}+P$ in $V_\kappa^W$ at each witness. The intermediate input is the local system of ChA:local. ChE:terms supplies the presentation of L:input from that system. Only the specified finite list of formulas needs to be invariant at the full class.
* **Exclusion.** In any $U\models\mathrm{ZFC}$, no full rank of $C^U$ satisfies $\mathrm{ZFC}+\mathsf J$. In particular none satisfies $\mathrm{ZFC}+\mathrm{CS}$. No measurability assumption in $U$ is needed here.
* **Applications.** Both $E_1^C(\sigma_{\rm diag})$ and $E_1^C(\sigma_{\rm str})$ are inconsistent. Consistency of $\mathrm{ZFC}+\mathsf J$ implies that of $E_3(\sigma_{\rm diag})$. One strong cardinal with an inaccessible above it, a proper class of strong cardinals, or one Woodin cardinal each suffice for this implication. For $E_3(\sigma_{\rm str})$ use the positive bound in K:positive. The separation from consistency of $\mathrm{ZFC}+\mathrm{CM}$ alone remains open here.

See [L01–L12](research/L-ledger.md), [ChS01–ChS09](research/ChS-ledger.md) and the [supporting inventories](verification/CLAIMS.md).

## Lower bound for the diagram

Starting in $\mathrm{ZF}+\mathrm{DC}+R_{\sigma_{\rm diag}}$, obtain a transitive set model of ZFC with unboundedly many inaccessible limits of measurables. In particular the positive theory for this sentence proves the consistency of ZFC with unbounded measurables. The positive theory for the strong-cardinal sentence already requires a full rank satisfying ZFC with unbounded strong cardinals.

Write $B=\mathrm{HOD}^C$ and let $T^B$ consist of ordinals which some condition of some set forcing in $B$ forces to be measurable. Prove $T^B$ contains arbitrarily high limit points of itself. **Conditional consequence.** If a single inner model $K$ of ZFC sees every member of $T^B$ as measurable, then $K$ sees unboundedly many measurable limits of measurables. The set model construction requires no such hypothesis. See [ChU01–ChU12](research/ChU-ledger.md).

## Three variations and the scope of the appendices

Section 37 strengthens the specific lower bound without the hypothesis on $K$. Let $M$ be the measurable cardinals and iterate passage to members which are limits of members, intersecting at limit stages. Write $M_*=\{\delta\in M:\delta\in M_\delta\}$. One transitive choice set model has $M_*$ unbounded. A second has a measurable limit of members of $M_*$. No assertion about Mitchell order is needed. See [ChML](research/ChML-ledger.md).

* **Change the inner model.** The fixed external rank separation in Theorem 26.2 is relative to the consistency bounds there. Appendices A–J address the separate question of a bound for an arbitrary separating sentence. With $T_m=\mathsf{ZFC}+\mathsf{CM}$, write $E_1^C$ for the choice theory with CM asserting the rank in the Chang model. Use $A_2$ here for absence of an inner choice model with two normal measures in the Mitchell order on a common cardinal. The reverse implication to $E_3$ preserves any fixed second-order arithmetic condition, without a core agreement premise. In the forward direction require $A_2$ on both sides and preserve the same arithmetic condition. A.1 defines singularizing extensions. F.2 realizes precisely those extensions, and H.2 uses the published invariance fact in [S11](verification/SOURCES.md). Consequently, for every fixed sentence whose Chang theory is inconsistent, J.1 gives a proof in $E_3$ of $\neg A_2$ and of $\mathrm{Con}(T_m)$. If consistent, this $E_3$ cannot prove $\mathrm{Con}(T_m)\to\mathrm{Con}(E_3)$. The coding and real-test results A.4 and G.1 and the two explicitly defined sharp conventions in I.1 are separate. No assertion of a least indexed mouse is made.
* **Weaken the strength.** Appendix K gives a structural $\Pi_2$ separation for unbounded Ramseys in place of measurables over ZF with DC. Assume consistency of the corresponding choice theory. The stronger side requires only the surjection principle from individual countable word spaces. Hence the same separation holds with $V=H$.
* **Increase the length.** Appendix L takes $B=\mathsf{ZF}+\mathsf{DC}_{\omega_1}+\mathsf{CM}$. Histories of every countable ordinal length, including limit lengths, are allowed. The stronger side adds that each nonempty set is an image of some $\lambda^{\omega_1}$. It follows from hereditary definability using individual ordinal sequences of length $\omega_1$. For the fixed structural sentence $\Phi$ of L.1, $B+\mathsf{SC}_{\omega_1}$ proves $\Phi$, and $\mathrm{Con}(T_m)$ implies $B\nvdash\Phi$. Section L.4 derives the needed joint local covering properties from [S09](verification/SOURCES.md). The separation for $V=\mathrm{HOD}_{\mathrm{Ord}^{\omega_1}}$ therefore needs only the indicated consistency premise.

Both local witnesses translate to the exclusion of a rank by a fixed sentence. Neither local result asserts an external rank comparison with altered cardinal or parameter conventions. See [the inventory](verification/CLAIMS.md), [the sources](verification/SOURCES.md) and [the exact limitations](verification/FINDINGS.md).
