# Verification ledger for the rank comparisons

This ledger checks the front matter, the section “Ranks and ordinal parameters” and the section “Proofs of the rank comparisons” in the [manuscript](../manuscript/sequence-hod.pdf). The [working notes](M-notes.md) accompany these checks. Labels such as M:H are manuscript labels. The links below identify the proofs supplying each application.

## Scope and opening claims

Fix a first-order sentence $\sigma$. In a model $K$, the assertion $R_\sigma$ asks for some nonempty $(V_\alpha^K,\in)$ satisfying $\sigma$. Put $T_0=\mathsf{ZF}+\mathsf{DC}+\mathsf{CM}$. The letters $\mathsf{CM},\mathsf{CW},\mathsf{CS}$ denote unbounded occurrence of measurables, Woodins and strong cardinals respectively. All arrows here denote implications between consistency assertions. M03 describes their interpretation.

| Opening claim | Result and checks |
| --- | --- |
| Local arbitrariness at measurables, including external GCH and internal small violations of choice and unbounded measurables | M:external, M04–M05 |
| Realization of a rank in a universe satisfying its own sequence-HOD equation | M:internal and M:simultaneous, M06–M07 |
| Comparison with symmetric interpretations over choice grounds with unbounded Woodins or strongs | M:woodin and M:strong, M08–M12 |
| A receiving model above any prescribed ordinal bound | Hmodel and Htransfer, M11 |
| Power sets at a specified measurable | A:power, M14 |
| One existential projection for each family of ordinal sets | J:projection, M15 |

**M01. Definability in the opening section.** For each member of $\operatorname{TC}(\{x\})$, including $x$, allow a separate finite tuple of ordinals and a separate function $\omega\to\mathrm{Ord}$. A rank code gives the stage, formula number and parameters. Satisfaction in the set structure at that stage and uniqueness there express its value. Conversely, for a fixed defining formula, reflection of its subformulas and of existence and uniqueness puts the definition in a rank containing the parameters and the value. For this finite reflection one can iterate the bound on ranks of existential witnesses for all parameter tuples in a given rank, using Collection at each step, and take the supremum of an increasing $\omega$-sequence of such bounds. Induction on the finite list gives reflection. Thus the test defining $H$ can quantify over all codes using set satisfaction. The same argument gives the ordinal-only test. A set-like wellorder of finite ordinal codes gives the least-definition ordering in ordinary HOD. With a single fixed parameter $p$ the ordering works for $\mathrm{HOD}_p$ as well. If $V=\mathrm{HOD}_p$, restrict it to the pointed transitive closure of $p$ and code the ordinal field, membership and point by ordinals. Its unique collapse recovers $p$. This justifies using a set of ordinals as the one parameter in [F:parameter and F:base](F-ledger.md).

**M02. M:H.** In $\mathsf{ZF}+\mathsf{DC}$ the hereditary test is transitive and contains the ordinals, streams and their graph entries. Substitution combines finitely many allowed definitions into one, by packing the stream and ordinal parameters with natural-number tags. A set defined this way whose elements belong to $H$ belongs to $H$. This gives pairing, union, the internal power set $\mathcal P(x)\cap H$, and Separation and Replacement by relativization to the test of M01. Infinity, Extensionality and Foundation hold by containment of $\omega$ and transitivity. The same argument for ordinals alone, with the least-code order, gives $\mathrm{HOD}\models\mathsf{ZFC}$ and $\mathrm{HOD}\subseteq H$.

For a given countable list of members of $H$, Collection supplies a set of definition codes meeting every position. Apply dependent choice to the tree of finite successive selections from these sets to choose a code at each position. Fixed recursive addresses code all the selected formulas, ranks, finite parameters and streams in one stream. Evaluation recovers the list, and every pair on its graph has hereditary allowed definitions. Thus $H$ contains this ambient list. A serial relation on a nonempty set in $H$ is externally serial, so an ambient chain gives a chain in $H$. This proves internal DC. Uses include [C:rank](C-ledger.md), [E:exact](E-ledger.md), [F:forward and F:base](F-ledger.md) and [Hreversal](H-ledger.md).

**M03. Interpretation and agreement.** For transitive models with the same $V_\alpha$, satisfaction there agrees by induction on the fixed formula and equality of the domains of quantification. Ordinal $0$ can be protected, while a witness to $R_\sigma$ has $\alpha>0$. Every rank equality used below is at the particular chosen ordinal. In the symmetric assertion the same condition forces DC and the rank assertion. A strengthening chooses a particular ordinal for that rank by [A:forcing, A01–A02](A-ledger.md). For consistency, translate a putative finite contradiction by relativizing its formulas or using the forcing relations for its instances. The forcing theorem preserves the logical rules, and no condition forces a contradiction. Class preparations use [G-progressive, G06–G07](G-ledger.md). At set height one can use set satisfaction. At class height each fixed finite derivation uses only finitely many instances of the class argument. These translations start with ordinary consistency and require no choice of an externally well-founded model.

## Measurables

**M04. M:external, $E_1\to E_3$.** In $U\models\mathsf{ZFC}+\mathsf{CM}$ take $\alpha$ witnessing $R_\sigma$ in $H^U$. [C:rank, C01–C04](C-ledger.md) applies under precisely these ambient assumptions and gives $N\subseteq H^U$ satisfying $T_0+\mathsf{SVC}$ and $V_\alpha^N=V_\alpha^{H^U}$. By M03 this $N$ satisfies $E_3$. The measurable supply at the start is in $U$. C:rank establishes it in $N$.

**M05. M:external, $E_3\to E_2\to E_1$.** From $V\models T_0+R_\sigma$ choose $\alpha$ witnessing the rank assertion. [C:prep, C12–C15](C-ledger.md) requires only $T_0$ and the ordinal. In a set extension it supplies $M\models T_0+\mathsf{SVC}+\mathsf{KW}$ with the old $V_\alpha$. This supplies both presentation assumptions for [E:external, E16](E-ledger.md) at the same $\alpha$. We obtain
$$
 U\models\mathsf{ZFC}+\mathsf{GCH}+\mathsf{CM},\qquad
 H^U\models\mathsf{SVC}+\mathsf{CM},\qquad
 V_\alpha^{H^U}=V_\alpha^M=V_\alpha^V.
$$
M03 gives the remaining conjunct of $E_2$. Dropping GCH and the two internal requirements other than $R_\sigma$ gives $E_1$. Together with M04 this closes the first equivalence.

**M06. M:internal, $E_3\leftrightarrow I$.** Retain from C:prep in M05 the actual presentation $M=D_0(A)$, with $A$ a set of bounded ordinal streams and $D_0$ a choice symmetric ground satisfying $\mathsf{CM}$. [E:install, E13 and E16](E-ledger.md) applies since $M\models T_0+\mathsf{SVC}$. It produces a secure choice model $D^*\models\mathsf{CM}$ and $N=D^*(A)\models T_0+\mathsf{SVC}$ intermediate in a set extension of $D^*$ with $V_\alpha^N=V_\alpha^M$. Now [E:internal, E24](E-ledger.md) has a secure ground, an actual stream generator and DC in the intermediate model. Its output $K$ satisfies $T_0$, $K=H^K$ and $V_\alpha^K=V_\alpha^N$. Thus $K$ satisfies $I$. Forgetting the equation gives $E_3$.

**M07. M:simultaneous.** Keep this very $K$. The final clause of E:internal gives $K=D^*(A^*)$ in a set extension of $D^*$ with $A^*\in K$ a set of streams. The two preparations in E:install give eventual GCH in $D^*$ by E:secure. Security for the trivial extension gives $D^*=\mathrm{HOD}^{D^*}$, so the fixed-parameter assumption of [F:exact, F09–F10](F-ledger.md) holds there with the empty parameter. All the other inputs come from M06. Thus we can take
$$
 U\models\mathsf{ZFC}+\mathsf{GCH}+\mathsf{CM}+
       \exists p\,(V=\mathrm{HOD}_p),\qquad H^U=K,\qquad U=K[g]
$$
by set forcing. [F:base, F13](F-ledger.md), applied in $U$ with this single parameter, gives $\mathsf{SVC}$ in $H^U$. The internal $\mathsf{CM}$, the chosen rank and the equation $H^U=H^{H^U}$ follow from M06 and the equality of the entire models. This is the strengthened $E_2$ in the corollary. Its converse to $E_3$ follows by M04–M05. M15 uses the outside parameter together with GCH.

## Woodins and strongs

For M08–M12 fix one $T\in\{\mathsf{CW},\mathsf{CS}\}$. In $A_2$ the choice ground satisfies $T$. Its one set-symmetric system and condition witness $\Psi_\sigma$ by forcing $\mathsf{DC}+R_\sigma$ in the hereditary interpretation, which satisfies ZF by A:forcing. In $A_1$ and $A_3$ the ambient choice universe satisfies $T$. The symmetric-ground clause in $A_3$ permits a common set extension.

**M08. F:forward, $A_2\to A_1$.** Strengthen the condition in $D_0\models A_2$ as in M03. [G-small, G05](G-ledger.md) gives unbounded measurables there and preservation of $T$ by set forcing, using cardinals above the size of the order. For the resulting symmetric interpretation $N$ with DC, [F:realize, F07 and F11](F-ledger.md) gives a set extension $U$ of that same $D_0$ with $V_\alpha^{H^U}=V_\alpha^N$. This yields $A_1$.

**M09. F:forward, $A_2\to A_3$.** [F:bounded, F03](F-ledger.md) supplies a rank in $D_0$ sufficient for preservation of the full test, including the condition, DC and the specified $\alpha$. [G-prepare, G09–G15](G-ledger.md) applies since $T$ supplies unbounded inaccessibles. Both iterations can protect the same rank by choosing the delay anew in each ground. The prepared $D$ still satisfies $T$, has eventual GCH and satisfies $V=\mathrm{HOD}$. The original condition works in $D$. For its symmetric interpretation $N'$ use [F:common and F:exact, F04 and F09–F11](F-ledger.md) in order. The first gives $M=D(A)$ with a stream generator, DC, the rank of $N'$ at $\alpha$ and a full set extension of $D$ containing $M$. The second realizes $H^U=M$ in a GCH universe $U$ set generic over both $D$ and $M$. Transfer $T$ from $D$ to $U$ by G-small. Actual groundhood over $M$ supplies symmetric groundhood. Hence $A_3$ holds.

**M10. F:forward, $A_3\to A_2$.** M02 gives DC in $H=H^U$. The common extension $U[h]=H[k]$ has Choice, so the converse in [E:fresh, E12](E-ledger.md) gives SVC in $H$. By [A:ground, A09](A-ledger.md) there is an actual choice ground $D$ of $U$ contained in $H$. [C:rows, C08](C-ledger.md) gives a generator $Z$ with $H=D(Z)$ in this extension, and [A:intermediate, A05–A07](A-ledger.md) gives a symmetric presentation over $D$, allowing a common extension. The truth lemma for the conjunction yields $D\models\Psi_\sigma$. G-small applies downwards to the set-forcing pair $D\subseteq U$, giving $D\models T$. These two conclusions in the same ground yield $A_2$. Also $A_3\to A_1$ by omission.

**M11. Hmodel to Htransfer.** Work in $U\models\mathsf{ZFC}+T$ with $D=\mathrm{HOD}^U$. [Hmodel, H18–H21](H-ledger.md) takes any $q\subseteq\lambda$ and ordinal bound $\zeta$. It gives a transitive $N$ definable from $q$ and ordinals, with
$$
 q\in N\subseteq\mathrm{HOD}^U(q),\qquad N\models\mathsf{ZFC}+T.
$$
Its height is all ordinals or an inaccessible of $U$ above $\max(\lambda,\zeta)$. This permits the following application to any given $t\in D$. Choose in $D$ an ordinal enumeration without repetitions of $\operatorname{TC}(\{t\})$, of length $\rho$, with $t$ at position $0$. Code the membership edges by the order of pairs by maximum coordinate and then lexicographically. This order has set-sized predecessor sets and the ordinal codes are absolute by uniqueness of the order isomorphisms. Choose $\lambda$ bounding the codes and $\zeta$ at least $\rho$ and the desired bound. The code $q$ is in $D$, so substituting its ordinal definition gives $\mathrm{HOD}^U(q)\subseteq D$. In $N$ decode the relation on the entire ordinal $\rho$, retaining isolated points even when the edge set is empty. Extensionality is absolute on that field and every nonempty subset in $N$ has a minimal member by well-foundedness in $D$. Recursion taking each vertex to the set of values at its predecessors has the same unique solution in both models. Its value at $0$ is $t$, so $t\in N\subseteq D$. The bounded formula induction now gives
$$
 D\models\forall u\,\varphi(t,u)\quad\Longrightarrow\quad
 N\models\forall u\,\varphi(t,u)
$$
for each bounded $\varphi$. The height need only contain the field and code and exceed the prescribed bound. The universal quantifier ranges over the receiving model in the conclusion.

**M12. Hreversal, $A_1\to A_2$.** For $U\models A_1$, M02 gives $D=\mathrm{HOD}^U\subseteq H^U\subseteq U$, with ZF and DC in $H^U$. Its rank witness comes from $A_1$. [F:hod, F12](F-ledger.md) applies with $K=H^U$ and gives $D\models\Psi_\sigma$. By [F:bounded, F03](F-ledger.md) this is equivalent over ZFC to a parameter-free $\exists t\,\forall u\,\varphi_\sigma(t,u)$ with bounded matrix. Use M11 on one witness $t$ in $D$. Since the resulting $N$ also satisfies ZFC, the same equivalence yields $N\models\Psi_\sigma$. This $N$ already satisfies $T$, giving $A_2$ by M03. The two roles of F:bounded are distinct. M09 preserves the original system in a larger model by protecting a rank. Here one witness passes to a transitive submodel by bounded absoluteness. [H22](H-ledger.md) completes this step in both cases. Together M08–M12 prove M:woodin and M:strong.

## Additional applications and scope

**M13. The general rank transfer and its extra hypothesis.** Let $C$ assert unbounded occurrence of the fixed cardinal property of G-criteria. Under (C1)–(C3), [F:general, F14–F15](F-ledger.md) gives
$$
 T_{\rm sym}\ \leftrightarrow\ T_{\rm ord}\ \leftrightarrow\
 T_{\rm par}\ \leftrightarrow\ T_{\rm in}
 \quad\longrightarrow\quad T_{\rm rank}.
$$
Here (C1) supplies measurables, (C2) transfers $C$ both ways across set forcing above its size, and (C3) protects an arbitrary specified rank while supplying $C$, ordinal definability of the prepared universe and eventual GCH. The weaker pair $(\mathrm{C3}^-),T_{\rm par}^-$ omits the two arithmetic requirements together.

For clarity, the following is a **conditional** extension of this diagram. Let $\theta_\sigma$ be the parameter-free $\Sigma_2$ sentence supplied by F:bounded. The extra terminal implication sufficient for this fixed $\sigma$ is
$$
 \operatorname{Con}\bigl(\mathsf{ZFC}+C+
        [\mathrm{HOD}\models\theta_\sigma]\bigr)
 \quad\Longrightarrow\quad
 \operatorname{Con}\bigl(\mathsf{ZFC}+C+\theta_\sigma\bigr).
$$
Indeed, the first part of M12 uses only M02, F:hod and F:bounded, so $T_{\rm rank}$ gives the theory on the left for any such $C$. The theory on the right is equivalent to $T_{\rm sym}$. This proves the reverse consistency implication under the displayed hypothesis. A uniform version for all parameter-free $\Sigma_2$ sentences suffices, as does a proof for $\theta_\sigma$ alone that its truth in ordinary HOD makes it set-forceable in the ambient choice universe, using upward preservation of $C$ in that case. This terminal implication is an additional input to the general diagram. M11 proves it for $\mathsf{CW}$ and $\mathsf{CS}$ without a forceability hypothesis. For $\mathsf{CM}$ one can instead pass from $T_{\rm rank}=E_1$ to $T_{\rm par}$ by M04 and M07, then use F:general.

**M14. Local power statement.** [A:power, A17](A-ledger.md) and [B:localize, B17](B-ledger.md) start with $\mathsf{ZF}+\mathsf{DC}+\mathsf{SVC}(X)$, $X\ne\varnothing$, and a specified measurable $\lambda$ with no injection into $\mathcal P(X)$ in that model. The witness $X$ is necessarily nonempty under the opening definition of $\mathsf{SVC}(X)$. Clause (P1) gives equality of the power iterates at every $\gamma\le\lambda$, including the limit step. Clause (P2) gives both surjections for the next power and $\lambda^\omega$ computed in the symmetric interpretation, with $\lambda$ still a cardinal. These are simultaneous conclusions in one extension. The more general alternative for a limit rank seed is stated separately in A:power. [C:prep, C15](C-ledger.md) uses the theorem after securing its injection bound, and [F:common, F04](F-ledger.md) uses the prescribed-ground form B:ground.

**M15. J:projection and J:structure.** Under (C1)–(C3), J:projection preserves the strength of $T_{\rm par}$ while obtaining the additional internal assertions of (J1). The quantifiers of $\mathsf{An}$ in that conclusion are internal to $H$. For each $\lambda$ and $Z\subseteq\mathcal P(\lambda)$ there are an ordinal $\tau$ and a well-founded Boolean code $c$ such that for all $x\subseteq\lambda$, membership in $Z$ is equivalent to existence of a single $w\subseteq\tau$ accepted by $c(x,w)$. The code and bound may depend on the family. The lower presentation applies F:base to the given parameterized universe, (C2) down to its ordinary HOD, then (C1) for the measurables. In M02, the codes for elements of a fixed rank $X$ can be bounded by Collection. Using all valid codes gives a partial map from a bounded stream space onto $X$ inside the starting $H$, since the graph is definable from $X$ and ordinals and each pair belongs to $H$.

For the upper model $K=D(Y)$, J:truth supplies the record test used for the projections and the stream definitions of ordinal sets. J:collapse uses those definitions, $\mathsf{KW}$ and $\mathsf{An}$ to recover $K=H^K$ by coding the kernel, membership and distinguished fiber of a presentation of a pointed transitive closure. J:protected retains the chosen rank. J:streams gives DC, SVC, KW and the partial surjection onto $\operatorname{TC}(\{Y\})$ inside $K$. For each sufficiently high measurable of $D$, [A:small, A08](A-ledger.md) restricts its generated lift from the full set extension to $K$, giving $K\models\mathsf{CM}$. F:exact now applies over the prepared $D$ with eventual GCH and $V=\mathrm{HOD}$. Equality of the whole model with the resulting $H$ preserves the quantifiers, and (C2) retains the outside cardinal assertion in the set extension. Forgetting the additional requirements returns $T_{\rm par}$.

For J:structure take $C=\mathsf{CM}$. G-small and G-prepare give the required criteria. [C:atoms, C17–C22](C-ledger.md) and inclusion compare validity over $T^-$ and $T_0$. A counterstructure for a fixed full second-order sentence in a finite signature can be recorded in a rank with the actual finite tuple domains and relation sorts. Its consistency over $T_0$ gives the corresponding $E_3(\sigma)$. M07 supplies $T_{\rm par}$ and J:projection gives (J1). Every subset in $H$ of a tuple domain in the witnessing rank has rank at most that of the domain. Thus the recorded relation sorts exhaust the full relation sorts in $H$. This transfers the counterexample to the strengthened theory of J:structure. Inclusion gives the converse comparison of validities.

All inputs to these joins are proved at the cited manuscript labels or are the elementary logical and set-recursion arguments described above. Publication checks for the supplying results are recorded in the linked ledgers and the [source register](../verification/SOURCES.md). No computation is a premise of the joins.
