# XD · Statements, hypotheses and conclusions

**Review scope.** The title and abstract, the four comparisons in *Ranks and ordinal parameters*, the local power theorem, the rank-preserving and exact versions of realization, the general comparison, structural conservativity and one projection. I checked the statements against their targets and traced the implications using the numbered results of this manuscript, including the data required at each application. This is a check of statements and their mathematical interfaces. The individual forcing constructions and published inputs have separate checks. The identifiers below point to TeX labels in the manuscript. The review began on 24 December 2026 at 03:43:08 UTC.

## XD01 · The assertion being compared

*Title, abstract, map, M:H, A:forcing, A:intermediate.*

The title refers to local arbitrariness of HOD with ordinal-sequence parameters. The parameter at each definition is a function $\omega\to\mathrm{Ord}$, together with finitely many ordinals. Heredity includes the object itself and allows different streams at different members of its transitive closure. This is distinct from fixing one set parameter $p$ throughout $\mathrm{HOD}_p$. For $U\models\mathrm{ZF}+\mathrm{DC}$, M:H supplies the model axioms, all streams of $U$, and closure under countable lists of elements of $H^U$. The combination of codes uses choice only for a countable family of sets after Collection has bounded the possible witnesses.

For a fixed first-order sentence $\sigma$, $R_\sigma$ asserts satisfaction in **some** nonempty rank of the model making the assertion. The ordinal need not be a cardinal. Equality of ranks used below means equality of the set with its membership relation. This is sufficient for truth of $\sigma$ by set satisfaction, even when the surrounding universes have different power sets. The separate transfer theorems cover the ordinal zero as well. The comparisons concern consistency for each fixed sentence. The interpretation paragraph restricts proof translations using proper classes to the finitely many instances needed in the proof.

In the local theorem the ultrafilter is nonprincipal on an uncountable cardinal, with completeness for ordinal lengths below that cardinal. No class choice of measures occurs in the statements. The symbol $\mathrm{SVC}(X)$ uses total surjections from $\eta\times X$ onto nonempty targets. The manuscript's $\mathrm{KW}^{*,\omega}_1$ uses total surjections from $\mu^\omega$ in the asserting model. Below, write $\mathrm{KW}$ for this principle and use $\Rightarrow_{\mathrm{Con}}$ for the direction from the consistency of one theory to the consistency of another.

## XD02 · External comparison at measurables

*M:external, C:rank, C:prep, E:external, assembly.*

Here $T_0=\mathrm{ZF}+\mathrm{DC}+\mathrm{CM}$, with $\mathrm{CM}$ unbounded measurability. The three inputs and conclusions form a cycle.

| Direction | Available hypotheses and construction | What is obtained |
| --- | --- | --- |
| $E_1\Rightarrow_{\mathrm{Con}}E_3$ | In $U\models\mathrm{ZFC}+\mathrm{CM}$ take the witnessing $V_\alpha^{H^U}$. Apply C:rank at $\alpha$. | An inner $N\subseteq H^U$ satisfies $T_0+\mathrm{SVC}$ with that exact rank and its power set. This gives $T_0+R_\sigma$. |
| $E_3\Rightarrow_{\mathrm{Con}}E_2$ | Start with $T_0+R_\sigma$. Use C:prep at the witnessing $\alpha$ and E:external at the same ordinal. | A choice universe $U$ has global GCH and $\mathrm{CM}$. Its $H^U$ has $\mathrm{SVC}+\mathrm{CM}$ and sees the original witnessing rank. |
| $E_2\Rightarrow_{\mathrm{Con}}E_1$ | Retain the ambient choice axioms, $\mathrm{CM}$ and the rank assertion in $H$. | Direct omission of the extra axioms. |

The first application assumes unbounded measurables only in $U$. The second uses the extra hypotheses on the intermediate model precisely where C:prep supplies them. GCH in this comparison is an ambient conclusion.

## XD03 · Rank transfer and the whole-model alternatives

*C:core, C:enlarge, C:prep, C:equiconsistency, E:exact, E:install, E:external, F:realize.*

* With $V\models T_0$, C:core uses a limit $\lambda>\omega_1^V$ of uncountable cofinality in $V$. C:prep chooses it above $\alpha+\omega$. It gives $N=D(V_\lambda^V)\subseteq V$, with dependent choice, unbounded measurables and the indicated rank as an $\mathrm{SVC}$ witness. A common measurable $\kappa>\lambda+\omega$ meets the injection bound in $N$. The two enumerations put a generic for the fixed local order inside a set extension of $V$. The resulting $M$ contains $N$, preserves $V_\alpha^V$ and its entire power set, and satisfies $T_0+\mathrm{SVC}+\mathrm{KW}$. It is $D(A)$ for a set of bounded streams and a choice symmetric ground $D\models\mathrm{ZFC}+\mathrm{CM}$. This proves the strengthened side of C:equiconsistency at a witnessing rank. Omission proves the reverse.
* For $N\models T_0+\mathrm{SVC}$, C:enlarge first takes a choice ground and a high enough limit rank $X=V_\lambda^N$ containing both a generator and a witness to small violations of choice. Now $N=D(X)$ and $\mathrm{SVC}(X)$ holds. Taking $\kappa$ above $\lambda+\omega$ and the Hartogs bound gives $N\subseteq M$ and agreement on $X$ and its power set. The extra containment of the entire starting universe is justified in this version.
* For $M\models T_0+\mathrm{SVC}+\mathrm{KW}$, E:external applies A:ground and uses $\mathrm{KW}$ to encode a generator and the pointed transitive closure by streams. With this presentation E:install preserves the requested rank while enlarging to a secure presentation. E:exact then realizes the enlarged model as $H^U$. This yields $M\subseteq H^U$ and the asserted rank equality. If the given presentation already has the security, homogeneous cover, stream equality and eventual GCH of the exact case, E:exact gives $H^U=M$.
* A different input in F:realize is a specified choice ground $D\models\mathrm{ZFC}+\mathrm{CM}$ with a set-symmetric extension $N$ satisfying dependent choice. F:common uses the original $D$ and a high ground measure. The output $U$ of F:realize is a set extension of $D$ with the prescribed rank in $H^U$. The inclusions $V_\alpha^M\subseteq L(V_\theta^D,A)\subseteq H^U\subseteq M$ and the preserved rank of $N$ give exactly this. Eventual GCH in $D$ permits global GCH in $U$. The general rank-preserving E:install construction also uses class forcing, so the set-extension conclusion here has its own hypotheses.

## XD04 · Internal and simultaneous realization

*M:internal, M:simultaneous, C:prep, E:secure, E:install, E:internal, F:exact, F:base.*

Starting from $E_3$, C:prep gives the required $D_0(A)$ presentation and a symmetric choice ground with $\mathrm{CM}$. E:install gives a secure $D^*$ with $\mathrm{CM}$ and a model $N=D^*(A)$ satisfying dependent choice inside a choice set extension of $D^*$. E:internal protects the same rank and gives $K\models T_0$ with $K=H^K$. The equation is evaluated inside $K$. This proves $E_3\Rightarrow_{\mathrm{Con}} I$, and omitting the equation proves $I\Rightarrow_{\mathrm{Con}}E_3$.

The extra output of E:internal is $K=D^*(A^*)$ for a set of streams inside a set extension of $D^*$. E:secure supplies eventual GCH, and security at trivial forcing supplies $V=\mathrm{HOD}$ in $D^*$. These check both ground hypotheses of F:exact beyond choice and $\mathrm{CM}$. It gives $H^U=K$ in a choice universe with GCH, $\mathrm{CM}$ and one fixed HOD parameter, set generic over $K$. F:base gives $\mathrm{SVC}$ in $K$. In particular the simultaneous assertion has the same $K$ witnessing both the external and internal equalities.

## XD05 · Woodin and strong comparisons

*M:woodin, M:strong, F:forward, Hmodel, Htransfer, Hreversal, assembly.*

Put $T=\mathrm{CW}$ or $\mathrm{CS}$. The same directions apply separately to both choices. $A_1$ requires $T$ in the ambient choice universe and $R_\sigma$ in its $H$. In $A_2$, $T$ holds in the choice ground. The assertion $\Psi_\sigma$ asks for a set symmetric system and a condition forcing $\mathrm{DC}+R_\sigma$ in the interpretation by hereditarily symmetric names. A:forcing gives ZF there. $A_3$ adds global GCH outside and symmetric groundhood of $H$ to $A_1$. Groundhood is for set forcing, allowing the ground to be choiceless.

* $A_1\Rightarrow_{\mathrm{Con}}A_2$. For $D=\mathrm{HOD}^U\subseteq H^U$ use M:H at the given rank in $H^U$ and F:hod to get $D\models\Psi_\sigma$. F:bounded has the form $\exists t\,\forall u\,\varphi(t,u)$ with bounded matrix for the fixed sentence. Htransfer codes a particular witness $t$ by the pointed membership relation on its full ordinal field. The field ordinal is kept even when the root is isolated. The receiver of Hmodel has all ordinals or inaccessible height above the prescribed bounds, contains the code and is contained in $D$ by substitution of the ordinal definition of the code. Uniqueness of collapse recovers $t$. The universal test descends to this transitive choice model, which itself has $T$. No inference that $D$ already has $T$ is used.
* $A_2\Rightarrow_{\mathrm{Con}}A_1$. Strengthen the condition to decide a witnessing rank, realize that rank by F:realize over the specified choice ground and apply G-small to the resulting set extension. Both classes supply $\mathrm{CM}$ and are preserved on a tail.
* $A_2\Rightarrow_{\mathrm{Con}}A_3$. F:bounded also gives an upward preservation assertion for the *specified system and condition* when a sufficiently high ground rank is unchanged. G-prepare acts above that rank, preserving $T$ and giving $V=\mathrm{HOD}$ and eventual GCH. F:common followed by F:exact supplies the exact stream model with the witnessing rank, groundhood and ambient GCH. G-small preserves $T$ over this prepared choice ground.
* $A_3\Rightarrow_{\mathrm{Con}}A_2$. M:H and the choice cover from symmetric groundhood give $\mathrm{DC}+\mathrm{SVC}$ in $H$. A:ground supplies a choice ground $D$ of the ambient universe inside $H$. C:rows and A:intermediate present $H$ symmetrically over $D$. Truth for the one conjunction gives $\Psi_\sigma$ there and downward G-small gives $T$. Finally $A_3$ implies $A_1$ by omission.

The two uses of F:bounded concern different directions. Bounded absoluteness for a retained witness suffices in the inner receiver. In the upward direction one needs the unchanged rank carrying the forcing tests, including the names for trees and branches in the dependent-choice test.

## XD06 · The local power theorem at a prescribed cardinal

*A:power, A:complete, A:cover, A:product, B:retained, B:eliminate, B:cover, B:single, B:localize.*

The starting model satisfies $\mathrm{ZF}+\mathrm{DC}+\mathrm{SVC}(X)$, $X\ne\varnothing$. The specified $\lambda$ is measurable there and does not inject into $\mathcal P(X)$, equivalently $h(\mathcal P(X))\le\lambda$. No bound on the ordinary rank of an arbitrary $X$ is imposed. For $X=V_\alpha$ at a nonzero limit the alternative $\Theta(X)\le\lambda$ also suffices. It excludes a surjection from $X$ onto $\lambda$, whence $\alpha<\lambda$. The profile argument applies at each earlier $V_\beta$ since $\mathcal P(V_\beta)\subseteq X$. Intersecting over $\alpha$ then gives $X$-completeness. This explains why the alternative works for this rank case.

The two fixed orders in A:product yield a choice cover and the objects used in the comparison. In B:localize the orbit join of a successful Boolean condition is nonzero and invariant. Restricting names and pulling back stabilizers identifies the symmetric interpretations. Every resulting generic witnesses the construction using an actual filter for the original product. The six conclusions therefore belong to one set symmetric system.

| Clause | Statement checked against its use |
| --- | --- |
| P1 | B:eliminate and A:product give $\mathcal P^M(Z)=\mathcal P^N(Z)$ whenever $Z\in N$ has size below $\lambda$ in the choice cover $E$ before the Prikry step. Each old iterate indexed by $\beta<\lambda$ has this size by inaccessibility and regularity in $E$. The successor and union recursions give equality through $\beta=\lambda$, and the included ranks give $V_\lambda$ equality. |
| P2 | $\lambda$ remains a cardinal. The nonempty $Q$ consists of strictly increasing cofinal streams in $\lambda$, $F$ maps $Q$ onto $X$, and $M=N(Q,F)$. In $M$, an onto enumeration of $\mathcal P^\lambda(X)$ by streams and countably many cuts at cofinal nonzero **limit** indices give the surjection onto the next power. The reverse map reads graphs, using a default for invalid inputs. This gives surjective equivalence, with both spaces computed in $M$. |
| P3 | Presentations absorb an old color using one additional element of $Q$. Finite tuples of $Q$ together with an ordinal factor therefore suffice for every nonempty target. Tagging and interleaving give $\mathrm{KW}$ and the witness is $Q^{<\omega}$ for $\mathrm{SVC}$. |
| P4 | In the designated choice set extension $W$ there are no new countable lists from $Y=((\omega\times X)^\omega)^N$. B:cover yields an $M$-wellorderable subset of $Q$ covering each $W$-countable family from $Q$. The tree of finite chains in a wellorderable subdomain then gives dependent choice in $M$, including a prescribed start. |
| P5 | Encoding the equality and membership pulled back along $\eta\times Q\to\mathrm{TC}(\{X\})$ recovers $F$ on the first slice. The same set of streams generates $M$ over $N$ and over each $D$ with $N=D(X)$. The alphabet is at least $\lambda$ and may equal $\lambda$ for transitive $X$, by collapsing the relation on $Q$. |
| P6 | If $N$ has unbounded measurables, A:small applies above the Hartogs bound of the Boolean completion of the entire fixed product. This preserves a tail in $M$. The designated $\lambda$ itself has cofinality $\omega$ there by P2. |

The limit convention is union of **all** previous stages. The cuts in P2 form an increasing family because they use limit indices, even for a nontransitive seed. The abstract's two surjections are between the next iterate and the internal $\lambda^\omega$.

## XD07 · Criteria for the general comparison

*G-criteria, G-progressive, G-small, G-prepare, G-local, G-extendible, G-VP, G-rank, F:general, F:short.*

For a fixed first-order cardinal property $\mathrm{LC}$, let $C$ denote its unbounded occurrence. The hypotheses are uniform in choice universes.

1. Each instance is measurable or a limit of measurables. Consequently $C$ supplies the unbounded measurables required by F:realize and F:exact.
2. At every ground cardinal $\kappa$ above the ground size of a set forcing, the instance at $\kappa$ is equivalent in the two choice universes. Ground cardinals above the bound survive, and an extension cardinal was already a cardinal. Thus $C$ transfers in both directions even though each particular forcing has its own bound.
3. Given **any** prescribed rank in a ground satisfying $C$, definable tame class forcing, possibly with set parameters, can preserve that rank and give $C$, $V=\mathrm{HOD}$ and eventual GCH. G-progressive supplies the forcing theorem and choice axioms. Global GCH enters later in the outer realization. The weakened (C3⁻) omits eventual GCH.

G-small and G-prepare together verify the three criteria for the measurable, Woodin, strong and supercompact properties. For ordinary and $C^{(n)}$-extendibility, G-extendible adds (C1′), meaning that each instance is Woodin or a limit of Woodins. G-VP treats a first-order scheme with set parameters and a common preparation. For a local $\Sigma_2$ certificate, G-local requires preservation of unbounded occurrence by set forcing to get (C3⁻). Its full arithmetic conclusion assumes a rank-preserving initial preparation giving $C$ and eventual GCH. The conclusions of G-rank for $I_3,I_1,I_0$ concern the first-order complexity, (C1) and (C3) for unbounded occurrence of critical points. Applying F:general to any such property would also require (C2).

## XD08 · Direction and location of the general assertions

*F:parameter, F:hod, F:base, F:inner, F:general, F:short.*

The four equiconsistent theories and the further consequence are as follows.

| Theory | Content |
| --- | --- |
| $T_{\rm sym}$ | $\mathrm{ZFC}+C+\Psi_\sigma$ |
| $T_{\rm ord}$ | $T_{\rm sym}$ with $V=\mathrm{HOD}$ |
| $T_{\rm par}$ | $\mathrm{ZFC}+C+\mathrm{GCH}+\exists p\,(V=\mathrm{HOD}_p)+[H\models R_\sigma]$ |
| $T_{\rm in}$ | $\mathrm{ZF}+\mathrm{DC}+R_\sigma+[\mathrm{HOD}\models C]$ |
| $T_{\rm rank}$ | $\mathrm{ZFC}+C+[H\models R_\sigma]$ |

For the first arrow from $T_{\rm sym}$ to $T_{\rm ord}$ fix the condition and witnessing rank before taking the F:bounded protection bound. This allows the original system to be interpreted over the ground prepared by (C3). The reverse drops $V=\mathrm{HOD}$. From $T_{\rm ord}$ to $T_{\rm par}$ one can repeat such a protected preparation for eventual GCH. F:realize uses (C1). The final set extension has $C$ by upward (C2) and one fixed HOD parameter by F:parameter.

The next two arrows hold in specified inner models. If $U\models T_{\rm par}$, F:base presents $U$ as a set extension of $D=\mathrm{HOD}^U$ with $H=H^U$ symmetric over $D$ and satisfying $\mathrm{DC}+\mathrm{SVC}$. In the common extension $W=H[J]=D[L]$, weak homogeneity and ordinal definability of the collapse give
\[
 \mathrm{HOD}^W\subseteq\mathrm{HOD}^{H}\subseteq W .
\]
The fixed parameter property descends from $U$ to $D$ and passes up to $W$. Hence $W$ is a set extension of $\mathrm{HOD}^W$ by F:base. The intermediate choice model $\mathrm{HOD}^{H}$ is a ground of $W$. Applying (C2) from $U$ to $D$, then to $W$, then down to this ground proves $H\models T_{\rm in}$. For $K\models T_{\rm in}$ apply F:hod with both its upper universe and its middle model equal to $K$. This gives $\mathrm{HOD}^K\models T_{\rm sym}$ using the stipulated $C$ there.

Consistency of each of the first four theories thus implies consistency of $T_{\rm rank}$ by reaching the parameterized theory and dropping axioms. This last arrow is the one-way conclusion of F:general for a general property. Its full four-way comparison also holds with (C3⁻) and the non-GCH version $T_{\rm par}^-$ substituted together. F:short separately gives the forward implication from $T_{\rm sym}$ to $T_{\rm rank}$ under class-level entailment of $\mathrm{CM}$ and set-forcing preservation of $C$. Under (C1) and (C2) alone it compares $T_{\rm par}^-$ in both directions with $T_{\rm sym}$ **with a fixed HOD parameter**, using the two directions of F:parameter.

## XD09 · Structural truth without Foundation

*C:atoms, A:atoms, B:atoms, D:real, C:descend.*

The structural assertion quantifies over set-sized structures in one fixed finite signature. Each relation variable of arity $m$ ranges over the full power set of the $m$-fold product. The arity-zero product is a singleton. Function quantifiers can be expressed by total functional graphs. The negation of validity can supply the proposed counterstructure, finite products and lists of all relations existentially. Checking every listed relation is bounded. One universal set variable tests completeness of the lists at every required arity. The fixed satisfaction test then has bounded quantifiers. Thus validity has the claimed $\Pi_2$ form without a bound on the second-order alternation in the fixed sentence.

Start in $T^-=(\mathrm{ZF}-\mathrm{Foundation})+\mathrm{DC}+\mathrm{CM}$ with a counterstructure. The tagged interpretation uses atom labels for the domain and full relation sorts, and ranks of codes to give well-founded membership over the atoms. The correspondence of ordinal codes and their subsets and indexed families preserves the measure tests. Every relation on the encoded tuple domain pulls back to an original subset, and every original relation transports forward. This verifies fullness at the initial change of carriers.

The pure kernel after the finite enumeration has $\mathrm{ZF}+\mathrm{CM}$, sufficient for D:real. The atom predicate is a separate field in the real. Its finite index recodings preserve the choice model and the subsequent interpretation with the actual atoms. C:descend retains the high rank over the atoms containing the products and their full power sorts, as well as $\mathrm{DC}+\mathrm{SVC}(X)$. The unique normal measures of the pure choice model restrict by definability, and the tests for their completeness and normality in this descended model are pure. The chosen $\kappa$ clears the bounds for A:atoms. The atom version uses the fixed product, its generated model and P1–P4 and P6. The rank over the atoms still contains all the full relation sets after this step.

For a nonempty combined carrier in the resulting model, a stream surjection onto it gives disjoint nonempty pure fibers. The empty carrier uses the empty map. Under the bijection with these fibers, every relation in the pure kernel pulls back to a represented relation, and every transported relation is pure. Incidence and the full quantifier domains are therefore preserved, including for empty products of coordinates. The same fiber method, once on a fixed witness for $\mathrm{SVC}$, gives a single pure witness for all targets. Chains on pure sets, stream presentations with pure targets and measures on ordinals remain pure. This gives the counterexample in $T_0+\mathrm{SVC}+\mathrm{KW}$. The proof translations and inclusion in the other direction establish equality of provability for the stated validity assertions.

## XD10 · One projection, with quantifiers in the intended model

*J:projection, J:alphabet, J:low, J:recognize, J:streams, J:protected, J:graph, J:truth, J:collapse, F:exact.*

For each ordinal $\lambda$ and family $Z\subseteq\mathcal P(\lambda)$ there must be an ordinal $\tau$ and one well-founded Boolean code $c$ on a wellorderable node set such that for **all** $x\subseteq\lambda$
\[
 x\in Z\quad\Longleftrightarrow\quad \exists w\subseteq\tau\ \bigl[c(x,w)=1\bigr].
\]
The bound and code can depend on $\lambda,Z$. Negative bits, positive bits and acceptance are evaluated with the same proposed record. This is the scope of $\mathsf{An}$.

1. In $U_0\models T_{\rm par}$, F:base gives the choice ground $D_0=\mathrm{HOD}^{U_0}$ and a generated model $M_0=H^{U_0}$ with the witnessing rank. Downward (C2) and (C1) give the required class and unbounded measurables in $D_0$. The ground preparation using (C3) protects the low system, its name pools and the chosen rank. The fixed low condition keeps the conjunction of these requirements. J:low gives the presentation of the lower $M$ and J:protected preserves that rank in $K$.
2. J:alphabet reduces families of arbitrary ordinal alphabets in $M$ to one old family $Y_*$. Exactness for $Y_*$ in $K$ includes tests on inputs newly present in $K$. This matters when applying the result to the entire graph in J:graph. The graph pairs each bounded public input with the whole table of positive tests. The input records the true sorts, including the acceptance signs at its roots.
3. For an arbitrary family $X'\subseteq\mathcal P(\lambda)$ in $K$, the joined evaluation keeps the first presentation fixed. The two directions of J:truth identify the wellordered disjunction for each question with the answer for a single second evaluation $z$. Requiring acceptance puts $z$ in $X'$. Comparing every bit with $x$ then gives $z=x$, including at $\lambda=0$. A negative bit complements the full disjunction for that very table. Conversely a genuine presentation supplies the joined transcript. Uniqueness and Replacement in $K$ supply the visible lifts as a tuple, and exactness supplies a certificate for the complete old graph entry. Disjoint ordinal intervals combine the finitely many witness objects into one $w$. This avoids any requirement to choose a separate analytic certificate for each bit.
4. J:streams gives the partial map onto $\mathrm{TC}(\{Y\})$ and $\mathrm{DC}+\mathrm{SVC}+\mathrm{KW}$ in $K=D(Y)$. The definitions of ordinal sets in $K$ and J:collapse recover arbitrary elements via the equality kernel, membership and distinguished fiber of a stream presentation. Hence $K=H^K$. A:small verifies unbounded measurability there by applying the lifted tests in the full choice set extension above its forcing bound.
5. The prepared $D$ satisfies choice, $\mathrm{CM}$, eventual GCH and $V=\mathrm{HOD}$. The presentation of $K$ is inside a set extension of $D$ and the partial stream map is internal to $K$. F:exact gives $H^U=K$, a fixed HOD parameter and global GCH in $U$, with $U$ a set extension of both $D$ and $K$. Upward (C2) gives $C$ in $U$. Equality with $K$ transfers the entire assertion $\mathsf{An}$, every new family included. Restricting (J1) to the axioms of $T_{\rm par}$ gives the converse.

## XD11 · Combining projection and structural validity

*J:structure, C:atoms, M:simultaneous, G-small, G-prepare, J:projection.*

C:atoms and inclusion put $T_0$ between theories having the same structural consequences. For a counterexample consistent with $T_0$, take a rank containing the structure, tuple products and full relation sorts. The fixed first-order $\sigma$ can assert the counterexample with these products and full lists. This gives the corresponding $E_3$. M:simultaneous supplies $T_{\rm par}$ at the measurable property, where (C1) is immediate and G-small and G-prepare supply (C2) and (C3). J:projection then gives (J1). Every subset in $H$ of a product in its witnessing rank has rank at most that of the product. Consequently the asserted lists are full for $H$ itself. This yields a counterexample in the theory
\[
 T_0+\mathrm{SVC}+\mathrm{KW}+
 [V=\mathrm{HOD}_{\mathrm{Ord}^{\omega}}]+\mathsf{An}.
\]
Theory inclusion gives the other direction. The conclusion concerns full second-order validity for each fixed finite signature.


## XD12 · Title and scope check

The title, PDF title and opening bookmark identify *Local arbitrariness of HOD with ordinal-sequence parameters*. The abstract places global GCH outside the stream model, states the dependent-choice requirement for the symmetric interpretations in the higher comparisons, and starts the local result in ZF with dependent choice. The height assertion is exactly the alternative of Hmodel above any prescribed ordinal bound. The proof guide refers to the rank construction and preparation, exact and simultaneous realization, model construction and witness transfer, and projection statement and record test in their respective roles.

The quantified conclusions of the four comparisons, P1–P6, the general implications with the criteria in XD07–XD08, structural validity and the projection strengthening all have the indicated supporting directions. In particular, the claim for arbitrary cardinal properties stops at the implication to the rank-only theory. The Woodin and strong reversals are separately proved comparisons. The one-projection assertion permits the witness bound to depend on the family and alphabet. I found no mismatch between these statements and their uses in the reviewed text.

## Input binding

SHA-256 values identify the complete TeX input and its components in order. The complete input was checked against the concatenation with one additional line feed following each component.

| Input | SHA-256 |
| --- | --- |
| sequence-hod.tex | c7ff38a0c323096f64a244a2386e46c0b41befa38d83290711dead23d325e9c4 |
| preamble.tex | 88630bb424c27e4e336de880b0797bdb60f604d2a26d9b116e816af5ce2cf69a |
| Intro.tex | b87b12f7d227c25e7af606315cb0edd9937c5ba85dffa199d1be609ab62e4fa5 |
| A.tex | 6ee2ca5fc625f4b027095627dc7b3b89eb8aa6f426274593a39bb27d727e2a49 |
| B.tex | 11915cd639070494bfbd36192e63c42285a90f4ae2e1312b40d7b7240c46d4c2 |
| D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| C.tex | 589fe2f0e8a12c70649104bbe97317cca8561373187e704b2386c6c9e3778b00 |
| G.tex | 17aa6dbe1aff6ff1e223403800c3d98ceaca793298af5121fcdebdf4625d6ec4 |
| E.tex | e19df77606a1008efd2c4205b810cff4ff52016b3e208bcdb38f831ff2f796f0 |
| F.tex | 25b92266de2bfed43ba082306557a30d583eb11df756cc1307a21aafebac744d |
| H.tex | 9cdb64bc78386942cb57a2ceb5167fbd24a8084da34ec7134cc4aebe4b0a0194 |
| Assembly.tex | b97b90494ee01331873912dab65349c826582d939d753273424a00ac6f699907 |
| J.tex | e64f5aa1937a97e26f0902f8e906ffc166f7375f57cdfd9cd00df46da2c92416 |
| References.tex | 0db8b47657bdfceb6f75ca7fd834ebcf74b86da02edc3cf3ef0636cc809012cf |

Review completed 2026-12-24 03:48:53 UTC. The finding applies to XD01–XD12 for the inputs listed here.
