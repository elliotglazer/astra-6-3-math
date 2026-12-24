# ZA. Generic filters for the term models

## Scope and verdict

I read ChG.tex, lines 1–372, as an additional nonauthor review under Protocol A. I checked the inputs to its constructions and followed the uses in ChD and the width comparisons cited in ChE. **I find the stated lifting, genericity and transfer results valid under the specified hypotheses.** I found no unresolved obstruction in these applications. This judgment concerns these arguments and their interfaces. It does not cover the full proofs of the supporting chapters or the remaining induction in ChE.

The following are the texts used, identified by SHA-256.

| File | SHA-256 |
| --- | --- |
| ChG.tex | 4fd8841d1044cf574428ba280be0e08357f82d3f6e34324a17ec87fe03d5434a |
| ChA.tex | ed4efe6102ab30215711b2bdd101900be31c3fee75af5b88f126b115e63c96e4 |
| ChB.tex | 2f6539cb6d3b3c6d74a242d46f608bf186d71cd865a4cc9032c22884aad560d7 |
| ChD.tex | 882bca90672ac25af43b0df845c66a3862e6f0164b7e84e48a3376bb795cf689 |
| ChE.tex | 5e9fae306d2c4843e61a0cd71be2ef7598eb849484cf99efa3539dbe511214f5 |
| ChF.tex | feaa0b4105beeff9a0e79fb90bf9bac5e3e58a67691cc8422bcdac79d36f91b1 |
| ChQ.tex | 69b21ecf81009bd2e7dde1ef866e2be0e107df598e0b6502699e60b930126b65 |

## The two ground models and the guides

ChG, lines 3–64, uses a countable ordinal $\zeta$ and the two choices $d_\gamma\in\{\theta_*,\Theta\}$. In $M$ the preliminary forcing $P$, its quotient $Q$ and the top function names stay fixed. The actual widths affect $R$ and the mixed iteration. ChA:model supplies a transitive choice model $M$ closed under countable lists in the ambient $W$. ChA:terms applies to the full mixed target $N$, including at a limit. Every element uses finitely many positions with ground labels. The functions in a representation can have arity zero and a position can occur more than once.

I checked whether the collapse might supply lists outside $M$ needed for the guide construction. In $W$ the countable partial maps from $\omega_1$ to $M$ are countably closed by union. The requirements for each domain element and each range element are dense. Successive decisions of the entries of an ordinal list followed by a bound preserve all countable ordinal lists. A wellordering in $W$ codes lists from any fixed old set, including $M$. Thus countable histories of the construction belong to $M$ even in the extension, and the dense subsets in $M$ can be enumerated in length $\omega_1$.

ChQ:order and ChQ:guides, lines 349–444, support the required operations. In particular $b_\nu$ covers the largest domain, in row $\nu+1$. Establishment requires an input in the top row. The fresh input construction excludes every conflicting domain in that column and adds the input in every row. The preliminary representative realizing the full code allows a match at each requested finite depth by starting one level higher. This avoids an inference of extension matching at infinite depth. In a descending sequence the unions still satisfy the size and disjointness tests, and matching the whole code of the union gives consistent restrictions for changing the representatives. The sample test can require a separate witness to each term since each test holds at the same union seed.

This closure works at each countable limit. Closure of the order alone would not guarantee a lower bound **in** an arbitrary generic filter $H$. For any list from $H$ one can work in $M$ and refine successively, stopping on incompatibility. The resulting dense alternative forces a common bound in $H$ by directedness. Adjoining incompatible conditions likewise lets one meet a dense set below a specified guide of $H$, including when the dense set is not open.

## The point used in a lift

At ChG, lines 68–128, the potential problem is that $b_\gamma$ can take values outside the preliminary support. I checked the test for $w_\gamma$ as follows.

* By ChB, lines 95–151, cutting the height to $\gamma$ keeps the original ceiling and retains the assignments above the height. Restrict the one largest $b_\gamma$ to every indicated domain. The fixed data have hereditary size at most $\Lambda_\gamma$, even at a limit column. In $M$ the new range is bounded in $d_\gamma$ by cofinality, so $w_\gamma\in H_{d_\gamma}^M$.
* For the preliminary point ChB:B gives the positive test against $A_\gamma$. The test in ChQ:types, lines 33–115, uses one fixed parameter $z$ containing all the other data. Pull $A_\gamma$ back to the set $X\subseteq V_\kappa$ of successful assembly inputs with output in $A_\gamma$. The size restriction on $z$ does not constrain the sample family. ChA:capture gives agreement at the preliminary input between the two widths. Equality at depth zero for the actual assignments therefore gives $w_\gamma\in J(A_\gamma)$ for the actual one-step map $J$.
* One can apply $j_\gamma$ to this assertion because it is a bounded collapse calculation in $M$ (ChA, lines 200–254). ChA:retain gives $v_\gamma=j_\gamma(w_\gamma)\in j_{\gamma+1}(A_\gamma)$ with rank below $\kappa_{\gamma+1}$, fixed thereafter, hence in $j(A_\gamma)$. It has critical point $\kappa_\gamma$ and a term on the single position $\gamma$. Using $j(w_\gamma)$ here would generally lose the required critical point.

At lines 130–146 take $\tau$ to be the least current tip, initially $\zeta$. The projection to ceiling $\tau$ removes the entire changed open column of $w_\tau$ when $\tau<\zeta$. Thus the current bottom principal record is exactly $j_\tau((T\uparrow\tau)\downarrow\tau)$. There is no earlier tip for substitution there. Each lower point has critical point below $\kappa_\tau$, hence passes the rank cutoff and retains its projection by ChB:T5. Repeated lower projections compose. Consequently the insertions in descending order use the specified records, and both the output and its quotient class are computed from ground images, fixed finite indices and the terms for those records. Their representations use only the indicated finite set $e$.

## Inputs, literals and monotonicity

At lines 148–177 I tested the partial maps on entire cells, since agreement only on the named inputs would be too weak for direct extension. Let $D$ be any common domain and $h:|D|\to D$ its chosen enumeration. At a split $\gamma<\tau$ the two enumerations are $j_\gamma(h)$ and $j_\tau(h)$. All indices of the former are fixed by $j_{\gamma\tau}$, including when the lower length is $\kappa_\gamma$. For $|D|<\kappa$ the length stays unchanged, also for $D=\varnothing$. Thus the map is exactly

$$
j_{\gamma\tau}(\xi')\longmapsto \xi'
\qquad (\xi'\in j_\gamma(D)),
$$

undefined elsewhere in $j_\tau(D)$. This includes the rows below or at $\gamma$ and the higher rows through $\tau$.

An establishing input $\xi$ is assigned at the top. At each intervening tip $\delta>\gamma$ the corresponding input $j_\delta(\xi)$ is assigned in row $\delta$ by nesting. In particular it is a legal argument in $J_{\kappa_\delta}$ and the normalizer cannot replace the pending reference by zero. At $\gamma$ the prescribed literal $j_\gamma(b_\gamma(\xi))$ is read. The finite chain of references resolves to it by ChB:C and normalization, lines 253–272 and 319–329. ChQ, lines 314–320, gives persistence in the quotient. This calculation only needs the claimed reading for $\gamma\in e$.

I checked each of the three comparisons at ChG, lines 179–234.

1. Direct strengthening may change even the enumerations. For $D\subseteq D'$ the identity
   $$
   j_{\gamma\tau}''j_\gamma(D')\cap j_\tau(D)
       =j_{\gamma\tau}''j_\gamma(D)
   $$
   follows by testing membership before applying $j_{\gamma\tau}$. Formerly undefined inputs in the old domain stay undefined. The revised points extend the old bare entries, including all restrictions of the extended guides. ChB:D and ChB:T7 allow **any** witness satisfying the test. Thus the prescribed points themselves witness the direct comparison at every descending split.
2. Changing representatives keeps $b$ fixed. At an inserted point the open column is identical and the live columns match at the stated depths. Their comparisons remain valid by ChA, lines 344–358, and ChQ:types. The countable budget is fixed. The match of these particular points suffices by the calculation in ChQ, lines 124–187. Lower projections retain the largest live assignments. Upper conversions use identical partial maps and read identical open values or make the same references. Critical cutoffs and normalization preserve the matches in both directions for all sampled records. This proves equality of classes along the generating changes.
3. Enlarging $e$ requires interchange with the same original labels. For $i<k$ and a crossing cell with $r>k$, $\nu\le i$, the identity in ChB:T6, lines 375–390, composes transfers through row $k$ with the same undefined cases. For $\nu=i$ nesting gives the same literal in either order. For $\nu<i$ the references agree. This holds also on each surviving sample and transports the remaining labels. Moving the old finite list to the front yields an actual raw refinement.

## Dense sets and simultaneous readings

ChG, lines 238–308, now gives directedness by common guides and finite union. Any one lift witnessing $p\in G$ gives the same guide and initial finite set for all enlargements below $p$.

For $D\in N$ open dense in $j(Q)$, represent it by $j(f)$ evaluated at finitely many seeds. Replacing invalid ground values by $Q$ preserves this evaluation. Establish the corresponding pairs in $H$ and use the resulting ground inputs to define the finite tuple name in $M$. In the quotient one may first decide it and then refine into $f(y)$ for the decided $y$. ChQ:projection, lines 277–295, yields a raw extension whose class is at least that strong. Openness suffices, so the resulting set $X$ of ChG, lines 274–284, is open dense in $P$.

ChF:prikry, lines 322–356, clause 2, gives the direct dense requirement on pure representatives with a finite witness $a$. It covers all extensions with at least the requested tips. Meet it in $H$ below the establishing guide. The lift for $e$ containing $a$ and the argument positions belongs to $j(X)$ since these indices are fixed. Its class decides the image tuple exactly as required for $D$. This also handles the empty tuple and $\zeta=0$. Downward closures suffice for arbitrary dense sets.

For countably many pairs, even many from the same column, the guide bound applies after meeting the separate dense sets. Singleton insertions give the readings in $G$. This does not assert a single condition with infinitely many tips. The countable list of ground functions, positions and inputs is in $M$, so evaluating its image gives the desired list of members of $N$ in $N[G]$. No closure of $N$ under external lists is assumed.

## Enlargement and the application in ChD

At ChG, lines 310–372, the old guide is legal at enlarged widths with its order comparisons preserved. For its records ChA:maps gives $k(j_\gamma(w_\gamma))=j'_\gamma(w_\gamma)$ by the hereditary bound proved above. The fixed insertion algorithm therefore gives $k(L_e)=L'_e$, also respecting classes. A single common refinement for the guides of countably many chosen lifts works with each finite set separately. No completeness of the inclusion of guide orders is required.

For each term one can mix check values along a maximal antichain deciding its finite tuple in $M$. All recipes belong to one countable list there. ChQ:decision and ChQ:guides yield a stronger guide deciding a specified ground sentence by its quotient representative. Establishments persist. The empty insertion puts that representative's image into either generic. Elementarity and the forcing theorem transfer the answer to this sentence. The comparison does not require lifting the entire generic across the map $k$.

In ChD, lines 118–254, the permitted stream test uses the array family in $N$, obtained by applying $j$ to a ground set in $M$. The marked cuts belong to $M$ and are fixed. The collapse preserves the external stream family. For a permitted stream the common guide supplies all the inputs and $p=j([s])$. ChQ:pending, lines 322–342, ensures that **every** refinement with the required tips decides the corresponding entries, as needed for the forcing graphs $R_n$. In the converse one finite hull $N_f$ contains the whole witnessing array and hence each $R_n$. The cofinal lifts below $p$ put $q_n$ in $G\cap N_{e\cup e_n}$ for fixed finite $e$. The unique output at $q_n$ is absolute for the ground relation, so belongs to $N_{f\cup e\cup e_n}$ by elementarity. Adjoining the fixed finite positions to the small union of the $e_n$ preserves smallness. A list of $q_n$ inside $N$ is unnecessary.

Finally ChD:width, lines 437–499, replaces actual indices by countably many places and uses one ground sentence with the base array family, descriptions, permitted predicates and set satisfaction. The widths occur in the two interpretations, with no width parameter required in that sentence. The top comparison uses the entire construction through the image of $\kappa$. ChE, lines 224–227, 330–336 and 373–389, applies this separately to each countable list with its own marks. This respects the restriction in ChG to enlargement on a fixed list.
