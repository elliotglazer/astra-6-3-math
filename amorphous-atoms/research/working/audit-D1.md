# Mathematical audit of D1

**Manuscript.** *Amorphous atoms and the failure of weak Löwenheim–Skolem cardinals*.

**Object checked.** The TeX source of D1 has SHA-256
`2c8cfb5272e0e24827651f21203f6f56798a4494c567c91c0cb4b822a1343247`.
Line numbers below refer to those bytes.

**Scope and independence.** This is a mathematical review by one agent that contributed to the original proof, including the finite-exception formulation, localization and the transfer to amorphous atoms. It is a contributor review. I checked the assembled argument, including the extension to arbitrary countable transitive grounds, the finite Cohen extension result and the set-forcing appendix. I did not formally verify the proof, inspect the rendered PDF, or certify historical priority or release procedures.

**Disposition.** One local proof correction is needed in the boundedness lemma. It suffices to restrict that lemma to classes closed under strengthening. Both applications already meet this condition. The general statement with a suitably chosen bound can also be retained by the amendment below. I found no further mathematical gap in the assertions reviewed. This report applies only to D1 and does not certify a later revision.

## F1. The compatibility bound and generic filters

**Location and effect.** Lines 277–302, used at lines 304–332. The recursion proves a compatibility bound, but the inference from that bound to the dense class at lines 299–301 is invalid for an arbitrary class \(D\). This is a genuine gap in the argument for the stated generality. It does not require a new hypothesis on \(M\) or a change to either main result.

**Test case.** Take coordinates \(c_1,c_2\) at heights \(1,2\), respectively, and let
\[
d_i=\{(c_i,0)\},\qquad D=\{d_1,d_2\}.
\]
For \(\eta=1\) every member of \(D\) is compatible with \(d_1\in D\cap\mathbb P_{\le1}\). Yet a generic through \(\{(c_1,1),(c_2,0)\}\) meets \(D\) and misses \(D\cap\mathbb P_{\le1}\). No extension of this condition can extend \(d_1\) or be incompatible with all of \(D\). Thus even the least bound satisfying the first compatibility condition need not support the generic-filter inference.

**Minimal repair.** Require \(D\) to be closed under strengthening. If \(p\) is compatible with \(d\in D\), take \(r\le p,d\). Now \(r\in D\), so there is \(e\in D\cap\mathbb P_{\le\eta}\) compatible with \(r\). A common extension of \(r,e\) extends \(p\) and \(e\). This proves the density assertion. Both displayed classes \(D_\sigma\) are closed under strengthening by monotonicity of forcing. In the Collection case the same witness name still works.

**Repair preserving arbitrary classes.** Apply the ordinal recursion to
\[
D^\downarrow=\{r:\exists d\in D\ (r\le d)\}
\]
and take the bound it supplies for this class. Apply the preceding density argument to \(D^\downarrow\). A member of \(D^\downarrow\cap\mathbb P_{\le\eta}\) extends some \(d\in D\) which itself belongs to \(\mathbb P_{\le\eta}\), since weakening a finite function deletes coordinates. This gives both conclusions for \(D\). When taking least suitable bounds, minimize the bound for the strengthened class, or use the first repair for the two applications.

**Check of the recursion.** Under failure of the compatibility conclusion, at each successor stage the next admissible ordinal exists. No choice of a condition is required to define that next ordinal. Replacement therefore bounds the entire recursion of length \(\omega_1^M\) in \(M\). The sets of candidate conditions at the respective successor stages are now a set-indexed family of nonempty sets. Choice in \(M\) selects witnesses. A later witness is incompatible with every earlier one. This contradicts the finite \(\Delta\)-system argument inside \(M\). No definable global well-order or choice for a proper class is needed.

## Checks on the rest of the argument

### The obstruction and its preservation, lines 88–168

The weak LS definition agrees with [Usuba, Definition 1.1(1)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2164-13.pdf#page=1). Taking \(\gamma=\omega\) puts each natural number in the elementary submodel. Evaluation at a fixed argument is unique, so every pair belongs to the submodel. Both of its members belong to the submodel by elementarity applied to the existence of two distinct members. The collapse thus injects the union into \(V_\kappa\), independently of any choice principle.

For set forcing, a given generic singles out the actual values among the immediate subnames of \(\dot X\). Whenever \(f(a)\ne f(b)\), choose just one subname realizing \(f(a)\) and use the truth lemma for graph membership. The same condition and name cannot witness membership at \(b\). This verifies the inclusion of splitting sets and the crucial order of quantifiers. The pairs are chosen before \(f\) and require no simultaneous choice of names. The separate tags in the pure code yield an injection by induction on well-founded ranks even when atom labels themselves are sets. A restriction of this recursion to a set-sized transitive domain suffices.

### Symmetric forcing and the axioms, lines 170–338

Finite codes for the generators suffice for all quantification over actions. For an action consisting of a label permutation followed by flips, enlarge the transported support by the endpoints of the flipped coordinates. Every permutation fixing these endpoints preserves the flip set, so conjugating back cancels those flips. Heights, name ranks and the stock of atom symbols are preserved. Hence an orbit of a set of names or condition–name pairs lies in a set in \(M\) and is obtained by Separation.

Atomic forcing is computed over any common bounded initial product, where the coordinate projection is complete. Larger products leave those atom and membership calculations unchanged. For each fixed compound formula, the negation and existential clauses give definable deciding and witness classes. Restricted density below a condition can be made global by including all conditions incompatible with it. External countability yields the necessary generic through any specified condition. No assertion about Power Set in a full class-forcing extension is used.

With F1 repaired, the two applications to immediate subnames give the desired sets. For Separation the positive pairs retain their conditions when the orbit is taken. For Collection, minimizing witness rank and then coordinate height is legitimate for a nonempty definable class of ordinal bounds. With both bounds fixed the candidates form a set, so all minimizing witnesses can be kept and Replacement applied to the selected pairs. The orbit of those witnesses can be put under the largest condition. Extra values do not harm Collection.

### Localization and the pure kernel, lines 340–430

The set \(K_F\) is finite even for supports meeting limit heights, since a supported row determines one column height and each live supported node contributes at most one prefix there. A first prefix outside the protected tree cannot have positive limit height. Among the finitely many protected paths one would extend cofinally many shorter prefixes, hence their union. Distinct first free prefixes are incomparable and can be exchanged with distinct unused siblings or roots. Moving columns alone suffices. A residual overlap in a protected row has both endpoints fixed. Above height \(\eta+1\) that row and a generating path for its column must both come from \(F\). Other conflicting bits can be flipped without moving either name. With empty support for the tested name the same argument needs no initial product.

For Power Set the finite function \(k\) is in the ground. The defining relation for the projected name is a Separation on a set even though it quantifies over full conditions. Its original support \(F\) works globally because every action in the stabilizer fixes the exceptional coordinates and their bits and commutes with projection. If a projected condition occurs in the generic, every condition in the generic agrees with its original witness on common low coordinates and on the exceptional coordinates. This gives the necessary converse inclusion by the movement lemma. The family of all normalized names is a set with an invariant aggregate name. Filtering by Separation is legitimate at this point. Pure check names allow removal of the entire low segment, yielding ground subsets of each pure ground set. Name rank bounds supply the ordinal ranks needed for induction.

### The pairs and the amorphous model, lines 432–604

The row action changes the finite modification parameter by the permuted parameter followed by symmetric difference with the flipped columns. Thus it preserves the full class of modifications literally as a name. At every fixed height different rows disagree on arbitrarily many live columns by density. Limit paths separate at earlier restrictions. The extra rows never act as columns. At a fresh pair the swap and the correcting flips have support disjoint from the protected rows of the function and use no coordinates of the chosen value name. The original and transformed conditions are compatible. This excludes splitting at each fresh index separately with a single finite exceptional set for the given function.

In the second interpretation the old atoms occur in labels, while the objects of the new universe are coded solely by the new atom and set constructors. The definable class of codes is closed under the required translated operations. Conjugating a translation by a finitary permutation changes only finitely many graph entries. Fixing the exceptional points and their images gives the required normality. The finite translation subgroup acts within its cosets, and equivariant finite exchanges give transitivity outside the finitely many cosets meeting the point support. This proves amorphousness internally. The graph classes \(d_b\) are distinct, invariant and hereditarily supported, including their finite edits. The recursive code \(e\) therefore has individually fixed values. The comparison to the old target \(Z\) uses the map on codes in \(U\), so it makes no assumption that this map is in \(N\). The transfer preserves exactly the indices split.

### The final forcing and finite Cohen extensions, lines 606–736

For an antichain the fraction \(2^{-n}\) of total assignments extending an \(n\)-bit condition shows that no finite subfamily of size \(2^n+1\) can occur at that size. This implies finiteness in ZF by finite induction. A well-ordered family of finite subsets of an amorphous set has finite union. Otherwise the least index contributing a new point at each step defines a sequence of nonempty disjoint finite differences. Alternating their unions contradicts amorphousness. No choice of points is made. This justifies both the antichain conclusion and the later union over \(\lambda\times\omega\). Labeling by the generic bits uses only coordinate density and a fresh integer for each two distinct atoms.

I checked the following steps in the finite Cohen extension argument.

1. A coordinate changing a sign occurs in the witnessing domain. Hence \(D_{\xi 0}\) is empty. For a finite selection of distinct sensitive coordinates at size \(n>0\), choose their witnesses by finite choice. If one total assignment extends \(p_i,p_j\), then \(p_i\) must conflict with \(p_j^{c_j}\) at \(c_j\) itself. Thus the domain of any one extended \(p_i\) contains every coordinate indexed by a witness extended by that assignment. This counts indices even if some witnesses coincide. Counting assignments on the union of the finite domains gives \(k2^{-n}\le n\). This proves the claimed finite bound without a maximal antichain.
2. If \(p\) forces membership and \(p^c\) fails to do so, a stronger condition \(q\le p^c\) forces nonmembership by density closure. Then \(q^c\) is a positive witness whose flip is negative. For the opposite starting sign, failure to force nonmembership gives a positive extension directly. Hence outside \(F\times\omega\) every finite string of flips preserves each decision. An opposite decision below the restriction would then be compatible after changing finitely many disagreements. Density closure gives the decision at the restriction itself.
3. Enumerating the single finite set \(F\) in \(N\) gives a copy of the finite product of Cohen forcing. Projection lifts every ground dense requirement. The relation \(R\) uses parameters involving atoms but is a set of pure ordered pairs in \(N\), hence belongs to \(M\). The restricted decisions recover \(Y\) from the projected generic and \(R\). The projected filter is pure and is determined by its finitely many binary sequences. Evaluating each ground name in the kernel proves the reverse containment of this intermediate extension in the kernel.
4. Coding a map between ordinals by a set of ordinals uses a fixed ground well-order of their product. Over \(M\), countable forcing bounds the possible values for a fixed argument by a countable ground set. A purported collapse of an uncountable ground cardinal or decrease of an uncountable ground cofinality contradicts the ground bound on the whole range. Ground witnesses remain available and finite and countable cases are absolute. The conclusion does not require placing all ordinal maps simultaneously in one finite extension.

### The forcing appendix, lines 738–811

The name convention agrees, after reversal of pair coordinates, with [Yao, §3.1, Definitions 21–22](https://arxiv.org/pdf/2212.13627#page=12). The recursion for equality and membership strictly decreases the sorted pair of name ranks because one argument is replaced by a proper immediate subname. Atom cases are terminal. Membership is closed under density by composition, and equality by applying the lower-rank membership closure below every common extension. When equality fails to be forced, the displayed failure of an inclusion can be strengthened to block every subsequent condition forcing the lower-rank membership. A generic meeting this alternative witnesses actual inequality. This verifies the atomic truth argument. Induction on formulas gives density closure and the use of decisions in the finite Cohen argument.

For set forcing the ground set of condition–subname pairs admitting a witness name is formed by Separation. Ground Collection supplies a covering set of witnesses without a maximum principle. The collection of ground subsets of \(P\times D\) suffices for the internal power set because each actual subset has its own name consisting of positive membership pairs. The ambient set of atoms allows rank bounds for Collection from Replacement. Finally, the kernel contains every ambient subset of a pure set and the pure witnesses required for relativized Collection. These arguments do not require Choice in the model with atoms.

## Limits of this check

The two public sources above were checked for the cited definitions. The earlier tree and translation framework was compared with §§4–6 of *Amorphous atoms and the genericity of HOD over the pure kernel*. The proofs needed for this paper are presented directly in D1. This check does not rely on broader conclusions of the predecessor manuscript. F1 is the sole required mathematical correction identified here.
