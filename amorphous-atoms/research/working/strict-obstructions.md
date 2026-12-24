# Two obstructions from strict amorphousness

## Statements

Work in a universe \(U\) of ZFA with Foundation, Collection and a set \(A\) of all atoms. Choice is not assumed. Let \(W=\operatorname{Ker}(U)\) be the pure kernel. It is a transitive model of ZF with the same ordinals. Throughout, *strictly amorphous* means that \(A\) is infinite, every subset of \(A\) is finite or cofinite, and in every partition of \(A\) into finite sets only finitely many blocks have size greater than one.

**Theorem 1.** If \(A\) is strictly amorphous, then \(\operatorname{HOD}^U\) is a set-forcing extension of \(\operatorname{HOD}^W\). If in addition \(A\) admits no injection into a pure set in \(U\), the two classes are equal.

**Theorem 2.** If \(A\) is strictly amorphous and \(W\models\mathrm{ZFC}\), then for every set-forcing extension \(U[G]\), the pure kernel \(\operatorname{Ker}(U[G])\) has arbitrarily large weakly Löwenheim–Skolem cardinals. In fact the hypothesis on \(W\) can be weakened to \(\mathrm{ZF}+\mathrm{SVC}\). The cardinals produced can be taken of cofinality \(\omega\).

Here SVC is the assertion that there is a fixed set \(S\) such that each nonempty set is a surjective image of \(\delta\times S\) for some ordinal \(\delta\). The same formulation in a model with atoms allows \(S\) to contain atoms in its transitive closure. The distinction matters after forcing.

The finite-support argument below develops the strict case in §§1–2 of *Amorphous atoms and the genericity of HOD over the pure kernel*. The two additional steps are to use the entire set of bounded pure labels of the specified size as a single set parameter and to build pure elementary submodels from a covering set which can itself involve atoms.

## 1. Pure-valued tables

Suppose first that \(A\) is strictly amorphous and has no injection into a pure set. This persists on deleting any finite subset. An injection on the remainder could be extended by separately tagging the finitely many omitted points with natural numbers. Both amorphousness properties also persist on a cofinite subset by adjoining the omitted points as singleton blocks to a partition.

Write \(A^{\underline n}\) for the injective \(n\)-tuples from \(A\). A finite support for a function on \(A^{\underline n}\) is a finite \(D\subseteq A\) such that the value is unchanged by each finitary permutation of \(A\) fixing \(D\) pointwise. A finitary permutation moves only finitely many points.

**Lemma 3.** For every pure set \(P\) and every \(f:A^{\underline n}\to P\) in \(U\), there is a least finite support under inclusion.

**Proof.** For any function \(g:A\to P\), an infinite image would imply that each fiber is finite. Indeed, an infinite fiber is cofinite. Strictness applied to the partition into nonempty fibers would then make all but finitely many fibers singletons. Labeling the points of singleton fibers by their images and tagging the finitely many other points separately gives an injection into a pure set. Thus the image is finite and one fiber is cofinite. The same proof applies on any cofinite subset.

Whenever two finite sets support a function, their intersection supports it. The pointwise stabilizer of the intersection is generated, among finitary permutations, by the two stabilizers. It suffices to factor a transposition \((u\,v)\) of points outside the intersection. When its two points lie in opposite differences of the supports, use
\[
(u\,v)=(u\,w)(v\,w)(u\,w)
\]
with \(w\) outside both supports and distinct from the two points. In every other case one stabilizer already contains the transposition. Hence any finite support of minimum cardinality is least.

Induct on arity, simultaneously for cofinite subdomains. Arity zero is immediate, and arity one follows from the cofinite fiber. At arity \(n+1\), take the section \(f_a\) on \((A\setminus\{a\})^{\underline n}\) with first entry \(a\). By induction it has a least finite support \(E_a\) in this complement. Leastness gives the whole family by Replacement. The map \(a\mapsto |E_a|\) into \(\omega\) has finite image, so fix a common bound \(k\).

Draw a directed edge from \(a\) to each member of \(E_a\). There are at most \(k\) vertices of infinite indegree. Otherwise \(k+1\) cofinite predecessor sets would have nonempty intersection. Delete the vertices of infinite indegree. In the remaining undirected graph every vertex has finite degree. Each component is finite. If a component were infinite, its successive distance spheres about one vertex would be finite and all nonempty, giving disjoint infinite unions of even and odd spheres. Applying strictness to the partition into components, with deleted vertices taken as singletons, shows that only finitely many edges remain. Enlarge the deleted set to a finite \(D\) containing all their endpoints. Thus \(E_a\subseteq D\) whenever \(a\notin D\).

Fix a finite enumeration of \(D\). For \(a\notin D\), the section \(f_a\) is determined by its values on the finitely many patterns describing which tuple entries equal which enumerated points of \(D\). All these patterns are realized, and any one realization can be carried to any other of the same pattern by a finitary permutation fixing \(D\cup\{a\}\). Consequently the tables for \(a\notin D\) are elements of one pure set of functions on a finite set of patterns. By the unary argument the table is constant outside a further finite exceptional set \(D'\). Now
\[
D\cup D'\cup\bigcup_{a\in D\cup D'}E_a
\]
supports \(f\). At the exceptional first entries the section supports apply directly, and elsewhere the identical tables give invariance. This proves the lemma. \(\square\)

## 2. Expressions, representation and truth

Use pure, well-founded expression codes. An expression of arity \(n\) is either a leaf selecting one of its \(n\) argument atoms, or a set constructor with a set of instructions \((e,p)\). Here \(e\) is a child expression of arity \(m\), and \(p\) is a partial matching between \(n\) and \(m\), coded by a finite partial bijection. Record arities and use disjoint tags. With an injective argument tuple \(\vec a\) from an infinite alphabet of atoms \(D\), interpret the constructor by collecting all
\[
\operatorname{val}_D(e,\vec b)
\]
where an instruction \((e,p)\) occurs, \(\vec b\in D^{\underline m}\), and \(a_i=b_j\) holds exactly for the pairs \((i,j)\in p\). The empty instruction list gives the empty set. The syntax is definable on pure objects with ordinary ranks decreasing from parent to child. Evaluation on a fixed expression is a set recursion on its subexpressions with their possible tuples. Every pure object has a canonical expression of arity zero by applying the set constructor to the canonical expressions of its members with empty matchings.

**Lemma 4.** Under the assumptions of Lemma 3 every object of \(U\) is the value on \(A\) of a pure expression with a finite tuple of atoms.

**Proof.** Use induction on rank. Atoms are represented by leaves. For a set \(x\), bound by an ordinal \(\beta\) the ranks of expressions needed to represent its members. Take the supremum of the successors of their least possible expression ranks, using Replacement. This chooses no tuple or expression. Let \(C_n\in W\) consist of all arity-\(n\) expressions in \(V_\beta^W\). The table
\[
\vec a\longmapsto
\{e\in C_n:\operatorname{val}_A(e,\vec a)\in x\}
\]
has values in \(\mathcal P^W(C_n)\), since every subset in \(U\) of a pure set is pure. Let \(D_n\) be its least support. The union of the \(D_n\) is finite. Otherwise the successive nonempty differences of the partial unions, in increasing order, split into two infinite disjoint unions. This argument uses no enumeration of the individual differences.

Enumerate the finite union by \(\vec d\). For each \(e\in C_n\) the membership of its value in \(x\) depends only on the cross-equality pattern of its tuple with \(\vec d\). Indeed, any two such tuples realizing the same pattern are carried to one another by a finitary permutation fixing \(\vec d\). List all successful \((e,p)\) over all \(n\). This is a pure set by Separation on the bounded family of candidate instructions. Its constructor at \(\vec d\) gives exactly \(x\), by the bound \(\beta\). \(\square\)

For truth comparison, in \(W\) give the formal alphabet \(\omega\) atom tags distinct from its tagged sets. Use as the interpreted universe just the values of pure expressions with tuples of these formal atoms. This is a definable class for fixed-formula interpretation. It need not be the full hierarchy over the formal atoms.

**Lemma 5.** For each fixed formula in the language with atom predicate, truth in \(U\) agrees with truth in this interpretation in \(W\) on matched lists of expression values. Matching means the same expressions with the same equalities among all argument positions across the entire finite list.

**Proof.** Any matching extends in either direction to one further finite tuple, since each alphabet is infinite. For atomic formulas use induction on the two expression ranks sorted in descending order. A leaf is an atom and a constructor is a set. Equality of leaves is read from the matching. For membership in a constructor, match an argument tuple for an indicated child and reduce to equality with its lower-rank expression. For equality of two constructors, match each child realization on one side and then a corresponding child of the other constructor witnessing its inclusion. Extend the finite matching throughout this comparison and use equality at lower ranks. Doing this in both directions gives extensional equality. In each reduction at least one rank decreases and neither increases.

Boolean operations preserve agreement. At an existential quantifier, every witness in \(U\) has a representation by Lemma 4 and every witness in the interpretation has one by definition. The matching extends to its argument tuple. This gives both directions of the induction. Canonical pure constants correspond under the comparison. \(\square\)

## 3. The HOD comparison

Every transposition of atoms acts recursively as an automorphism preserving each rank over \(A\). Thus no atom of \(A\) is ordinal definable and every member of \(\operatorname{HOD}^U\) is pure. Definability of the kernel gives \(\operatorname{HOD}^W\subseteq\operatorname{HOD}^U\). For uniform ordinal definitions one can use the usual codes consisting of an ordinal rank, a formula number and a finite tuple of ordinal parameters, with satisfaction in the corresponding rank over the set of atoms. The codes use only ordinals. Reflection for any fixed finite list of formulas follows by repeatedly bounding the least witness ranks on a set of arguments and taking the union of the resulting increasing sequence of ranks. This gives the usual equivalence with ordinal definability and the definable well-order of ordinal-definable objects. All translations below concern fixed formulas, including the fixed predicate for satisfaction in a specified set structure.

If \(A\) has no injection into a pure set, Lemma 5 translates every ordinal definition of a pure object in \(U\) into one in \(W\). Test each candidate in \(W\) using its canonical pure expression and use the same ordinal parameters. Uniqueness is preserved. Apply this to every object in the transitive closure of a member of \(\operatorname{HOD}^U\). This proves equality in Theorem 1 in this case.

**The case of pure labels.** Suppose \(A\) injects into a pure set. Its image gives a pure set bijective in \(U\) with \(A\). Fix an ordinal \(\theta\) large enough that
\[
K=\{S\in V_\theta^W:U\models A\text{ is bijective with }S\}
\]
is nonempty. The set \(K\) is pure and ordinal definable in \(U\) since \(A\) is the set of all atoms. In particular \(K\in W\). It is unnecessary to assume \(K\in\operatorname{HOD}^U\) or that \(K\) is ordinal definable in \(W\).

For every \(S\in K\), interpret in \(W\) the full tagged hierarchy with atoms indexed by \(S\). A bijection in \(U\) between \(A\) and \(S\) gives an isomorphism by recursion. In the forward direction every code so produced is pure and belongs to \(W\). In the reverse direction decoding any valid code is a recursion in \(U\). Pure objects correspond canonically. Hence every ordinal definition over \(U\) of a set of ordinals translates over \(W\) using the single parameter \(K\) and ordinals. For instance, quantify existentially over \(S\in K\) and test the translated formula. All such choices give the same answer.

Here is the direct Vopěnka argument. In \(W\) put \(Z=V_{\theta+1}^W\), so \(K\in Z\). Index the nonempty ordinal-definable subsets of \(Z\) by their positions in the canonical ordinal-definable well-order, writing \((B_i)_{i<\lambda}\) for this enumeration. In \(W\) it is an ordinal-definable sequence, without any requirement that its entries be hereditarily ordinal definable. The partial order on \(\lambda\) given by
\[
i\le_{\mathbb P} j\quad\Longleftrightarrow\quad B_i\subseteq B_j
\]
is in \(\operatorname{HOD}^W\). Put \(G_K=\{i<\lambda:K\in B_i\}\). It is a filter because nonempty intersections of two conditions are represented. If \(D\in\operatorname{HOD}^W\) is dense, then \(Z\setminus\bigcup_{i\in D}B_i\) is ordinal definable in \(W\). Were it nonempty, it would represent a condition with no strengthening in \(D\). Thus \(G_K\) meets \(D\).

The set of ordinals \(G_K\) is ordinal definable in \(U\), by relativizing the enumeration to \(W\) and using the definition of \(K\) in \(U\). Consequently \(G_K\in\operatorname{HOD}^U\). Evaluating names in \(\operatorname{HOD}^W\) at this filter gives
\[
\operatorname{HOD}^W[G_K]\subseteq\operatorname{HOD}^U.
\]
Indeed each ground name and its subnames are hereditarily ordinal definable in \(U\), and recursive evaluation with this ordinal-definable filter preserves hereditary ordinal definability.

Conversely, if \(Y\subseteq\mu\) is ordinal definable in \(U\), let \(\psi\) be a translated formula over \(W\) such that
\[
\xi\in Y\quad\Longleftrightarrow\quad W\models\psi(\xi,K,\vec\alpha)
\qquad(\xi<\mu).
\]
In \(W\) form the sequence of indices of the sets
\(\{z\in Z:\psi(\xi,z,\vec\alpha)\}\), with unused index \(\lambda\) for the empty set. This sequence is ordinal definable in \(W\) and consists of ordinal data, so belongs to \(\operatorname{HOD}^W\). Membership of its entries in \(G_K\) recovers \(Y\).

Finally for \(x\in\operatorname{HOD}^U\), enumerate the transitive closure of \(\{x\}\) in the canonical ordinal-definable order. The resulting membership relation on an ordinal and the distinguished index for \(x\) are ordinal definable in \(U\). The relation can be coded by a set of ordinals using the lexicographic well-order of the product. It belongs to \(\operatorname{HOD}^W[G_K]\) by the preceding argument. Its Mostowski collapse there recovers \(x\). This is legitimate because the relation is well-founded in \(U\) and the generic extension is a transitive subclass of \(U\). This proves the reverse inclusion and Theorem 1. No intermediate-model theorem is required.

## 4. A fixed covering set

Assume \(A\) is strictly amorphous. Suppose \(W\models\mathrm{SVC}\), witnessed by a set \(S_0\in W\). If \(W\models\mathrm{ZFC}\), take \(S_0\) to be a singleton. In that case \(A\) cannot inject into any pure set because pulling back a well-order would contradict amorphousness.

**Lemma 6.** Under these hypotheses \(U\) has a fixed set \(S\) such that every nonempty set is an image of some \(\delta\times S\). The same \(S\) works in every set-forcing extension of \(U\).

**Proof.** If \(A\) has no injection into a pure set, take \(S=S_0\times A^{<\omega}\). For any nonempty \(Y\in U\), by Lemma 4 and Replacement there is an ordinal \(\beta\) such that each member is represented by some expression in \(V_\beta^W\). The pure set \(C\) of all such bounded expressions is covered in \(W\) by some \(\delta\times S_0\). Evaluate the expression specified by the first two parameters at the finite tuple supplied by the last parameter. Use a fixed element of \(Y\) for a tuple of the wrong form or a value outside \(Y\). This is the required surjection. For \(W\models\mathrm{ZFC}\) the singleton factor can be omitted.

If instead \(A\) admits pure labels, use the coding isomorphism of §3. The member codes of \(Y\) form a pure set in \(W\), covered by some \(\delta\times S_0\). Decode using the labeling in \(U\). In this case \(S_0\) itself works.

In a set-forcing extension, let \(Y=\dot Y^G\) be nonempty. With the name convention of atoms and sets of condition–name pairs, let \(D\) be the ground set of immediate subnames of \(\dot Y\). A ground surjection from some \(\delta\times S\) onto \(D\), followed by evaluation at \(G\), covers \(Y\). Replace any extraneous values by one fixed member of \(Y\). This needs no choices of representatives for the members of \(Y\). \(\square\)

## 5. Pure elementary submodels from a possibly impure covering set

This last argument is independent of amorphousness. Let \(U'\) be any universe of ZFA with a set of all atoms and a fixed covering set \(S\) as in Lemma 6. Write \(W'=\operatorname{Ker}(U')\). All auxiliary constructions in this section take place in \(U'\). We need no assertion that \(S\) is pure or that \(W'\) satisfies SVC.

For an ordinal \(\gamma\), put
\[
L_\gamma=(S\sqcup V_\gamma^{W'}\sqcup\omega)^{<\omega},
\qquad
b_\gamma=\mathfrak h^{U'}(\mathcal P^{U'}(L_\gamma)),
\]
where \(\sqcup\) is tagged disjoint union and \(\mathfrak h(D)\) is the least ordinal not injecting into \(D\). Hartogs' theorem holds for sets with atoms by considering well-orderings of subsets. Every ordinal which is a surjective image of \(L_\gamma\) is less than \(b_\gamma\), by injecting it into the power set via its fibers.

There are arbitrarily large uncountable initial ordinals \(\kappa\) with
\[
\forall\gamma<\kappa\quad b_\gamma<\kappa .
\]
Indeed, above any prescribed ordinal choose an uncountable initial ordinal \(\kappa_0\), then take
\[
\kappa_{n+1}=\mathfrak h^{U'}\!\left(
  \sup(\{\kappa_n\}\cup\{b_\gamma:\gamma<\kappa_n\})
\right),\qquad
\kappa=\sup_{n<\omega}\kappa_n .
\]
Hartogs of an ordinal strictly exceeds that ordinal, so this produces a strictly increasing sequence of initial ordinals. Its supremum is initial and has the stated closure. The ordinal sequence is pure. Also \(W'\) and \(U'\) agree on well-ordered cardinals, since all maps between ordinals are pure. Thus \(\kappa\) is uncountable of cofinality \(\omega\) in \(W'\).

Fix \(\gamma<\kappa\le\alpha\) and \(x\in V_\alpha^{W'}\). Choose in \(U'\) a surjection
\[
F:\delta\times S\longrightarrow V_\alpha^{W'} .
\]
Set \(R=V_\alpha^{W'}\). For every formula \(\varphi(y,\vec z)\) of set theory and finite tuple \(\vec u\) of the proper length from \(R\), if \(R\models\exists y\,\varphi(y,\vec u)\), let \(i(\varphi,\vec u)\) be the least \(i<\delta\) for which some \(s\in S\) has
\[
R\models\varphi(F(i,s),\vec u).
\]
Use the entire row \(F[\{i\}\times S]\) for that tuple. This takes the least ordinal, without having to choose any witnessing \(s\).

Explicitly, make finite terms with constants for \(x\) and the elements of \(V_\gamma^{W'}\). Given terms for \(\vec u\), a formula \(\varphi\) and \(s\in S\), allow a new term with value \(F(i(\varphi,\vec u),s)\) when the index exists and value \(x\) otherwise. Let \(H\) consist of the values of all these terms. The terms are coded by finite strings in \(L_\gamma\), using natural-number tags, arities and formula codes and a distinguished token for \(x\). A default value \(x\) on malformed strings gives a surjection \(L_\gamma\to H\). Neither \(\delta\) nor \(x\) needs to occur among the variable symbols of the alphabet.

Now \(V_\gamma^{W'}\subseteq H\) and \(x\in H\). For a finite list of parameters in \(H\), take a representing term for each. Only finite choice is needed. Every true existential instance at these parameters has some witnessing value in the row included by the term construction. The Tarski–Vaught criterion gives \(H\prec R\). The set \(H\) is pure since all its members are pure. Both structures are pure sets, and satisfaction in them is absolute between \(U'\) and \(W'\), so \(W'\) has the same elementary submodel.

Let \(T\) be its transitive collapse and \(\rho=\operatorname{rank}(T)\). The collapse is pure and absolute. For any pure transitive set \(T\), the ranks of its elements fill \(\rho\). Indeed for \(\xi<\rho\), take the least element rank at least \(\xi\). If larger than \(\xi\), some member of an element of that rank has rank at least \(\xi\) and strictly smaller, contradicting transitivity and minimality. Thus in \(U'\) there are surjections
\[
L_\gamma\twoheadrightarrow H\twoheadrightarrow T
   \twoheadrightarrow \rho .
\]
It follows that \(\rho<b_\gamma<\kappa\), giving \(T\in V_\kappa^{W'}\). The maps starting with \(L_\gamma\) need not belong to \(W'\). Only the resulting ordinal bound and the pure submodel and collapse are used there.

This is precisely the weak Löwenheim–Skolem requirement in [Usuba, Definition 1.1(1)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2164-13.pdf#page=1). Applying this argument to \(U'=U[G]\) by Lemma 6 proves Theorem 2.
