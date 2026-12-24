# From a consistency hypothesis to the class union

Mathematical note H3 for v1.0.0, accompanying [Proposition 7.1](../../manuscript/power-set-omega-one.tex#L1109) and [Remark 7.2](../../manuscript/power-set-omega-one.tex#L1202).

## The metatheory

For relative consistency work in ordinary ZFC. From consistency of ZF obtain a countable model by the Henkin construction. In a countable expanded language add witness constants for existential sentences one at a time, each fresh for the sentence and the earlier finite list of additions. An inconsistency introduced by a fresh witness would, by generalizing on the constant, give an inconsistency without it. Decide all sentences one at a time preserving consistency, scheduling witness axioms for the enlarged languages as well. The quotient of closed terms by provable equality in the complete theory is countable and satisfies it by formula induction. Taking the constructible inner model inside this structure gives a countable model $N$ of ZFC and $V=L$. Transitivity and standard natural numbers have not been assumed.

The class product and the group of finite changes to its later coordinates have uniform first-order definitions in $N$. The initial group is one set, even though its action on the countably many blocks allows simultaneous moves. Countability on the outside permits meeting every dense subclass definable in $N$ by a standard formula with parameters there. The projection of the resulting filter to any prefix meets every internal dense subset. We never evaluate names by external recursion along the membership relation of $N$.

## Set prefixes and quotient truth

For a prefix algebra $B$ computed in $N$, let $U$ be the induced generic ultrafilter. If $S$ is an internal subset of $B$, then

$$
\bigvee S\in U \quad\Longleftrightarrow\quad
(\exists b\in S)\ b\in U .
$$

In $N$ the nonzero conditions below a member of $S$ or below the complement of its join are dense. Genericity gives the forward implication. This argument does not require completeness of $U$ for externally given families.

For each **fixed** formula, use atomic Boolean values computed by internal rank recursion. The equalities and substitution inequalities for these values are the ordinary Boolean identities proved in set forcing. In particular equality modulo $U$ is a congruence. Negation and conjunction use Boolean complementation and meet. For an existential quantifier take the join of the set of possible values for the matrix at names. Even though all names form a proper class, the values are a definable subclass of $B$, hence a set, and one may collect representative names in $N$. This works with the quantifier restricted to the hereditarily symmetric names, with the subgroups used here or with the hybrid restrictions. The displayed equivalence proves the existential step of the external truth lemma. The internal theorems that the axioms have value one thus apply to the quotient. The assertions about names, their ranks, and choices of witnesses for internal sets are all assertions of ordinary ZFC used in $N$.

Atomic values on a shorter prefix embed completely into those on a longer one. An antichain maximal on the shorter prefix remains maximal by projecting any condition. The join test lifts every membership in a shorter name back to an immediate child on that prefix. This proves the end-extension assertion without any external well-foundedness. For restriction of the action it matters that all conditions used in class names have nonzero local Boolean entries. An automorphism of a completion need not permute the chosen raw dense subset.

## The class relation and Collection

Give each atomic assertion its value on a prefix covering all names and conditions in it. For each fixed class forcing formula the recursion for conjunction, negation and dense existential witnesses is a definition in $N$. Equivariance is proved by moving extensions and names. If forcing the matrix at some name is impossible below a condition, that condition forces the negation of the existential. Otherwise there are extensions displaying names. Applying genericity to the resulting dense class gives the existential step. The same induction gives regularity by pulling a dense set of decisions below every extension. This is a scheme in the ground language.

For parameters on a prefix and a condition $(p,s)$ forcing a formula, every extension of $p$ is compatible with a translate of $(p,s)$ by a tail automorphism. Internally the supports of those two conditions have finite union. It suffices that the ground verifies the simultaneous move on that finite union. This is why a nonstandard number of coordinates presents no new demand for choice in the external proof.

For Collection, on the set of pairs (child name, prefix condition) admitting a forced witness, choose one pair of a tail and a witness name in the ground. The ground takes a strict bound on their name ranks. At an actual member with a witness, a condition supplied by the class truth lemma provides an eligible pair with prefix in the generic. Moving the chosen tail and witness makes the conditions exhibiting a witness below the bound dense below that prefix. Consequently the generic sees such a witness. All these moves preserve name rank. There is already a set containing the witnesses, since a sufficiently long prefix supplies a stabilized rank segment. Its correctness uses only pairwise comparison of set stages. A missing subset at any earlier step would be seen at a longer stage contradicting that comparison. This prevents circular use of Collection.

## Nonstandard indices in the conclusion

For an internal ordinal $a$ any proposed existential certificate is an element of some prefix. On a common prefix containing it and the factors through $a$, all tests of its bounded matrix are unchanged. All arguments about the finite support, cofinality split, Boolean computation and the induction up to $a$ are set forcing arguments there. For the other direction that prefix has the canonical ground tables, the club tuple orbits and all section sets needed for the true heights through $\theta_{a+1}$. Its complete certificate persists in the union. This proves the one standard assertion universally quantified over the internal ordinals. Verifying the assertion at only the externally well-founded indices would have been insufficient.
