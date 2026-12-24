# Bounded formulas and the lower limit on parameters

Mathematical note H4 for v1.0.0. See [Proposition 1.2](../../manuscript/power-set-omega-one.tex#L118) and [§12](../../manuscript/power-set-omega-one.tex#L2102).

## Positive definitions

For a proposed value $X$ at $a$, let $\Phi(a,X,\Omega)$ ask for a certificate with the four parts in the proof of Theorem 1.1. Require $a$ to be an ordinal. The following expansions address possible hidden universal quantifiers.

1. Every diagram has a specified domain. To verify an indexed table, require exactly one entry for each index and check that every listed pair has such an index. When verifying a claimed image or union, check both inclusions. The finite-tuple domain is checked by including the empty tuple, checking finite entries and checking closure under appending a letter. Induction on length proves exhaustiveness. These rules allow function evaluation and finite linear combinations to be written with bounded quantifiers.
2. Use the least nonzero limit ordinal for $\omega$. Supply tables of finite syntax and truth for each indicated set structure. Test the Boolean clauses and quantification over the given universe on all tuples. At a constructible successor level apply this to the preceding level and require the full range of defined subsets. Use the order of first introduction and then of least defining codes. This does not guess a transitive structure satisfying a fragment of $V=L$. Each indicated level must result from the recursion itself.
3. For the clubs the parameters are $\Omega$ and the computed stationary sets. A nonempty set of club families has no automatic simultaneous enumeration. Verify the sequence of families, and for each row find at least one injection in a supplied set of candidates. Similarly for the later presentations and constructibility witnesses. For an actual witness, Collection over the set of indices supplies such a set. Soundness requires only the bounded quantifier over this set at each index.
4. The raw forcing and name calculations take place in the supplied $L_{t_{a+1}}$. They can have arbitrary first-order quantifier complexity *before* relativization. The proof of Lemma 12.1 supplies all the powers and recursion tables needed for correctness in that level. The order is supplied by step 2. Its restriction can be consulted even for a last successor level. No assertion that the candidate level is an elementary submodel occurs.
5. The outside tests do not ask whether all branches or all functions in the universe were supplied. In the initial system use admissibility and splicing. For frames use nonemptiness and invariance under the listed ground group. For sections use closure and existence of independent tuples of every finite size. When a possible variant of an old section must belong to the given family, quantify over finite prefixes from the exact tuple set, then require a member of the family agreeing with the prefix and the old tail. Checking that a prefix can be used is bounded by the given spaces and projections. The proofs of §§8 and 10 convert these local conditions to exhaustiveness.
6. Use the exact finite tuple domain again in §11. The table equation asks for equality to a set of entries of the same table. Its two implications quantify over the listed children, joint tuples and entries. Its domain is precisely the supported name and orbit pairs. The output is its full range.

Let $D(s,\psi)$ denote the syntactic substitution $(\exists\Omega\in s)\,\psi(\Omega)$, moving any existential witnesses to the front. With $s=\{\omega_1\}$ the positive test for $x=\mathcal P(y)$ is

$$
D\left(s,\ \exists a\,\exists X\left[
\Phi(a,X,\Omega)\land y\in X
\land(\forall u\in x)\ u\subseteq y
\land(\forall u\in X)(u\subseteq y\to u\in x)
\right]\right).
$$

The complementary test exhibits an extraneous member of $x$ or a missing subset of $y$. The hierarchy complement is nonordinal input or existence of a different accepted value. Neither complement has an unbounded universal quantifier. In particular no formula in the argument needs to recognize $\omega_1$ without its supplied parameter.

## A choice-free version of the countable diagram argument

The historical $\omega_1$ draft collapses a transitive set to countable size by forcing. Instead use a tree in $L[r]$ on integers and ordinal labels, with $r$ coding equality and membership on the transitive closure of the parameter. Use countably many formal names for witnesses and enforce the local truth rules for all membership formulas. The names of witnesses are just additional constants, with recursively generated indices. Substitution of equals concerns the membership language.

In the ambient universe, take the set of all finite strings admitting an interpretation of the finitely many names involved in the actual transitive witness set. Require the formal witness names already used, including all nested names, to denote witnesses whenever their parent formula is true. Fix the constants for the parameter's closure as prescribed in advance. A new entry can be filled using finitely many actual existential choices, and if the entry asks for an index in the parameter closure take the least suitable integer when one is needed. This produces a set of nodes with no terminal node in that set. It does not produce a branch by choice. Every finite string of integers and ordinals used here belongs to $L[r]$.

If there were no branch there, the reverse extension relation would have a rank in $L[r]$ by choice there. A minimum-rank realized node gives an immediate contradiction. Thus a branch exists there. The ordinal labels along it ensure well-foundedness of the coded relation in the ambient universe, irrespective of upward absoluteness for arbitrary well-foundedness assertions. The collapse preserves the marked parameter because every predecessor of a marked constant is another such constant modulo equality. The bounded witness survives the collapse. This rules out uniqueness for an uncountable value such as $\mathcal P(\omega)$.

For a purported graph of power set from any hereditarily countable parameter, combine it with $\omega$ using pairing. The resulting parameter is still hereditarily countable in ZF. The singleton of a smaller ordinal than $\omega_1$ is such a parameter as well.
