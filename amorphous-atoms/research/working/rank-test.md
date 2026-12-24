# Comparing injections through two codings

Mathematical verification note, December 24, 2026. Written for the combined paper. This is a new argument about the construction in §§5 and 8. It is not an early draft of the predecessor.

## The transfer problem

Suppose an old universe $U$ with atoms $B$ constructs an interpreted universe $N$ with atoms $A$. The old universe can see a code $c(y)$ for each new object $y$. The new universe has no obligation to recognize the original $B$. For a test involving injections there are two distinct requirements.

1. With an indexed family $(x_\zeta:\zeta<\mu)$ already in $U$, give each $x_\zeta$ a new representative and ensure the **whole indexed function** belongs to $N$.
2. If $N$ admits an injection on $\mu$, recover in $U$ a function with domain the actual ordinal $\mu$ and values that code the original outputs. It would be insufficient just to know the external cardinality of the range of a class map.

In the Boolean translation model, $c$ is the defining representation of $N$ inside $U$. For the first direction let $e$ be the recursion on old objects that uses the finite-change class of each translation. Each $e(x_\zeta)$ is fixed individually under the group of finitary permutations. Its code is obtained uniformly in $U$. Keeping the ordinary ordinal $\zeta$ in each ordered pair, form the code of the function whose value there is $e(x_\zeta)$. Its graph is hereditarily supported, with empty support at the root. Thus it gives a function in $N$. Applying $e$ blindly to the original graph would instead tag the arguments and the pair constructors.

In the reverse direction work with the code of the entire new graph. Compute the canonical $c(\zeta)$ in $U$ for each ordinal argument. Reading the ordered pair constructor on codes recovers exactly one old code for the corresponding output. Replacement in $U$ gives the desired function on the original ordinal. The equality and distinction of values follow from uniqueness of the tagged code. This reading requires neither $e$ nor an internal inverse to $e$ in $N$.

## A cardinal bound with no choices in the symmetric model

Let $D$ be a ground set of names representing every actual value at the target level of $U$. For a hereditarily symmetric name of an injection choose a condition $p$ in the generic forcing functionality, injectivity and domain $\mu$. For each representative $z\in D$ put

$$
T_z=\{\zeta<\mu:\exists q\le p\ (q\Vdash_{\rm s}\dot f(\check\zeta)=z)\}.
$$

If there are actual values outside the interpretations of $D$ in some other generic, that is immaterial. The real generic suffices to cover $\mu$ by the $T_z$ via the truth lemma. The displayed relation is defined in the ground expanded by the class predicate, so this whole family is a ground set. For fixed $z$, any conditions witnessing distinct indices are incompatible. First bound the heights of possible witnesses by taking the supremum of the least admissible heights, one for each index. Then ground Choice selects one condition per index from a set. Hence $T_z$ is countable in the ground. No simultaneous names for the actual outputs have been selected.

In the absence of the current indexed family, the pure hypothetical product with every earlier indexed family present contains the actual low product. This requires identical tags in the two definitions. Thus the name bound $E^i_{d_i}$ dominates $D_{d_i}$ even when the actual predicate is not definable in the kernel. Its successor cardinal is too large for the union above. When the current family is present, take $q_i$ levels for the rows, $r_i$ for their forward representatives and $d_i$ for the codes of arbitrary values at level $r_i$. Starting the next family above $d_i$ makes the two implications compatible.

## Why translations alone do not have to define the old atoms

In the earlier simple-factor approach one wishes to distinguish one-coordinate factors of a group internally. In the elementary abelian group of finite subsets of $B$, linear automorphisms can send $\{b\}$ to $\{b,b'\}$, for distinct $b,b'$, by a change of basis on just those two coordinates. The abstract group therefore has no invariant basis singled out by these singleton generators. The injection test needs no such definition. Distinct invariant representatives, the two graph transfers, and opposite estimates on one **definable rank over all the new atoms** suffice. The proof of the test in Proposition 10 uses exactly these properties.
