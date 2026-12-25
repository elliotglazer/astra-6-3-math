# Proof inventory

| Result | Checked conclusion | Limits |
| --- | --- | --- |
| Theorem 1 | [Cutoffs](../formal/Cutoffs.lean) proves the interval bound. [Strategies](../formal/Strategies.lean) lists exactly the terminal maxima of one reply tree and proves the dichotomy with a common cutoff drawn from that list. | Requests can repeat and tests must be downward closed. |
| Theorem 2 | `strategy_sharp` constructs a strategy with precisely the outcomes from zero through $2^r-1$ and excludes a common cutoff at each of them. | The example concerns general games. Realization by short proofs is open. |
| Lemma 3 and Corollary 4 | [Certificates](../formal/Certificates.lean) extracts the least crossing from the earlier witness in A. [Progressions](../formal/Progressions.lean) proves the odd-step case, the 33-term instance and the missing-label bound by disjoint blocks. | The interpretation via subalgebra inclusion is a paper argument. |
| Theorem 5 | [Strategies](../formal/Strategies.lean) restricts the adaptive game to initially legal tuples, derives a single table or the lower bound for every winning strategy, and proves the level bound. `thirty_three_transfer` combines this with the odd progression. | The proof calculus and the adaptive implication at the specified budget remain external. The Lean parameters encode the matrix semantics and tuple lengths, with the numerical budget supplied. |
