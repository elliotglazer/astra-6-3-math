# Which decisions can one Cohen bit change?

Mathematical working note written during the release check, December 24, 2026. This develops the finite-coordinate calculation behind Proposition 10. The last observation is supplementary.

Let $A$ be an amorphous set of atoms in $N$ and put $Q=\operatorname{Fn}(A\times\omega,2,{<}\omega)$. We want to bound the coordinates needed to read an ordinal-indexed family of forcing assertions. Each antichain has countably many members by the fixed-domain-size counting argument. To use antichains directly we would also need to find enough deciding antichains, and to find them for an ordinal's worth of assertions at once. There is a direct test on finite conditions.

## The finite test

Fix a sentence with name parameters $\psi$. A bit $c$ is witnessed at size $n$ if some condition $p$ of size $n$ forces $\psi$ and changing just $c$ in $p$ forces its negation. Necessarily $c$ belongs to the domain of $p$. No names are moved in this definition.

For distinct witnessed bits $c_i$, $i<k$, with $k$ finite, fix witnesses $p_i$. A single assignment can extend at most $n$ of these witnesses. In fact, if it extends $p_i$ and $p_j$ then the incompatibility of $p_i$ with the change of $p_j$ at $c_j$ requires $c_j\in\operatorname{dom}(p_i)$. Thus all the bits for this assignment lie in any one extended domain. Count the incidences of witnesses with assignments on the union of the domains. The mean number of extended witnesses is $k/2^n$. It follows that $k\le n2^n$.

This argument needs only finite selections. For $n=0$ there are no witnessed bits. The estimate is on the number of distinct bits, even if the same positive condition witnesses several bits. Bounding the total number of possible positive conditions this way would fail.

## Why the test suffices

If a condition forces a positive answer and flipping a bit fails to force the same answer, extend the flipped condition to a negative decision and flip back. This gives a positive witness whose size may have increased. Taking the union over all finite sizes is essential. Starting with a negative answer gives the same conclusion by using a positive extension on the flipped side.

For a well-ordered family of assertions, the projections of all these finite sets to $A$ have finite union. Otherwise, successively take the first finite set contributing anything new. Splitting the nonempty successive differences alternately would contradict amorphousness. Denote the finite union by $F$. Decisions are invariant under flips outside $F\times\omega$, hence forced by their restrictions to this set of coordinates. If a restricted condition had an extension deciding the other way, the two decisions could be made compatible by finitely many flips.

For membership in an ordinal subset name, enumerate $F$ once inside $N$. The resulting positive decision relation on ordinals and finite binary functions with natural-number indices belongs to the pure kernel. Even though its definition uses atoms, none occur in the relation. This gives the ground name for the subset in the indicated finite product of Cohen forcings. The product may be trivial.

## A further check on the role of the labels

The finite product is allowed to depend on the ordinal subset. A single finite list cannot work for every subset. Given such a list and an atom outside it, the projection of the generic on the enlarged list is generic for the corresponding finite product over the old kernel. The new coordinate real cannot lie in the extension by the shorter list. Indeed, for any name in the shorter product for a binary sequence, take a fresh integer on the new coordinate and strengthen in the shorter product to decide that bit of the name. Set the fresh bit oppositely. These requirements give a dense disagreement below any condition forcing the indicated type.

Consequently the injection by pure labels does not enumerate the atoms. An injection of the natural numbers into the atoms in this extension would give an infinite sequence of different row reals. That sequence, coded by a single subset of the natural numbers, would be read from a finite list, although one of its reals is outside that list's extension. This last argument concerns the Cohen labeling forcing, not the alternative forcing of finite partial injections enumerating the atoms.
