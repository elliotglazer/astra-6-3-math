# A finite-additivity interpretation of simultaneous scores

For any infinite set \(K\), the following assertions are equivalent in ZFC.

1. For all positive finite \(n,m\), every finite nonempty list of \(n\)-player strategies on \(2^K\) has a deal scoring at most \(n/2^m\).
2. For every set \(I\) there is a finitely additive probability \(P\) on **all** subsets of \((2^K)^I\) with the following property. Fix \(i\in I\) and put \(J=I\setminus\{i\}\). Let \(C\) be any event determined by the stacks in \(J\). Let \(u\) select an ordered tuple of \(m\) distinct positions from \(K\), and let \(v\) select a binary word of length \(m\), both as arbitrary functions of those visible stacks. Then
\[
 P(C\cap\{x:x_i\circ u(x_J)=v(x_J)\})=2^{-m}P(C).
\]


Indeed (2) gives (1) by averaging on a finite player set with \(C\) the entire space.

For the converse each requested equality asks that a function \(a=1_C(1_E-2^{-m})\) have mean zero. To realize finitely many equalities consider the vectors of the corresponding function values on all deals. These vectors form a finite set of rational vectors. If zero were outside their convex hull, a rational linear combination of the functions would be strictly positive everywhere by strict separation. Clear denominators. Replace any negative term by positive copies of the other possible words, since summing over all translates of \(v\) gives zero.

Restrict the deals to those where all stacks except the finitely many target players are fixed in advance. The visible rules now become ordinary functions of the other target players. Take \(n\) to be the number of target players and \(M\) the largest number of queried bits. Each remaining term is a positive rational multiple of a sum of centered whole-game scores, as follows.

* On \(C\) repeat the designated announcement \(2^m\) times, and off \(C\) go through the \(2^m\) words once. Summing the centered success indicators gives \(2^m a\).
* Extend each announcement to \(M\) positions by appending fresh distinct positions. Sum the centered indicators over all \(2^{M-m}\) ways of filling in the extra colors. This recovers the old centered indicator exactly.
* Repeat an individual announcement \(2^M\) times. For each other player use the same fixed \(M\) positions in each of these strategies and run through all words once. Their centered scores sum to zero. The sum of the full scores centered at \(n/2^M\) equals \(2^M\) times the designated individual centered indicator.

Clearing denominators again would now give a list scoring strictly above \(n/2^M\) everywhere, contradicting (1). Thus every finite set of equalities is realized by a finitely supported probability. The space of finitely additive probabilities is a closed subspace of the compact product cube on all events. The finite intersection property proves (2).

One can also require invariance under finitely supported permutations of the players. Each finite set of these symmetry requirements generates a finite group, so average a law satisfying all the displayed identities over this group and apply compactness again.

Full visibility for infinitely many players is allowed in (2). Finite additivity alone cannot turn a guarantee involving infinitely many successes into an estimate on a fixed finite group of players.
