# Passing between the three universes

Working calculations for §§26 and 35 of the [manuscript](../manuscript/sequence-hod.pdf). The [localization proof](ChS-localization.md) gives the bounded term calculation in detail. The [inventory](ChS-ledger.md) links its uses to the rest of the argument.

## 1. The object to move

Write $C^U=L(\mathrm{Ord}^\omega)^U$. A full rank $W=V_\lambda^{C^U}$ satisfying ZFC computes its Chang hierarchy using only ordinals below $\lambda$. To transfer statements about that whole class to $U$ would require proof. The useful output of the construction in $W$ is a set $p$ with $P_0(p)$. It suffices to know two facts.

* In $U$ every $p\in C^U$ fails $P_0(p)$.
* If $p\in W$ passes the test in $W$, it passes in $U$.

For the first, [the diagram argument](L-notes.md) proves that the extended evaluation collapses to $C^U$ when its parameter is in $C^U$. This makes the parameter itself nameable. The least possible last index $\beta$ in such a name determines a unique ordinal by the fixed formula $\psi$. Both $\beta+1$ and $\beta+2$ are legal fresh entries and give distinct outputs, although their joint patterns with the selected name are the same.

For the second, the quantifiers outside the transitive structure in $p$ see the same small lists and countable sequences. If $X$ is a component of $p$, the rank of each graph of a sequence in $X$ is bounded by $\max(\omega,\mathrm{rank}(X))$ plus finitely many steps, independently of the sequence. The graph belongs to $C^U$ by countable closure. The identical argument for ordinal streams recovers the correct $\omega_1$ from the guard. Fixed formulas inside the transitive structure are evaluated by relativization. This calculation uses fullness of the rank. Transitivity alone cannot supply all the exterior functions.

## 2. Where the presentation lives

Here work in an arbitrary choice universe $W$ with the data of ChA:local. Use $M$ for the source of the iterations, distinct from the structure coded by a diagram. The construction producing $p$ is internal to $W$.

1. The [short extenders and cut structures](ChA-notes.md) give set iterations of every required ordinal length. On increasing index sets the same finite terms give the maps. For a tuple, choose one iteration long enough for its positions.
2. The [tableau](ChB-notes.md), [direct decisions](ChF-notes.md) and [quotient](ChQ-notes.md) are calculations in the source model. The common domain of the depth-zero seed tests matters here. For each relevant cut $d$ the inputs are subsets $X$ of $V_\kappa$ belonging to the source and points $z\in H_d$ of that source. These give identical tests at the two widths where both are defined.
3. A temporary extension of $W$ with no new countable sequences of ground elements supplies the [guides and lifts](ChG-notes.md). The [recognition of streams](ChD-notes.md) identifies the objects whose truth was compared. These are ground set hierarchies, including their parameter families, so the resulting identities hold already in $W$. There is no need to choose a generic for a proper class of tests.
4. [Expanding the positions](ChH-notes.md) and [comparing the two cuts](ChE-notes.md) yield invariance on matching lists for the required formulas. At the full class use the fixed finite family $\Phi$ from L:formula. At set stages use set satisfaction. The extracted labels, small evaluations and their collapse form a set in $W$. In particular the construction works when $W$ itself is a full rank, even though its own index ordinals are bounded in $U$.

## 3. Reflecting only the input

Now let $W$ have a witness for $\mathsf J$, and put $D=V_{j(\kappa)}^Q$ as in ChEnd:reflection. The [bounded ultrapower calculation](ChS-localization.md) gives both $V_\kappa^W\prec D$ and $M=V_\rho^W=V_\rho^D\in D$. They serve different purposes.

* Agreement at $V_\rho$ places the shorter extenders, the cut lists and the restricted predicates in a common set. Their internal tests in $M$ use set satisfaction. Closure of $M$ just quantifies over countable lists in the containing choice universe, and $D$ proves it by inaccessibility of $\rho$.
* The elementary inclusion transfers existence of such a local system into $V_\kappa^W$. The sentence is parameter-free. In particular it does not use $\kappa$ as an external parameter. For each $\alpha<\kappa$ one can also use the parameter $\alpha$ to reflect the existence of a measurable above it. The measure on $\kappa$ in the common rank is enough for this.

Construct a new diagram in $V_\kappa^W$ from its reflected data. This avoids any comparison of the whole Chang classes of $D$, $W$ and $V_\kappa^W$. No predicate on all of $M$ has to be reflected as an element of $M$.

## 4. Keeping the positive bounds separate

In the ambient negative argument use the implication from $\mathsf J$ to $P$ inside the alleged full rank, then §1 above. The excluded full rank for $\sigma_{\rm str}$ comes from K:guard, and a proper class of strong cardinals in that rank supplies $\mathsf J$ there. For $\sigma_{\rm diag}$ one applies §1 to the guarded test itself, without any strong-cardinal assertion in the rank.

For the positive side of $\sigma_{\rm diag}$ use $V_\kappa^W$ as the model of the ambient theory. It has unbounded measurables and $P$, hence a rank satisfying the guarded sentence. For $\sigma_{\rm str}$ the designated rank must itself satisfy the entire theory ZFC with unbounded strong cardinals. Use [K:positive](K-notes.md) with the additional inaccessible limit of strong cardinals. There is no claim here that unbounded measurables alone suffice for either positive consistency bound.
