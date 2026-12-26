# Thresholds and the four-player game

## Pair selection

Let \(V=\{1,2,3,4\}\times 2^K\) be the possible tagged stacks.
Order the unordered pairs of vertices of distinct tags by a strict
linear order. For such a pair \(e=\{u,v\}\), let
\[
 L_e=\{w\in V: w\text{ has a third tag},\ \{w,u\}<e,\ \{w,v\}<e\}.
\]
Suppose there is a triple \(t_e\) of distinct positions and a pattern
\(s_e\) on it such that every member of \(L_e\) has pattern \(s_e\)
or its complement on \(t_e\). Then four players win.

Each player uses the largest of the three visible pairs. Of the two
remaining players, the one with lower index copies the other's pattern
on the triple, and the higher one complements it. In a given deal, the
two players outside the actual largest pair both choose it, and both
are members of its \(L_e\). Their two patterns agree or are
complementary, so exactly one of them succeeds.

The two-stage criterion of the December 17 notes yields this condition.
Rank each vertex first by its outer threshold, breaking ties by its tag.
Order pairs first by the higher vertex's outer rank, then by the lower
vertex's inner threshold evaluated at that outer rank. Break any further
ties by fixed orders. If a vertex is in \(L_e\), it meets both thresholds
of \(e\), by comparison first to the lower vertex and then to the higher
vertex. The common pattern can be taken to be all zero.

## A limit on adding a third rank

Consider an auxiliary game with a finite set of \(d\ge3\) distinct
infinite regular cardinals \(\rho_1,\ldots,\rho_d\). Each of four
players holds an arbitrary vector in \(\prod_j\rho_j\) and a bit.
Each sees the other three vectors and bits. Each announces a guess
of the hidden bit, three distinct axes, and an ordinal upper bound on
each selected axis strictly below its cardinal. A success requires the
correct bit and all three own coordinates at most the announced bounds.
Choices of axes, bounds and bits can be arbitrary functions.

**Theorem.** No strategy wins this auxiliary game. Indeed for any finite
lottery of strategies some deal has expected number of successes at most
\(17/18\).

**Proof.** Put a tail-extending ultrafilter on each \(\rho_j\).
Independently at each axis, put player 4 first and arrange players
1 through 3 uniformly at random after that player. Also choose the
four bits independently and uniformly. For any fixed outcome of these
finite choices, use nested ultrafilter quantifiers on the ordinals, with
the axes in descending order of their cardinals, and within each axis
the assigned players in order from first to last. The outermost
quantifier is the first in this list.

Any finite-valued function of the deal has a unique value selected by
these nested quantifiers. Selections commute with finite tuples of
functions. For a function ignoring some variables, the quantifiers for
those variables can simply be erased. Thus for player \(i\) the selected
axes and bit guess depend only on the visible bits and the induced orders
of the visible players, even though the original strategy sees exact
ordinals.

If \(i\) is last on a selected axis \(j\), that player's bound there
fails on an ultrafilter-large set. To see this, totalize the bound by
zero when the axis is absent. When \(i\)'s ordinal on axis \(j\) is
chosen, all variables on larger axes and the other players' ordinals
on axis \(j\) are fixed. The bound ignores all of \(i\)'s variables.
The later variables range over a finite product of smaller cardinals,
of cardinality strictly below \(\rho_j\). By regularity there is a
single strict upper bound for the possible values, and the tail
ultrafilter puts \(i\)'s own ordinal above them all.

For \(i\le3\), condition on the visible bits and visible relative orders.
The chance of avoiding last place is \(2/3\) on each selected axis,
independently across those axes, and the chance of a correct bit is
\(1/2\), independently. The selected success indicator therefore has
expectation at most \((2/3)^3/2\). For player 4 the bound is \(1/2\).
Summing gives
\[
 \tfrac12+3\cdot\tfrac12(2/3)^3=17/18.
\]
The inequality persists under any finite lottery. Some choices of
orders and bits attain at most this bound. For those choices the
finitely many selected success indicators are realized simultaneously
on a nonempty intersection of ultrafilter-large sets, giving an actual
deal. \(\square\)

This rules out a general argument that merely allows the players to
select three independent regular rank thresholds adaptively, even with
many possible axes. It does not rule out a genuine hat strategy.
Real stacks may enjoy extra agreements above a rank bound, their
possible rank vectors might be restricted, and an inner threshold
may depend on an outer parameter.
