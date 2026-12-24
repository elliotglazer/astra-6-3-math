# From 32 to a Laver threshold in one more letter

How small a multiplication table can detect every false one-variable equation of length at most seven?

Choose a finite set, a left-distributive operation
$$
a*(b*c)=(a*b)*(a*c),
$$
and a point $x$ such that $y\mapsto y*x$ is injective. **Only this one right translation has to be injective.** Test every equation by substituting this same $x$ in the two terms. The test succeeds if every equation that passes holds in every left-distributive algebra, at every point. Count the occurrences of the variable on **both sides together**. For instance, left distributivity with all three inputs equal has length seven.

Write $M(k)$ for the minimum size of a successful test through length $k$, when one exists. Lean proves the following [exact values](Period32/Small.lean).

| $k$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| $M(k)$ | 1 | 2 | 4 | 8 | 32 | $2^{q(5)}$ |

The first five values are unconditional. A seven-letter test exists **if and only if** some Laver table has first-row period at least 32. The last value uses the least exponent $q(5)$ at which this happens. The minimum is over all finite systems satisfying the stated conditions, including those containing elements outside the orbit of $x$.

[Each additional occurrence through fifteen](Returns.md) applies $q$ once more to the exponent. At every one of these lengths a single failed equation certifies the whole test. At length seven the same threshold separates [sixteen bracketings of six leaves](Spines.md).

The jump disappears if we allow **one collision**. A [12-element example](Period32/Tail.lean) works through length seven with exactly one unordered pair of distinct inputs having the same right product with $x$. The same construction works through eight on 34 elements. With no restriction on collisions, [ten elements](Period32/Relaxed.lean) suffice through seven. These are upper bounds.

## The only equation responsible for the jump

Put $u_0=x$ and $u_{j+1}=x*u_j$. Check all equations of length at most seven at the generator of the 32-element Laver table. Up to exchanging sides, the only equalities between different trees are

$$
x*(x*x)=(x*x)*(x*x),\qquad
\boxed{(x*(x*(x*(x*x))))*x=x}.
$$

The first follows from left distributivity. The second, $u_4*x=x$, fails even at the point 1 in the two-element algebra with constant product 0. That algebra violates the injectivity requirement. In fact, in **any** finite system with injective right translation by $x$, a single failure of the boxed equation certifies that the system tests *all* equations of length at most seven. This is [`detects`](Period32/Spectrum.lean).

For a simpler [33-element example](Period32/Spectrum.lean), adjoin a new copy of the generator to the 32-element table. Multiply by projecting both arguments to the old table and returning an old element. This preserves left distributivity. Take the new point as $x$. Every equality at the new point projects to one at the old generator. The left side of the boxed equation is an old element, so it cannot equal $x$. The new point and the old generator give the [only collision](Period32/Small.lean).

## How to check the minimum

1. **Pass to a cycle.** On a finite set the injective translation is a permutation. The [orbit argument](Period32/Orbit.lean) shows that the cycle containing $x$ is closed under multiplication. Numbering its points by cyclic successor identifies it with a Laver table $A_d$ of size $2^d$. Every one-variable term stays on this cycle. Consequently, a successful test of size $m$ gives a successful canonical test with $2^d\le m$. Conversely every canonical table has the required injective translation. See [`restrictFits` and `standardFits`](Period32/Tests.lean).
2. **Exhaust the short trees.** A binary tree with $i$ internal nodes has $i+1$ leaves. [`Check.classify`](Period32/Seven.lean) checks all 196 ordered pairs with $i+j\le5$. The proof verifies enumeration completeness by induction and evaluates the check with Lean's kernel. The evaluation in $A_5$ projects [Goucher's checked 512-element lookup table](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower/AtlasProducts.lean). Further projections certify the smaller tests.
3. **Identify the threshold.** Write $p_d$ for the first-row period in $A_d$. With point 1 as generator, $u_n*1=1$ precisely when $u_n=0$. If $p_d=2^e$, the first row vanishes exactly at multiples of $2^e$. Projection therefore gives
   $$
   u_{n+1}=0\text{ in }A_d\quad\Longleftrightarrow\quad u_n=0\text{ in }A_e.
   $$
   In $A_5$, $u_3=16$. Thus $u_3$ vanishes in $A_4$ and every smaller table, and survives in every larger table starting with $A_5$. It follows that $u_4$ survives in $A_d$ exactly when $p_d\ge32$. See [`peel`, `third` and `fourth`](Period32/Power.lean).
4. **Exclude smaller tests.** The equation $u_n*x=x$ has length $n+3$ and fails in the constant-product example. Any test at this length must therefore have $u_n\ne0$. The first-row period in every nontrivial table is strictly smaller than the table, so the preceding recursion forces $d>n$. This is sharp through length five. The exact computations for $u_3$ and $u_4$ give the remaining lower bounds.

## A purely finite principle for all lengths

Replace “holds in every algebra” by a check on two binary trees. Require that whenever their values agree at the test point, both can be expanded to a common tree by finitely many replacements of
$$
a*(b*c)\longrightarrow (a*b)*(a*c)
$$
inside subterms. For each length bound there are only finitely many pairs to certify. The table, point and lists of expansions form a finite certificate. [`valid_iff`](Period32/Expansion.lean) proves that this criterion gives the same tests.

**There is such a finite certificate for every length if and only if the Laver first-row periods are unbounded.** Lean proves [both directions](Period32/Expansion.lean). When the thresholds exist, [`iterated`](Period32/Bounds.lean) gives the quantitative consequence

$$
M(n+3)\ \ge\ 2^{q^{\circ n}(1)}.
$$

The right combs supply the lower bound. For the other direction, expand two trees until they appear as left prefixes of a common tree. In a sufficiently large table all subterms on that branch are nonzero, so distinct prefixes have strictly increasing values. Taking the maximum of the finitely many sufficient exponents gives one table for the entire test. The argument uses [Dougherty and Jech, §§2 and 4](https://arxiv.org/pdf/math/9209202), through Goucher's formalizations of [common prefixes](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Tables/LDTerms.lean) and [term survival](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Tables/TermBounds.lean). This is an application of the classical freeness argument. The equivalence is checked in Lean. A derivation inside PA or an identification of all arithmetic consequences of a theory would be a separate result.

## An unconditional finite law and a conditional proof bound

Let $g(r)=r2^r$, $j=2^{g^{\circ4}(2)}-2$ and $L_i=f_{\varepsilon_0+2}(i)$ in the normalization of [Theorem D](README.md#theorem-d).

**Unconditionally**, in every left-distributive system of at most $2^{L_j}$ elements with injective right translation by $x$, the boxed equation holds. A failure itself would supply a crossing, and the grid used for Theorem D then forces the exponent of the cycle to exceed $L_j$. This is [`finiteLawTop`](Period32/Bounds.lean).

[The direct formula](Period32/Direct.lean) checks a square array, a distinguished point, closure, left distributivity, injectivity of the indicated translation and failure of the boxed equation. Its bounded arithmetic matrix $P(w)$ makes no reference to periods, Laver table indexing, expansions, or proofs. A successful witness $w$ bounds the size of the tested system. Lean proves that $\exists w\,P(w)$ is equivalent to the existence of a seven-letter test.

Assume a seven-letter test exists. Let $E$ be Goucher's set-theoretic translation of $\exists w\,P(w)$, and $B=\neg E$. In [Goucher's Hilbert calculus](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower/Request.lean) for ZFC with a proper class of 1-superhuge cardinals, [`Direct.seven`](Period32/Bounds.lean) proves all three bounds.

| Conclusion | Expanded proof charge |
|---|---:|
| $E$ | $>L_j$ |
| $\neg B$ | $>2^{L_{2047}}L_{2047}$ |
| Contradiction after adding $B$ as an axiom | $>L_{2048}$ |

The last two bounds pay for the logical transformations in the [earlier application](Period32.md). They apply to this specific direct encoding. The universal denial has a finite counterexample under the hypothesis. These results give no example of a true $\Pi^0_1$ sentence independent of ZFC.

## Reproduction

From this directory with the [pinned dependencies](README.md#reproduction), run `python3 check.py "$deps/q5" --replay-period`. The [audit](AuditPeriod.lean) includes both arithmetic encodings, the exact test minima, the all-length equivalence and the proof bounds. Lean replays the Period32 modules with imported environments trusted.
