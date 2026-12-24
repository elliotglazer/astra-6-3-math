# Theorem B in Lean

[Paper, §5.3](../manuscript/laver-consequences.pdf#page=22) · [Statement](../manuscript/laver-consequences.tex#L99) · [Build instructions](README.md#reproduction) · [29 axiom reports](../verification/theorem-b-axioms.txt)

**Both parts are proved.** The [example on page 1](TheoremB.lean#L79) asks for two multiples of 32 with $x>32$, $y>64x$ and $x,y,x+y,xy$ in one color. The only hypothesis beyond the two-coloring is that the first-row period reaches 32 at some order. The interval ends at $q(5)-2$.

| Declaration | What it proves |
| --- | --- |
| [theoremB_one](TheoremB.lean#L63) | The finite two-color theorem up to $M_*$, for $1\le b\le t_{249}$ and $2\le R\le t_{249}$. No Laver or coloring theorem is assumed. |
| [numerical and crossing](TheoremB.lean#L46) | $M_*<f_{\varepsilon_0}(120)$ unconditionally. The second comparison $f_{\varepsilon_0}(120)<q(5)-1$ uses existence of the first crossing. |
| [theoremB_at_crossing](TheoremB.lean#L69) | The same divisor and gap ranges work on the interval ending at $q(5)-2$. |
| [theoremB_32](TheoremB.lean#L79) | The case $b=R=32$, with all four interval checks and color equalities displayed. |

The coloring is a function from the natural numbers to Bool. A coloring defined only on the interval extends arbitrarily to the natural numbers. The conclusion uses only values inside the interval. The example has **two colors and two terms**. The number 32 specifies the divisor, gap parameter and period threshold.

## How the finite argument works

[Progression](TheoremB/Progression.lean) constructs centers and comparisons by strong induction on the output radius. The bound `P_min` makes both smaller calls available. A profile records the colors at $2m+1$ shifts. Constructing the old centers in that translated coloring preserves the earlier equalities. Pigeonhole then supplies the progression.

The polynomial proof uses a variant of the paper's argument sufficient for the initial vector $(T,\ldots,T)$. The paper also gives an estimate for lexicographically bounded weights. The Lean proof maintains a separate allowance at each degree.

1. [Slots](TheoremB/Slots.lean) locates the lowest degree $k$ with a positive allowance. Higher allowances stay fixed. The allowance at $k$ drops by one, and all lower ones reset.
2. [Descent](TheoremB/Descent.lean) records sets of permitted leading coefficients, which can contain unused entries. Choose a permitted coefficient $a$ at degree $k$ and subtract $aX^k$. If that set is empty, subtract zero. This works because the center construction uses the same subtracted polynomial for every shift and never needs it to belong to the family. A surviving term of degree $k$ has its label translated by $-a$. Cancellation moves a term to a lower degree or eliminates it.
3. [Coefficients](TheoremB/Coefficients.lean) uses the Taylor expansion and Hasse derivatives to bound the new coefficients by $B=201(m+1)^{401}+m$. The inequality $2B+1\le E(m)$ makes the whole interval of labels available in the reset positions. The same file estimates the displaced center.
4. [Layout](TheoremB/Layout.lean) uses **one family fixed before the coloring**. It contains all nonzero integral polynomials of degree at most 200 and constant term zero whose coefficients satisfy $2|a|+1\le T$. [Pieces](TheoremB/Pieces.lean) and [Products](TheoremB/Products.lean) keep track of the coefficient factor $bY$ and the strict degree inequality for division by $by$ when $y=Yd^r$. [Represent](TheoremB/Represent.lean) adds at most three terms. [Sizing](TheoremB/Sizing.lean) checks that the resulting offsets and all subsequent products fit.
5. [Pair](TheoremB/Pair.lean) propagates a change of color up through exponent 25. One choice of $z$ has five powers of one color, forcing the colors of the required multiples. The proof checks divisibility, the gap and the interval for every pair used in a contradiction. [Coloring](TheoremB/Coloring.lean) dilates and translates the interval and combines both arguments. [Theorem B(1)](TheoremB.lean#L63) supplies all arithmetic inputs to this reduction.

## Comparing the integer with the Laver threshold

[Bounds](TheoremB/Bounds.lean) computes a step function for a suffix of equal coordinates. [Recurrence](TheoremB/Recurrence.lean) proves the base cases, the last-nonzero-coordinate rule and the identity with the expression in the paper. Entries start with the most significant. Iteration at zero coordinates is the identity, even at positive stage. No tower or entire recursion is evaluated.

The estimate `full_bound` uses three more iterations of Goucher’s operator at type one per coordinate. The comparison `Below n f g` bounds $f(x)$ by $g(y)$ for $x\le y$ and $y\ge n$. This lets us iterate the estimate without assuming the lower argument stays large. [Start](TheoremB/Start.lean) handles $E$ and the starting tower from argument 120. It reuses the doubling estimate from E. [TheoremB](TheoremB.lean) puts the result below level three and then uses the grid strictly below the sixth point of the first successful table. No proof interpreter is required.
