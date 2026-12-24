# One equation tests all equations through thirteen occurrences

Take a finite left-distributive algebra with a distinguished point $x$.
Assume only that $y\mapsto y*x$ is injective. Call the algebra a **test
through length $k$** if every one-variable equation of length at most $k$
that holds at $x$ is valid in every left-distributive algebra. Count all
occurrences of the variable on both sides together.

Put $u_0=x$ and $u_{j+1}=x*u_j$. For $0\le n\le10$ the
[entire test](Period32/Iterations.lean) reduces to a single inequality
$$
\boxed{\qquad u_n*x\ne x.\qquad}
$$
More precisely, this inequality is necessary and sufficient for the test
through length $n+3$. No hypothesis on the growth of Laver periods is needed.

## The price of each additional occurrence

Let $A_d$ be the Laver table of size $2^d$ with point $1$, and let $q(k)$
be the least $d$ for which its first row has period at least $2^k$,
when such a $d$ exists. Start at $d_0=1$ and put $d_{j+1}=q(d_j)$.
For $0\le n\le10$ there is a test of size $m$ through length $n+3$
**if and only if $d_n$ exists and $m\ge 2^{d_n}$**.
Thus each extra occurrence applies $q$ once more to the exponent.

| Length | Least size, when defined |
|---|---:|
| 3, 4, 5, 6 | $2,\ 4,\ 8,\ 32$ respectively |
| 7 | $2^{q(5)}$ |
| 8 | $2^{q(q(5))}$ |
| 9 through 13 | $2^{q^{\circ(k-6)}(5)}$ at length $k$ |

At length thirteen the exponent uses seven successive applications of $q$
starting at $5$. Even the existence of the first step is an explicit
condition. The Lean relation [Chain](Period32/Iterations.lean) records the
successive first crossings and their persistence, so the result makes
sense for partial $q$.

Two structural conclusions hold **at every length**. Any smallest test,
if one exists, is a Laver table up to an isomorphism taking $1$ to $x$.
Every larger size works as well. Indeed, the cycle of $x$ under right
multiplication by $x$ is closed under the operation and contains every
term value. By the [cycle argument](Seven.md) its restriction is a Laver
table. Minimality forces the cycle to exhaust the algebra. Conversely,
adjoining an absorbing point preserves left distributivity, fixes the new
point under right multiplication by $x$ and leaves the old term values
unchanged. See [rigid, Fits.enlarge and sizes](Period32/Rigidity.lean).

## Why one equation suffices

Necessity holds at every length. The equation $u_n*x=x$ has length $n+3$
and fails at $1$ in the two-element algebra with constant product $0$.
In $A_d$ right multiplication by $1$ is cyclic successor, so the equation
fails precisely when $u_n$ is nonzero. Say then that $u_n$ survives.
If the first-row period is $2^e$, projection gives
$$
u_{n+1}\text{ survives in }A_d
\quad\Longleftrightarrow\quad
u_n\text{ survives in }A_e.
$$
Starting with $u_0$, which survives precisely for $d\ge1$, this proves
that survival in $A_d$ is equivalent to the existence of $d_n\le d$.
This gives the [lower bound at every length](Period32/Iterations.lean).

For sufficiency start with the [tests through seven](Seven.md). Suppose
$u_{n+1}$ survives and we have the result for $u_n$. Two consequences
of [absorption and row growth](Period32/Descent.lean) make it possible
to compare terms without constructing the enormous tables in the display.

1. Every term of depth at most $n+1$ survives. Indeed $a*u_j=u_{j+1}$
   whenever $a$ has depth at most $j$. If such an $a$ were zero, then
   $u_j*u_j=0*u_j=u_j$, impossible for a surviving $u_j$ since a row
   takes only values strictly larger than its index or zero.
2. If $a*b=a*c$ in $A_d$ and $a$ has depth at most $n$, pass to the
   table $A_e$ whose size is the period of row $a$. The row is strictly
   increasing up to its first zero, so equality gives congruent column
   indices modulo $2^e$. Hence $b=c$ in $A_e$. Also $a*u_n=u_{n+1}$
   is nonzero, so $u_n$ survives in $A_e$. The induction hypothesis now
   applies whenever the two right operands together have length at most
   $n+3$.

Only pairs of total length exactly $n+4$ remain. The cases with a side
of length one or two follow from row growth and the preceding descent.
For the others [Lean enumerates all pairs](Period32/Layers.lean), putting
the shorter side first. Projection to the 512-element table detects many
inequalities. A common final multiplication by $x$ cancels. The
[remaining comparisons](Period32/Compare.lean) use two more ideas.

* Write both terms in postfix order and expand by left distributivity
  at the first disagreement. Equal expansions prove validity. When one
  expansion is a proper left prefix of the other, each step from the
  prefix to the root strictly increases the value provided the product
  at that step survives. To verify survival, we may first contract
  subterms by the same distributive law, then check the resulting depth.
  This matters because expansions can make the depth much larger.
  [Polish.sound](Period32/Polish.lean) verifies this bounded procedure.
  Its soundness does not require a general termination theorem.
* One instructive pair at length thirteen is $u_4$ and $(t*x)*u_2$,
  where $t=((x*x)*x)*x$. Since $t$ has depth three, absorption gives
  $u_4=t*u_3=(t*x)*(t*u_2)$. Descending through the common left factor
  $t*x$ leaves $t*u_2$ and $u_2$ of combined length ten.

The finite checks use Lean's kernel. The [all-length equivalence](Seven.md)
gives existence at every length under unbounded periods. The
[extension to fourteen](Returns.md) resolves the twelve ordered pairs
left by this bounded comparison procedure. It also gives an exact
result for every length when one side is the variable.

## Allowing collisions

There are much smaller examples if even one pair of distinct inputs may
have the same right product with $x$.

| Length | Restriction on right multiplication by $x$ | Verified upper bound |
|---|---|---:|
| 7 | Exactly one unordered colliding pair | 12 |
| 8 | Exactly one unordered colliding pair | 34 |
| 7 | None | 10 |

For the [first two examples](Period32/Tail.lean), attach a path of $t$
new points to a table of size $s$. Send the new points to residues
$1,\ldots,t$ under projection and take the first as $x$. Multiplication
by $x$ moves each new point except the last to the next. All other
products are computed on projections and returned in the old table.
No product equals the first new point, so both sides of left distributivity
land in the old table and agree there by projection. The last new point
and the old residue $t$ give the unique collision. Use $(t,s)=(4,8)$
and $(2,32)$ respectively.

The [ten-element example](Period32/Relaxed.lean) was found by SAT search.
Lean checks its multiplication table directly, including every instance
of left distributivity. All three examples have the short-equation tests
checked in Lean. Their optimality remains open here.

For reproduction use the [supplement instructions](README.md#reproduction)
and the option `--replay-period`. The [audit](AuditPeriod.lean) lists the
comparison, size and collision theorems.
