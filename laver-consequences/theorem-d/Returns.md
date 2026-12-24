# The unique shortest return

Let $x$ be a point in a left-distributive algebra, so that
$a*(b*c)=(a*b)*(a*c)$. Suppose that $x$ is periodic under $y\mapsto y*x$.
That is the only orbit hypothesis. The algebra can be infinite.

**Among all nontrivial one-variable trees $t$ satisfying $t(x)=x$,
there is exactly one shortest tree.** Put $u_0=x$ and $u_{i+1}=x*u_i$.
The shortest tree always has the form
$$
\boxed{u_k*x}.
$$
Uniqueness here is syntactic, before imposing any algebraic identities.
The index $k$ can be arbitrarily large if the Laver periods are unbounded.
The [proof in Lean](Period32/Returns.lean) has no length cutoff.

[One comparison orders exponentially many bracketings](Spines.md) extends
the return criterion to mixed combs at every length and to all equations
with a fully left-associated side.

## The exact size for every length

Count leaves on both sides of an equation. A return test through length
$n+3$ requires that every $t$ with at most $n+2$ leaves, other than the
variable itself, satisfies $t(x)\ne x$. Every such equation $t(x)=x$ is
indeed invalid in general, as seen at $1$ in the two-element algebra with
constant product $0$.

Write $A_d$ for the Laver table with $2^d$ elements and let $q(k)$ be
the least $d$ for which its first row has period at least $2^k$, when
defined. Set $d_0=1$ and $d_{i+1}=q(d_i)$ as long as possible.

For **every** $n\ge 0$ the following hold.

* The entire return test at a periodic point is equivalent to $u_n*x\ne x$.
* A finite algebra of size $m$ with a periodic point passing the return
  test exists exactly when $d_n$ exists and $2^{d_n}\le m$.

Equivalently, for the point $x$ itself the criterion is that $d_n$
exists and **every return time of $x$ is divisible by $2^{d_n}$**.
Here a return time is a positive integer $j$ with $R_x^j(x)=x$,
where $R_x(y)=y*x$. Indeed, on a cycle of length $2^e$ the return
times are exactly the multiples of $2^e$. The test requires $e\ge d_n$.
This also gives a criterion for the full test through length fifteen.

See the theorems [cyclicReturns, returnDivisibility and returnSizes](Period32/Returns.lean).
The second statement uses the [graph of the partial iteration](Period32/Iterations.lean).
It assumes no totality of $q$. At the minimum, $A_{d_n}$ itself works.
One can adjoin absorbing points to obtain every larger cardinality.

At sixteen occurrences the least size for the return test, when
defined, is $2^{q^{\circ 10}(5)}$. For unrestricted pairs of terms
the matching upper bound at sixteen remains open here.

## Why the shortest tree is unique

The cycle of $x$ is closed under the operation. Its multiplication table
is a Laver table $A_d$ with $x$ corresponding to $1$, as in the
[cycle argument](Seven.md). Thus every term in $x$ can be evaluated on
this one cycle. Write values as residues $0,\ldots,2^d-1$. Right
multiplication by $1$ is cyclic successor. Call a term surviving if its
value is nonzero.

If $u_n$ survives, so does every tree of depth at most $n$, by
[absorption](Period32/Descent.lean). In particular, in a proposed
return $a*b=x$ with at most $n+2$ leaves on the left, $a$ survives.
A product in a nonzero row is zero or strictly larger than its row
index, so it cannot be $1$. Conversely, if $u_n$ vanishes then $u_n*x=x$.
The [first-row recursion](Thirteen.md) now gives the size formula.

The extra step for uniqueness is that **if $u_n$ survives, the only
tree with at most $n+2$ leaves that can vanish is $u_{n+1}$**.
Here is the induction in [firstZeroTree](Period32/Returns.lean).

1. For $n=0$ only $x*x$ could vanish. For $n\ge1$, a product with
   two composite operands has depth at most $n$ under this leaf budget.
2. A product $x*b$ vanishes just when $b$ vanishes in the table whose
   size is the period of row $1$. In that table $u_{n-1}$ survives.
   Induction forces $b=u_n$.
3. For a product $a*x$, the only danger is that $a$ takes the last
   residue $2^d-1$. Here $a$ has at most $n+1$ leaves. Every term of
   depth less than $n$ has value strictly below $u_n$, since multiplying
   it by $u_{n-1}$ gives $u_n$. And $u_n$ is even, by projection to
   the two-element table. This rules out the last residue for $a$ of
   smaller depth. If $a$ has depth $n$, one of its operands must be
   $x$. A left operand $x$ gives an even value. A right operand $x$
   gives the successor of a value strictly below $u_n$, hence at most
   $u_n$.

Consequently, if the next length first admits a return $a*b=x$, then
$a$ must vanish, all but one leaf must go to $a=u_{n+1}$, and $b=x$.
A first return exists because periodicity supplies a left-associated
one. The fixed-point case starts with $x*x=x$. This proves
[shortestReturn](Period32/Returns.lean).

## Comparing both sides through fifteen occurrences

For $0\le n\le12$, the return test at a periodic point detects **every**
invalid equation with at most $n+3$ leaves across both sides. In
particular the following tests on the same point are equivalent.

* Every equality seen at the point through fifteen occurrences holds
  in all left-distributive algebras.
* $u_{12}*x\ne x$.
* The [mixed combs](Spines.md) given by $L^{12}$ and $R R L^{10}$
  have different values.

Thus the least size at fifteen is $2^{q^{\circ 9}(5)}$ whenever the
iterate exists. [Stage.exactMinimum](Period32/Stage.lean) and
[stageTwelve](Period32/ThroughFifteen.lean) give the statement using
the graph of the partial iteration. The size applies under the original
injectivity requirement as well. The small [examples with one
collision](Thirteen.md) use a point outside the cycle.

### The fifteenth occurrence

Order the trees by size. A side with one or two leaves is a left comb,
covered by [Initial.short](Period32/OrbitTests.lean). The five remaining
size splits give the following [finite check](Period32/Fifteen.lean).

| Leaves on the two sides | Pairs | Pairs left for separate proofs |
|---|---:|---:|
| 3 and 12 | 117,572 | 20 |
| 4 and 11 | 83,980 | 6 |
| 5 and 10 | 68,068 | 16 |
| 6 and 9 | 60,060 | 23 |
| 7 and 8 | 56,628 | 30 |
| **Total** | **386,308** | **95** |

The check uses projection to $A_9$ and the [earlier comparison
rules](Period32/Compare.lean). Of the [95 remaining
pairs](Period32/Residual.lean), 94 admit strict comparisons. One
equality is universal. Writing $i$ for the left comb on $i$ leaves,
absorption gives
$$
1*(3*u_2)=1*u_3=u_4=4*u_3.
$$

Two ideas make the strict comparisons shorter. First, to compare
$(a*x)*t$ with $a*(x*b)$, expand the latter to $(a*x)*(a*b)$.
Now compare $t$ with $a*b$ in the table whose size is the period of
row $a*x$. For example, to compare $7*u_2$ with $u_4$, use
$$
7*u_2 < 6*u_3 < 5*u_3 < 1*(1*3) < u_4.
$$
The first two steps use $u_2<6*u_2$ and $u_3<5*u_2$ in the corresponding
smaller tables. The common intermediate term $1*(1*3)$ works for many
other pairs. See [successor_lt and belowCut](Period32/Intermediate.lean).

Second, the [guided comparison](Period32/Guided.lean) uses the first
disagreement of the two postfix expressions to select expansion
addresses. Each expanded node retains a short representative as in
the fourteenth layer. The final prefix test certifies a strict
inequality. A failed search draws no conclusion. Lean checks the
[classification of every remaining pair](Period32/Exceptions.lean)
and combines the checks in [periodicTest15](Period32/ThroughFifteen.lean).

### The fourteenth occurrence

The [earlier argument](Thirteen.md) handles lengths through thirteen.
At fourteen the [enumeration](Period32/Fourteen.lean) checks 113,364
pairs with at least three leaves on each side, ordering by length and
keeping both orders in a tie. The cases with one or two leaves use
row growth and descent as before. Twelve exceptional ordered pairs
are covered by [explicit strict comparisons](Period32/Bridges.lean).

The new comparison method records a short representative for each
node while expanding by left distributivity. When $a*(b*c)$ expands
to $(a*b)*(a*c)$, the root retains its original representative.
The two new children use products of the existing representatives.
Every representative evaluates to the same value as its current tree.
If one expanded tree is a proper left prefix of the other, it suffices
to bound the depths of the representatives along the intervening
branch. The expanded tree itself can be much deeper. Lean verifies
the [invariant and the expansion instructions](Period32/Marked.lean).

One pair also needs a comparison in a smaller table. Write $1=x$,
$i+1=i*x$, $s=4*2$ and $r=5*u_2$. Under survival of $u_{11}$,
$$
6*u_2 < 6*r = 5*u_3 < 5*(5*s) = u_4.
$$
The inequalities use $u_2<r$ and $u_3<5*s$ respectively in the
tables whose sizes are the periods of rows $6$ and $5$. There
$u_{10}$ survives, and the marked expansions certify the comparisons.
The equalities follow by left distributivity and $4*u_3=u_4$.
See [lift_lt and six](Period32/Bridges.lean).

Use the [reproduction instructions](README.md#reproduction) for the
Period32 kernel replay and [axiom audit](AuditPeriod.lean).
