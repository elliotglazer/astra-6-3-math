# One comparison orders exponentially many bracketings

Let $*$ be left-distributive and let $x$ be periodic under $y\mapsto y*x$.
Start with $x*x$. Four times, attach one fresh $x$, on the left (`L`)
or on the right (`R`). This gives 16 of the 42 bracketings of six copies
of $x$. **To tell whether all 16 values are different, compare just
`LLLL` and `RRLL`.** If the two values differ, we even know the order in which
all 16 appear as we walk around the orbit of $x$.

The least possible size of a finite example is **$2^{q(5)}$**, provided
$q(5)$ exists. If it does not exist, no finite example works.
One more choice gives 32 bracketings on seven leaves and raises the
minimum to $2^{q(q(5))}$, again whenever defined.

For the [31 words through four choices](Across.md), **one comparison
still suffices**. Compare `LRL` with `LLRR`. Any finite example forces
$q(65)$ to exist and has at least $2^{q(65)+q(5)-9}$ elements. The
15 words through three choices first separate at size 131072.

## The theorem at every length

Assume $a*(b*c)=(a*b)*(a*c)$ and that iterating $y\mapsto y*x$
from $x$ eventually returns to $x$. The ambient algebra may be infinite.
Read the letters **in order of construction**, with $L(t)=x*t$ and
$R(t)=t*x$. For example, `RRLL` gives $x*(x*(((x*x)*x)*x))$.
Call these trees mixed combs. Write $u_0=x$ and $u_{i+1}=x*u_i$.

For every $h\ge 2$ the following conditions are equivalent.

1. The $2^h$ mixed combs made with exactly $h$ choices take distinct values.
2. The words $L^h$ and $R R L^{h-2}$ take different values.
3. $u_h*x\ne x$.

The two special trees always have different rightmost path lengths.
The operation $a*b=b+1$ on the natural numbers, evaluated at $0$,
therefore distinguishes them without any assumption on Laver periods.
The periodicity condition is what makes finding a counterexample hard.

**Order of first visits.** If the conditions hold, group the words by
increasing number of `L` letters. Within each group sort alphabetically, with
`L` before `R`. This gives precisely the order in which the values are
first visited, starting at $x$ and repeatedly multiplying by $x$ on the
right. For example, the 32-element table gives the following positions,
numbering the initial point $1$ and placing residue zero last.

| Word | `RRR` | `LRR` | `RLR` | `RRL` | `LLR` | `LRL` | `RLL` | `LLL` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Position | 5 | 14 | 15 | 16 | 17 | 18 | 28 | 32 |

The positions can change in a larger table. The order cannot.

See [singlePair and separate_iff](Period32/Level.lean) and
[orbitOrder](Period32/Dictionary.lean). Lean's `word` stores the last
attachment at the head, so `orbitOrder` reverses its input lists.

## Exact sizes

Let $A_d$ denote the Laver table of size $2^d$. Define $q(k)$ to be
the least $d$ for which the first row of $A_d$ has period at least
$2^k$, if such a $d$ exists. Put $d_0=1$ and $d_{i+1}=q(d_i)$.

**A finite example of size $m$ exists exactly when $d_h$ exists and
$m\ge 2^{d_h}$.** Indeed, condition 3 is the [return criterion](Returns.md).
The cycle itself must have size at least $2^{d_h}$. The canonical table
at that size works, and adjoining absorbing points realizes every
larger size. The same criterion says that every positive return time
of the chosen point must be divisible by $2^{d_h}$.

| Choices | Leaves per tree | Values to separate | Least size when defined |
|---:|---:|---:|---:|
| 2 | 4 | 4 | $8$ |
| 3 | 5 | 8 | $32$ |
| 4 | 6 | 16 | $2^{q(5)}$ |
| 5 | 7 | 32 | $2^{q(q(5))}$ |

The existence of a finite example **at every level** is equivalent to
unbounded first-row periods. The Lean proofs of [sizes and allLevels](Period32/Level.lean)
use the graph of the partial iteration, leaving totality open.
[sixLeafMinimum](Period32.lean) also derives the six-leaf minimum from
the [seven-occurrence test](Seven.md).

## How the order emerges

The [cycle of the periodic point](Period32/Orbit.lean) is a Laver table
$A_d$ with $x=1$. Write residues as $0,\ldots,2^d-1$, placing $0$
**last** when ordering the cycle. Condition 3 means that $u_h$ has
nonzero residue. Call this survival. Survival protects all trees of
depth at most $h$, where a leaf has depth zero. Our mixed combs have
depth $h+1$, so the last step needs a separate argument.

* **Two left attachments compared.** If row 1 has period $2^e$,
  then $L$ reads the value of its argument in $A_e$ and maps it through
  one strictly increasing first-row period, ending at zero. Survival
  of $u_h$ in $A_d$ is equivalent to survival of $u_{h-1}$ in $A_e$.
  This gives induction for two words ending in `L`. Two words ending
  in `R` are compared by cancelling a common successor.
* **The mixed case.** Write $F(i)=1*i$. After a positive entry $a$
  of this row the next entry is $a*2$. For a mixed comb of value $w$
  below a positive row entry $F(j)$, [spacing](Period32/Spines.lean)
  gives $w+1<F(j)$ and $w*2\le F(j)$ if the successor still fits the
  depth bound. The induction uses $(w+1)*2\le w*2$ in the relevant
  range, by projecting to the period of the successor row.
* **The last step.** A collision between opposite endings forces the
  word ending in `R` to end in `RR` by parity. Thus $F(j)=w+2$, with
  $w$ the value before those two steps and $j$ the other word's input
  in $A_e$. The preceding entry $F(j-1)$ is at most $w$. Strip trailing
  `R` letters from the word for $w$. Spacing keeps it in the same interval
  between first-row entries, so it must have started there at $F(j-1)$.
  Hence $j-1$ is either $1$ or the value of a shorter word in $A_e$.
  The first case would give a long tree of value $2$. The second would
  place a last-level word immediately after a shorter interior word.
  [Recognition](Period32/Numerals.lean) and [notAfter](Period32/Boundary.lean)
  exclude these cases. This proves separation.
* **Necessity.** When $u_h$ vanishes, both special words vanish.
  At $h=2$ this follows in $A_2$ and its quotients. Each subsequent
  step just adds an `L` to both words and uses the first-row projection.
  See [deadPair](Period32/Level.lean).

To compute the order, start with score $1$. For $B=h+2$ multiply by
$B$ on `L` and add $1$ on `R`. The [score theorem](Period32/Score.lean)
orders **all lengths up to $h$** by cycle position, breaking any tie by
placing a length-$h$ word before a shorter one. Such ties can occur.
In $A_3$ the words `RR` and `L` both give $4$, although all four
two-letter words have different values.

For fixed length the scores have a simpler description. With $r$ left
attachments a score lies between $B^r$ and $(h+1)B^r$, so different
counts give disjoint ranges. At the first differing letter between two
words with the same count, suppose the common score is $s$ and the
first word takes `L`. With $a$ further left attachments in that word,
its score is at most $(Bs+h)B^a$. The second word takes `R`, has
$a+1$ left attachments remaining, and scores at least $(s+1)B^{a+1}$.
This proves the [alphabetical rule](Period32/Dictionary.lean).

## Other trees at the same threshold

Assume $u_h$ survives. The following facts hold for arbitrary bracketings.

* Among trees on exactly $h+1$ leaves, the fully left-associated and
  fully right-associated trees are the unique minimum and maximum.
  With depth at most $h$ instead, the maximum is still $u_h$ and is
  attained precisely when the path to the rightmost leaf has length
  $h$. See [extrema and ceiling](Period32/Extrema.lean).
* At depth at most $h$, the smallest value of a tree that is not fully
  left-associated is the entry in row $h$, column $2$, strictly above
  $h+1$. Multiply the left-associated tree on $h$ leaves by $x*x$ to
  attain it. Even at depth $h+1$, only the corresponding left-associated
  tree can take each of the first $h+1$ values. See [gap, sharp and recognize](Period32/Numerals.lean).
* Testing all equations with one fully left-associated side through
  $h+3$ leaves **in total** is equivalent to condition 3. If the next
  length gives a false equality, its only possible form up to symmetry
  is $u_{h+1}*x=x$. See [orbitTest_iff and nextOrbitCollision](Period32/OrbitTests.lean).

For $2\le h\le12$, [pairTest](Period32.lean) also shows that the single
comparison detects whether this point correctly tests **all** equations
through $h+3$ leaves in total. Extending that last assertion to sixteen
total leaves remains open here.
