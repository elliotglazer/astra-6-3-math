# One comparison through every length

Let $x$ be periodic under $y\mapsto y*x$ in a left-distributive
algebra. Start with $x*x$, then attach a fresh $x$ on the left (`L`)
or right (`R`) at each step. Read the letters in chronological order.
The empty word denotes $x*x$.

**To tell whether all 31 words through four steps are distinct,
compare just `LRL` and `LLRR`.** If this pair differs then every pair
differs, even in an infinite algebra.

The same rule works at every height $h\ge 2$. For $h\ge3$ compare
$L^{h-3}RL$ with $L^{h-2}RR$. This tests all $2^{h+1}-1$ words of
length **at most** $h$. See [`onePair`](Period32/OnePair.lean).

| Steps allowed | Words | Compare | Least finite size |
|---|---:|---|---|
| 0 to 2 | 7 | `L` and `RR` | $16$ |
| 0 to 3 | 15 | `RL` and `LRR` | $131072$ |
| 0 to 4 | 31 | `LRL` and `LLRR` | $2^{r_4}$ when defined |
| 0 to 5 | 63 | `LLRL` and `LLLRR` | $2^{r_5}$ when defined |

Here $r_h$ is the first exponent $d$ at which the indicated pair
differs in $A_d$ at 1. Let $q(k)$ be the first exponent at which the
period of row one reaches $2^k$. The [16 words of length exactly
four](Spines.md) first separate at size $2^{q(5)}$. For all 31 words
the exponent satisfies

$$
\boxed{q(65)+q(5)-9\le r_4<q(q(5)).}
$$

The lower bound holds whenever a finite example exists and forces
both crossings to exist. Existence of $q(q(5))$ suffices for existence
of $r_4$ and the strict upper bound. In particular **$q(17)<r_4$**.
The pair `RLL` and `LRRL` first separates at $q(17)$, well before
the last collision disappears. See [`thirtyOneBound` and
`beyondSeventeen`](Period32/SixtyFive.lean) and
[`thirtyOneWindow`](Period32/Interleave.lean).

## A single row decides the test

Write $u_0=x$, $u_{i+1}=x*u_i$ and $D(w)=(w*x)*w$. On the cycle,
use the table $A_d$ with $x=1$. Right multiplication by 1 is successor
modulo $2^d$. Set $w=u_{h-1}$. The longer word gives $(w*1)*1$.
By left distributivity the shorter gives $w*2=(w*1)*(w+1)$. In row
$w*1$ these columns agree precisely when its period divides $w$.
Thus the test is **$D(w)\ne0$**.

For $h=4$ this is the nine-leaf term $(u_3*x)*u_3$. Equivalently,
**the period of row $u_3*1$ must reach 32**. More generally put
$d_0=1$ and $d_{i+1}=q(d_i)$ whenever defined. The period needed in
row $u_{h-1}*1$ is $2^{d_{h-1}}$. For $h\ge3$ this is the minimum size for
separating level $h-1$ alone. Indeed, projection to a table of that row's period
must keep $u_{h-1}$ nonzero. See [`onePeriod` and `period31`](Period32/Interleave.lean).

For every $h\ge2$, the possible finite ambient sizes are exactly
$m\ge2^{r_h}$ if $r_h$ exists, and there are no finite examples
otherwise. A larger set can retract onto a working example, with
products computed after retraction. Conversely, every example contains
its periodic point's cycle, itself a working binary table. See
[`size_iff`](Period32/ThirtyOne.lean) and
[`FirstThrough.sizes`](Period32/Interleave.lean).

## Why 17?

In $A_{17}$, the first row begins $1*1=2$, $1*2=12$, $1*3=65550$.
So `LRR` gives 14 and `RL` gives 65550. The difference is exactly
$2^{16}$. These words coincide in every smaller table. The other
candidate pair, `RRL` and `LL`, already separates in $A_9$. Projection
therefore settles both directions.

The [entry proof](Period32/Seventeen.lean) avoids building $2^{34}$
cells. It follows row 14 through column 16. The first 15 outputs
encode the column number in binary with each bit repeated four times.
Column 16 gives 65536. To justify this pattern, the
[digit argument](Period32/Digits.lean) bounds the periods of the rows
used when adding 1, 16, 256 or 4096. It uses the pinned dyadic bounds
and a finite version of the shifted digit argument from Laver Dynamics.
Left distributivity then transfers the calculation back to row one.

## Which words can tie?

Suppose the $2^h$ words of length $h$ are distinct, where $h\ge2$.
If two words of lengths at most $h$ coincide, their lengths must be
**$h$ and $h-1$**. Remove any common final `L` letters. Up to exchanging the
words, only two possibilities remain.

* `RR` and `L`.
* $p\,\mathrm{LRR}$ and $p\,\mathrm{RL}$ for a common initial word $p$.

Both shapes occur. In the eight-element table `RR` and `L` both give
4. In the 32-element table `LRR` and `RL` both give 14.

The shape restriction first reduces the test to $2^{h-2}$ comparisons.
Take each word of length $h-1$ ending in `L` and construct its only
possible longer partner. If the shorter word consists of `L` letters, replace
its first `L` by `RR`. Otherwise replace its last `RL` by `LRR`.
At four steps this gives `LLL` versus `RRLL`, `RLL` versus `LRRL`,
`LRL` versus `LLRR` and `RRL` versus `RLRR`.

The rule works **without checking the top level first**. Write
$u_0=x$, $u_{i+1}=x*u_i$. If the top level fails to separate, then
$u_h$ vanishes on the cycle in residue notation. The shorter all-left
word equals $u_h$, and its longer partner also vanishes by
[deadPair](Period32/Level.lean). This one comparison therefore forces
top-level separation. Equivalently, it suffices that the two top levels
have disjoint sets of values. See [through_iff_pairs and
through_iff_adjacent](Period32/Across.lean).

## Why two rights, exactly?

Work on the cycle $A_d$. Write $F(j)=1*j$, using $0$ for the last
residue. The [score theorem](Period32/Score.lean) says a tie can only
involve a word of length $h$ and a shorter word. A shorter word ending
in `R` is excluded by [notAfter](Period32/Boundary.lean), since it is
the successor of a word of length at most $h-2$. If both words end
in `L`, cancel that step in the table whose size is the period of row
1 and continue there.

Now the longer word ends in `R` and the shorter in `L`. Give a word
score 1 initially and replace the score $s$ by $Bs$ on `L` and by
$s+1$ on `R`, with $B=h+2$. Of two tied words the longer has smaller
score. The next possible score ending in `L` is the next multiple of
$B$. It is realized by removing the terminal run of `R` letters and inserting
an `R` before the preceding `L`, or by `L` alone if no such letter
exists. This candidate fits the length budget. Its position must lie
between the tied positions and it must be the shorter word, by
injectivity at the top level and below it. The run must contain at
least two `R` letters for the length to decrease.

Three would be impossible. Write $w$ for the value before the last
three successors. If $w+3=F(j)$, the [spacing lemma](Period32/Spines.lean)
gives $w*2\le F(j)$. But
$$
w+3\le (w+1)*2 < w*2.
$$
The first inequality uses the surviving second column. For the strict
one use $w*2=(w+1)*(w+1)$ and project the right argument to the period
table of row $w+1$. Its projected value is at least 3, since the word
for $w$ already starts at $x*x$ and there is still room for its
successor. Thus column 2 occurs strictly earlier in the row.
See [strictStep, threeRight and tieShape](Period32/Ties.lean).

## Why one pair controls the others

For a residue $a$ in $A_d$, let $v(a)$ be its 2-adic valuation with
$v(0)=d$, and put $J_a(i)=v(a*2^i)$. Then $v(a*b)=J_a(v(b))$.
The maps are increasing strictly below the cap $d$, fix indices below
$v(a)$ and satisfy $J_{a*b}J_a=J_aJ_b$. Write $c_i=v(u_i)$, so that
$J_1(c_i)=c_{i+1}$. The absorption identity gives $J_a(c_i)=c_{i+1}$
for any term $a$ of depth at most $i$.

Suppose $D(w)\ne0$ for $w=u_{h-1}$ and write $k=w*1$, $R=v(D(w))$.
Then $c_{h-1}<d$ and

$$
J_k(c_{h-2})=c_h,\qquad J_k(c_{h-1})=R<d.
$$

For the first equality, $J_w$ fixes $c_{h-2}$ and sends $c_{h-1}$
to $c_h$. Thus $c_h<R$, so level $h$ separates. Two kinds of
competing comparisons remain.

**A pair ending in a common L.** The rows $k*1$ and $k*k$ agree
modulo $2^R$. Indeed $k$ agrees with 1 modulo $2^{c_{h-1}}$, and
left multiplication by $k$ transports that agreement to $R$.
Also $J_{k*1}(c_h)=R$ by the two displayed identities. Hence for
every $i<c_h$ we have

$$
J_{k*k}(i)=J_{k*1}(i)\le R-(c_h-i).
$$

Take $i=c_{h-1}$. Left distributivity gives
$k*k=w*2=1*(u_{h-2}*1)$, so at this index the left side is
$v(1*D(u_{h-2}))$. Thus the previous test survives in the table whose
size is the period of row one. Induction separates all pairs ending
in a common `L`. The base case $h=2$ compares `RR` and `L` directly.
See [`transferGap` and `defectGap`](Period32/CriticalPair.lean).

**An exchange with a different prefix.** A remaining pair has shape
$p\,\mathrm{LRR}$ and $p\,\mathrm{RL}$. Write $z$ for the word
$p\,\mathrm L$, of length $h-2$. If it is the all-left word this is
the selected pair. Otherwise $v(z)\le c_{h-2}$. To see this, project
to exponent $c_{h-2}+1$. Level $h-2$ separates there and the all-left
word is zero, so $z$ cannot vanish. Consequently

$$
v(D(z))=J_{z*1}(v(z))
\le J_{z*1}(J_z(c_{h-2}))
=J_z(c_{h-1})=c_h<d.
$$

This finishes the [one-comparison proof](Period32/OnePair.lean).

## Where the first separations fall

The simultaneous thresholds interleave with the single-level thresholds.
For $h\ge2$, existence of $d_{h+1}$ implies

$$
d_h<r_h<d_{h+1}.
$$

The first strict inequality follows from $c_h<R$ above. For the second,
when $c_{h+1}<d$, absorption gives $J_k(c_h)=c_{h+1}$ and therefore
$R<c_{h+1}$. Moreover, for $h\ge3$, existence of $r_h$ forces all
indices on the right of the following bound to exist and gives

$$
r_h\ge q(r_{h-1})+d_h-d_{h-1}.
$$

This follows from the common-`L` estimate with $i=c_{h-1}$, since
$c_j=d_j-1$ at a working exponent. See
[`interleave` and `forcedGap`](Period32/Interleave.lean).

## Why the 31-word bound reaches q(65)

Work at a successful exponent and take $h=4$. We have $c_2=2$,
$c_3=4$, $c_4=q(5)-1>8$. In the estimate for $J_{k*k}$ use **index
8** instead of 4. Since $8=J_1(3)$ and $k*k=1*a$ for $a=u_2*1$,

$$
J_1(J_a(3))+(c_4-8)\le R.
$$

Now $J_a$ sends $0,1,2$ to $1,4,16$. The last value is the cut
of $D(u_2)$ from the exact 15-word result. Put $y=a*3$. Row 3 sends
indices 0 and 1 to 2 and 3, so $J_y(1)=16$ and
$J_y(4)=J_a(3)$. Also $J_y(0)=0$. For $t=1,2$, choose a row $b$
sending $0,t$ to $t,2t$, respectively row 1 or row 3. Then $J_{y*b}$
sends $0,J_y(t)$ to $J_y(t),J_y(2t)$. Strict growth gives
$J_y(2t)\ge2J_y(t)$ as these outputs are below the cap. Doubling
twice gives $J_a(3)\ge64$.

It follows that $R\ge J_1(64)+c_4-8$. The first exponent with period
at least $2^{65}$ is $J_1(64)+1$, giving the claimed lower bound.
The [calculation](Period32/SixtyFive.lean) uses the checked small
table and the preceding exact threshold. It requires no further
table enumeration.
