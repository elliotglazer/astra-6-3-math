# Finite gaps and internal covering

This is a conditional improvement of the ultrapower obstruction in
Compact-hats.tex. It does not settle strong compactness alone.

Let \(M\subseteq V\) be a transitive inner model with choice closed under
\(\theta\)-sequences, where \(\lambda\) is a strong limit in \(V\) of
cofinality \(\theta\). Put \(\Delta=(\lambda^+)^V\), a cardinal also
in \(M\). Fix \(b<\omega\). In \(M\) every family of fewer than
\(\Delta\) binary stacks on \(\lambda\) admits a row of length
\(\theta\) of \(b\)-sets eventually monochromatic in each stack.
Indeed its external size is at most \(\lambda\), so take increasing
subfamilies of size \(<\lambda\) in \(V\) covering the family and
choose \(b\) equal columns at each stage. The row belongs to \(M\)
and its property on the given family is absolute.

More generally suppose that, in \(M\), there is a cover of its stacks
by \(\Delta^{+r,M}\) classes for finite \(r\ge 0\), each of which can
be treated as a single item for the row test. The precise requirement
is that any union of fewer than \(\Delta\) classes has such a row
for every fixed \(b\). For instance use singletons if
\((2^\lambda)^M\le\Delta^{+r,M}\).

In \(M\), for every \(n\ge r+3\) and finite \(k\ge2\),
\[
    v_{n,k}(\lambda)\ge (n-r-2)/2+(r+2)2^{-k},\qquad
    g_{n,k}(\lambda)\ge\lfloor(n-r-2)/2\rfloor .
\]
Index each stack by its least covering class. At each of \(r\) stages
remove the player of largest current label and use fixed injections
of the segment through that label into the preceding cardinal to
relabel all remaining stacks. Then remove the player with the largest
label in \(\Delta\). The composition of the injections allows one to
recover a family of fewer than \(\Delta\) possible original classes
for the survivors. Choose a row for their union, remove the player
with latest homogeneity threshold, and use the block at that threshold.
Break ties by seat number. Every surviving player can compute these
same removals and the same block from the visible stacks. Pairing
the survivors, copying or complementing on that block, gives the
integer guarantee. For the lottery, each player samples \(k\) offsets
without replacement from the block of length \(b\ge k\) and guesses
a common fair bit. The sampling choices and bit require only a finite
random seed. A constant block gives \(1/2\), any other block gives at
least \(2^{-k}-\binom{k}{2}/b\) by comparison with replacement.
Sending \(b\) to infinity proves the bound.

If \(j:V\to M\) is a \(\kappa\)-complete ultrapower with critical point
\(\kappa\), \(\kappa\) is strongly compact, and \(\kappa<\lambda<j(\kappa)\)
is singular strong limit of cofinality \(\theta<\kappa\), failure of
any finite-list improvement on \(\kappa\) therefore implies
\[
    (\Delta^{+(\omega+1)})^M\le (2^\lambda)^M<(\lambda^{++})^V.
\]
Indeed any improvement at \(\lambda\) in \(M\) gives one at
\(j(\kappa)\) and reflects to \(\kappa\). Equality at the internal
\(\omega\)-th successor is impossible by König's theorem. The upper
bound follows by Solovay's argument in Compact-hats.tex. For a
fixed \(r\) the indicated bound at \(r+3\) players is already
strictly above fair at \(k=2\). The deterministic win at \(r+4\)
players at every guess length specializes to the target game only
when \(r=0\).

# First wins without the logarithmic loss

The following is independent of the ultrapower discussion. The notation
for the collision and doubling arguments is from first_growth.md.

Suppose \(z>1\) and define
\[
 d_0=\log(p/(p-1)),\quad g_0=\log(z/z'),\quad
 \lambda=\log z/g_0,\quad t=p^{1-\lambda}(p-1)^\lambda,\quad
 \tau=\log_2 t .
\]
Here \(0<z'<1\), so \(0<\lambda<1\). The sharper result is
\[
                       N(k)=O_{a,p}(k^\tau)
\]
with no logarithmic factor. At \(a=3,p=4\) one has \(\tau<1.914\).

Write \(A_k(q)\) for the least number of players having a list of
\(q\) complete strategies at \(k\) guesses such that, on each deal,
some strategy on the list gives at least one correct player. There
is no requirement that this strategy be identified by its own players.
An outside observer seeing all the stacks can identify its first
successful index. Also \(N(k)\le q A_k(q)\) by replacing each seat
with \(q\) copies, using the XOR as virtual stack, and giving copy
\(i\) the prediction from strategy \(i\), corrected by XOR with the
visible copies in that seat.

## One step reducing a list

Let a primary group have \(x\) strategies of which a fraction at least
\(d>0\) succeed on each deal. Let \(r=R(x)\) be the least positive
integer with \(r^r\ge x\). Add \(r\) disjoint helper groups of size
\(A_k(H)\). Each group's symbol in \([H]\) is the first successful
index on its own guaranteed list. An individual helper can alternatively
use the true word on the first \(k\) positions, with \(H=2^k\).
Given \(0<\epsilon<1\), the resulting team has a list of length
\[
       x'=\left\lceil\frac{4(\log 2+r\log H)}{d\epsilon^2}\right\rceil
\]
of which a fraction at least \(d(1-\epsilon)\) succeed on each deal.

For every vector \(v\in[H]^r\) independently take a list of \(x'\)
independent uniform samples from \([x]\). For a fixed set \(A\) of at
least \(dx\) successful primary indices, the probability a given list
hits \(A\) fewer than \(d(1-\epsilon)x'\) times is at most
\(\exp(-d\epsilon^2 x'/2)\) by the binomial lower tail bound.
Union over at most \(2^x\) choices of \(A\) and \(H^{rx}\) sequences
of \(x\) distinct vectors. The probability of \(x\) or more exceptional
vectors for some \(A\) is below one. Fix the arrays.

For each \(A\) match its exceptional vectors to distinct coordinate
lines through them as in first_growth.md, possible since their number
is less than \(x\le r^r\). At each index of the new list, the primary
group follows the indicated sample in the array for the visible \(v\).
Each helper group sees \(A\) and its own coordinate line, since it
knows every other symbol. It uses the strategy at the missing
coordinate of the vector matched to that line, if any, and an arbitrary
strategy otherwise. This is the same helper strategy at all \(x'\)
indices. A matched helper therefore wins at every index on an
exceptional vector, while on other vectors the primary group supplies
the density. The combined group now has an ordinary list with the
asserted property. In particular a later helper can compute its entire
success set from the combined group's stacks. No assumptions about
independence of successes are needed.

## Descending induction in the number of output rows

Fix \(B=2\tau+6\) and choose \(\alpha>0\) sufficiently small that
\[
        \beta=\alpha g_0/d_0<1/4,\qquad
        \alpha B\log 2/d_0<1-\lambda .
\]
Take a fixed integer \(D\ge 3/\alpha\). Write \(j=\lceil\log_2 k\rceil\)
and \(P=t^j\). For all sufficiently large \(k\) we prove, by descending
induction on the integers \(\lfloor k^B\rfloor\ge q\ge q_0\),
\[
                           A_k(q)\le C P q^{-\alpha}.
\]
The fixed constant \(q_0\) will be sufficiently large in terms of the
parameters alone.

**Initial list.** Use
\[
                 u=\lfloor \lambda j+(\alpha/d_0)\log q\rfloor
\]
frozen steps out of the \(j\) doublings. The choice of \(\alpha\)
ensures \(u\le j\). The number of boxes and the gain satisfy
\[
       P_q=p^{j-u}(p-1)^u\le e^{d_0}P q^{-\alpha},\qquad
       z^{j-u}(z')^u\ge q^{-\beta}.
\]
The hit and length estimates of first_growth.md therefore give a
list of \(W\) strategies on \(2P_q\) players of success density at
least \(q^{-\beta}/8\), with \(\log W=O(P_q)\). Here \(P_q\ge3^j\)
and \(\log q=O(j)\), so the constants are uniform in the whole range
of \(q\). Apply the list reduction once, using \(R(W)=O(P_q)\)
individual helpers, \(H=2^k\), and \(\epsilon=1/2\). This costs in
total at most \(C_0P q^{-\alpha}\) players and yields length and density
\[
                      x\le k^{\tau+2}q^\beta,\qquad
                      d\ge q^{-\beta}/16
\]
for sufficiently large \(k\). If \(x\le q\) we can pad the list and
are done. In particular this settles the top of the induction.

**Further reductions.** Whenever \(x>q\), take
\[
       r=R(x),\qquad H=q r^D,\qquad \epsilon=1/\log x .
\]
All the lengths \(x\) requiring such a step are at most
\(k^{4(\tau+2)/3}\), because \(x\le k^{\tau+2}q^\beta\)
and \(q<x\). Thus \(r=O(\log k)\) and
\(q<H\le k^B\) for sufficiently large \(k\), uniformly over all
the steps. We may apply the induction hypothesis at \(H\).

As long as \(d\ge q^{-\beta}/32\), the new length is bounded by
\[
            x'\le C_1 q^\beta(\log x)^4\le x^{1/2}.
\]
Indeed \(r=O(\log x)\), \(\log H=O_D(\log x)\), and
\(\beta<1/4\). Increase \(q_0\) once to obtain the last inequality.
In every initial segment of these steps the sum of \(1/\log x\)
is at most \(2/\log q\), by summing backwards from its last step
using the halving of the logarithms. The product of the density
factors \(1-\epsilon\) is at least one minus this sum, hence at
least \(1/2\). Induction on the steps justifies the density bound
and the shrinking length throughout.

By the descending induction hypothesis, each additional step costs
at most
\[
            r A_k(H)\le C P q^{-\alpha}r^{1-D\alpha}
                     \le C P q^{-\alpha}/\log x ,
\]
since \(r^2\ge r\log r\ge\log x\). The sum of these costs is at most
\(\tfrac12 C P q^{-\alpha}\) for sufficiently large \(q_0\).
Taking \(C\ge2C_0\) closes the induction. At termination pad to
length \(q\). Taking \(q=q_0\) and applying the XOR simulation proves
the claimed \(O(P)\) deterministic bound.

# A stronger exponent for a three-guess win by four players

Suppose \(N(3)=4\). Then \(N(k)=O(k^\tau)\), where \(\tau\) is
the unique root in \((1.76,1.77)\) of
\[
       1-3\cdot 2^{-\tau}-2\cdot 3^{-\tau}+4\cdot 6^{-\tau}=0.
\]
Numerically \(\tau=1.7667203950995\ldots\). This uses the preceding
row reduction and descending induction, with a different source of
initial lists. The sign of the displayed expression changes on the
given interval. It is strictly increasing there since, for
\(a=2^{-\tau}\), \(b=3^{-\tau}\), the partial derivatives in
\(a,b\) are \(-3+4b<0\), \(-2+4a<0\).

## Menus with unequal lengths in the branches

Use a tree of binary coloring boxes. Each node has a target size \(k\)
and a target gain \(g\le1\). A menu of length \(L\) at a node with
\(P\) boxes gives each box \(L\) sets of \(k\) distinct positions,
using only the other colorings. Its gain is the guaranteed number
of monochromatic entries in total over the boxes, divided by \(L\).
At a leaf \(k\le3\), one can equally well take a fixed number of boxes,
each listing all \(k\)-subsets of \(2k-1\) fixed positions. For each
box at least one listed set is monochromatic. Taking as many boxes
as entries gives gain at least one and all leaf parameters are bounded.

At an internal node \(k\ge4\), assign to each of the four children
an arity \(h_i\in\{2,3\}\), put \(k_i=\lceil k/h_i\rceil\) and
use its \(P_i\)-box, length-\(L_i\) menu on each of countably many
disjoint copies of the positions. The palette size is
\(q_i=3^{P_i L_i}\), by recording monochromatic color or failure
for every entry. For the witness strategy on four players, choose
binary table families of separate sizes \(D_i\) for these palettes
as in first_growth.md with error \(e=1/[32(k+1)^2]\).

If branch \(i\) is a pair branch let \(w_i\) be the fraction of the
three pairs in its three requested positions that are monochromatic
in its palette. If a triple branch let \(w_i\) equal one when all
three colors are the same and zero otherwise. The conditional
probability of a correct witness announcement at that branch upon
averaging its own table is bounded in the two cases by
\[
             b_i+c_i w_i+e,\qquad
   (b_i,c_i)=(1/8,3/8)\quad\hbox{or}\quad(1/4,1/4).
\]
For pairs the three possibilities are \(w_i=0,1/3,1\), with bounds
\(1/8,1/4,1/2\) apart from the error. For triples use \(1/4\)
whenever at least two colors occur. Since at least one player
always succeeds,
\[
             \sum_i c_i\,\mathbb E w_i\ge 1-\sum_i b_i-4e .
\]

The table count in branch \(i\) can be taken exactly
\(D_i=\binom{3}{h_i}L_i T\), for the same sufficiently large
integer \(T=O(k^4(1+\max_i P_i))\). Indeed the sampling bound
requires only \(O(k^4 P_i L_i)\) tables. Each box in branch \(i\)
records all assignments of the other branches' tables and all
the \(\binom{3}{h_i}\) choices of a subset. For each of these use
every one of the \(L_i\) inner entries, joining corresponding
entries over the \(h_i\) selected copies and trimming to \(k\).
The common list length is exactly
\[
             L=L_i\binom{3}{h_i}\prod_{j\ne i}D_j
               =\frac{\prod_j D_j}{T}.
\]
Each box has the necessary information, since the outer rule omits
its entire branch and the inner rule omits the box. A monochromatic
outer entry has identical inner records throughout. Thus if child
gains are at least \(\gamma_i\), the parent gain is at least
\[
             \left(1-\sum_i b_i-4e\right)
             \min_i(\gamma_i/c_i).
\]
Whenever there are at most three triple branches the first
parenthesis is at least
\((1-\sum_i b_i)(1-1/(k+1)^2)\).

## Two gain states

A node in state 1 uses three pair children and one triple child.
A node in state 2 uses two pair children and two triple children.
Every pair child is in state 1 and every triple child in state 2.
The target gains are \(g_1=1\), \(g_2=2/3\), giving
\(g_{\text{child }i}/c_i=8/3\) in both cases. The two values of
\(1-\sum b_i\) are \(3/8\) and \(2/8\). Therefore the gain
calculation supplies exactly the desired parent gain times the
error factor and the smallest inherited fraction. Along each path
the sizes \(k\) strictly decrease, so the product of all these error
factors is at least \(\prod_{n\ge1}(1-1/(n+1)^2)=1/2\).

For \(a=2^{-\tau}\) and \(b=3^{-\tau}\), the positive matrix
\[
                 \begin{pmatrix}3a&b\\2a&2b\end{pmatrix}
\]
has eigenvalue one with positive right eigenvector
\((1,(1-3a)/b)\), by the defining equation. Write \(v_i\) for
these two coordinates. By induction on \(k\ge2\), the state-\(i\)
box count is at most \(C v_i(k-1)^\tau\), using a constant that
covers the leaves. Indeed \(\lceil k/h\rceil-1\le(k-1)/h\)
and every child of an internal node has size at least two.

The logarithm of the resulting list length is \(O(P)\). At each
internal node \(\log L\le\sum_i\log L_i+O(1+\log k)\) by the
choice of \(T\). The sum of these error terms is \(O(P)\), as one
can see by dividing the error equally among all descendant leaves.
A node of target size \(k\) has at least \(k/3\) leaves,
by induction since each node has at least three children of sizes
at least \(k/3\). An ancestor \(u\) levels above a leaf has size
at most \(3^{u+1}\) and at least \(2^u+1\), by the size recursions
and the fact that all leaves here have size two or three. Its charge
at that leaf is \(O((u+1)/2^u)\), a summable bound.

## Prefixes of cheaper steps

The descending induction only needs, for every
\(q_0\le q\le k^B\), an initial list on \(O(k^\tau q^{-\alpha})\)
players with logarithm of length \(O(k^\tau q^{-\alpha})\) and
success density at least \(c q^{-\beta}\), for some fixed
\(\alpha>0\), \(0<\beta<1/4\), \(c>0\). The proof above applies
verbatim with different constant factors in the density bounds.

To obtain such lists use \(u=\lceil\sigma\log q\rceil\) frozen
pair doublings at the root, followed at each descendant by the
state-1 construction on \(\lceil k/2^u\rceil\) positions. In a
frozen step there are three pair branches, with the fourth input
constant zero or one uniformly, and both possibilities included
in the menus. The fourth seat scores at most \(1/2\) in expectation,
so the step has gain multiplier at least \(1/3\) apart from the
usual error. In the length formula the additional factor of two
only contributes a constant to the logarithm. Choose \(\sigma>0\)
so that \(B\sigma\log 2<1\) and \(\beta=\sigma\log 3<1/4\).
Then the box count and relative gain satisfy
\[
 P=O(3^u(k/2^u)^\tau)=O(k^\tau q^{-\alpha}),\qquad
 \alpha=\sigma\log(2^\tau/3)>0,\qquad
 \text{gain}\ \ge 3^{-u}/2\ge q^{-\beta}/6.
\]
Here the standard error factors still have product at least \(1/2\)
over the whole path. Every subtree has size polynomial in its own
target, so the same charging argument gives \(\log L=O(P)\).
In particular \(P\ge k/3\) by the leaf bound. Apply the lottery
sampling in first_growth.md with the XOR pairs of actual players,
using density \(q^{-\beta}/48\). This gives the required initial
lists, since \(\log q=O(\log k)=O(P)\).

## The five-player boundary at three guesses

If \(N(3)\le5\), one likewise obtains
\(N(k)=O(k^{\log_2 5})\) without a logarithmic loss. Ordinary
five-branch pair doublings have gain one before error factors.
Use them for the main construction. To supply the cheaper prefix
use a fixed tree that takes a menu on \(n\) positions to one on
\(8n\) positions with 121 copies of the input.

* At the root use four pair branches targeting \(4n\) each and one
  triple branch targeting \(3n\).
* Each \(4n\) branch uses two ordinary doublings for \(25\) copies.
* The \(3n\) branch uses four pair branches at \(2n\) and one triple
  branch at \(n\). Trim \(4n\) to \(3n\) in the pair cases. Each
  \(2n\) branch uses one ordinary doubling, giving \(21\) copies
  for this part.

Thus the total number of copies is \(4\cdot25+21=121<125\).
The two nodes with a triple branch each have multiplier \(2/3\)
before errors, by \((1-4/8-1/4)/(3/8)=2/3\). The net multiplier
is at least \(4/9\). Take \(e=1/[64(k+1)^2]\) at a node of target
size \(k\), so the product of error factors along each path is
again at least \(1/2\). The same normalized table counts work
with five branches. The preceding log-length proof applies with
the lower size growth along a path changed from \(2^u\) to a
constant times \((3/2)^u\). For the ordinary doublings this follows
from \(k_{\rm child}=\lceil k/2\rceil\) at \(k\ge4\), and the
displayed fixed tree also has this growth.

With \(\tau=\log_2 5\), \(B=2\tau+6\), take
\(u=\lceil\sigma\log q\rceil\) copies of the fixed tree as the upper
levels and use ordinary pair doublings at the bottom to reach
\(n=\lceil k/8^u\rceil\). Trim the final \(8^u n\) to \(k\).
Choose \(B\sigma\log 8<1\) and \(\beta=\sigma\log(9/4)<1/4\).
The box count is at most
\[
 O(121^u(k/8^u)^\tau)=O(k^\tau q^{-\alpha}),
 \qquad\alpha=\sigma\log(125/121)>0,
\]
and the gain is at least \((4/9)^u/2\ge (2/9)q^{-\beta}\).
This gives the same initial-list hypotheses and proves the claim.

# Smaller finite bounds by compressing the first record

With \(N(3)=4\), the minimal Hall obstruction test of first_growth.md
gives
\[
                    N(14)\le712,\quad N(15)\le744,\quad N(16)\le822.
\]

In the first doubling use a deterministic \(t\)-guess strategy on
\(P_0=4\) or 8 players, respectively \(t=3\) or 4. For \(t=4\)
use the ordinary product bound \(N(4)\le8\). Name the first winning
player as the color of a copy. All affine binary maps on the vector
space of these \(P_0\) colors give \(D_1=2P_0\) tables with exact
three-wise frequencies. By the three-guess pair calculation the gain
of the first doubling is at least \(4/3\). For each witness seat
and each assignment of tables to the other three witness seats,
the three requested positions have either no pair of equal colors,
one pair with a common color, or all three pairs with a common color.
These possibilities give \(1+4P_0\) records. Each recorded pair
certifies success for the corresponding named player on both copies.
Thus we can use a palette of size
\((1+4P_0)^{4D_1^3}\) in the second doubling. Extra actual hits
can be ignored.

For \(k=15,16\), use \(t=4\), so \(P_1=32\),
\(L_1=3\cdot16^3\), and palette \(q=33^{4\cdot16^3}\), trimming
the final output to 15 when needed. For \(k=14\), use \(t=3\).
The first doubling has 16 players at six guesses. Replace every
player by two whose XOR supplies the stack for the six guesses,
and add a seventh guess on a fixed separate position. The two
players target opposite values for the XOR of their bits there.
Thus a winning slot for the virtual player supplies one successful
member, and the identity of that member is the same for all such
slots. The added information costs just 16 bits per copy. Now
\(P_1=32,\ L_1=3\cdot8^3,\ q=2^{16}17^{4\cdot8^3}\).

In all three cases \(P=128\),
\(L=3L_1D(q,e)^3\) and
\(\Gamma=(4/3)(1/2-4e)/(3/8)\). Use \(d_0\) in the table as a
lower bound for \(d\), justified by
\(d\ge m(\Gamma+\Gamma^2/256)-(k-s)\log 2\). The last two
columns bound the base-two logarithms of the two sides of the
second Hall test, evaluated using \(d_0\).
\[
\begin{array}{c|r r r|c c|c|r r}
 k&m&s&r&e&\Gamma&d_0&\text{left below}&\text{right above}\\\hline
14&4&4&25&1/288&140/81&0.028&109&110\\
15&5&3&26&1/128&5/3&0.069&116&118\\
16&6&1&27&1/288&140/81&0.043&123&123.8
\end{array}
\]
The total cost is \(128m+rN(s)\), as claimed.
