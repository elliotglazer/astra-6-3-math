# Restrictions on the start of a two-guess run

Let \(M(w+j)=n+j\) for \(0\le j\le r\), \(r\ge1\). Put
\[
 d=n-2w-r,\quad e=4w-n,\quad c=d+e=2w-r,\quad P=2c+3.
\]
The known endpoint bounds give \(d\ge2\), \(e\ge0\). We prove
\[
 \boxed{\quad w\ge(16/15-o(1))r,\qquad w(4w-n+4)\ge r^2/64.\quad}
\]
The first is uniform in the model as \(r\to\infty\). The second
holds at every length. In the regime \(e=4w-n=o(r)\) a stronger
asymptotic inequality is
\[
          \boxed{\quad w(e+1)\ge (1-o(1))r^2/4.\quad}
\]
In particular, a run starting at \(n=4w\) requires
\(w\ge(1-o(1))r^2/4\). None of these gives an absolute bound on
lengths.

## Preserving a whole controller strategy

The argument here stands alone. It strengthens the simpler
bad-component proof in the next section. Let \(G(j)\) denote
the best deterministic guarantee on \(j\) seats. In particular
\(\lfloor j/4\rfloor\le G(j)\le j/2\).

### A transfer inequality

Suppose a team of size \(b\) has a strategy scoring \((b-d)/2\).
Consider a sequence of such instances, possibly in different models,
with \(k\to\infty\), \(b=O(k)\), \(k+p\le b\), and \(0\le s\le p\).
For \(p>0\),
\[
 G(k+p)\ \ge\ G(p-s)+
   \min\left\{\frac{k}{2},\
               G(k)+\frac{s(p-d)}{2p}\right\}-o(k).              \tag{1}
\]
The significant term is \(G(k)\). The \(k\) controllers keep a full
strategy of their own except on a selected collection of lines.

Use \(p\) ordinary seats. Freezing \(b-p\) seats to constant stacks
produces \(M=2^{b-p}\) restrictions. For fixed ordinary stacks the
individual binary score tables \(A_i(y)\) obey
\(\sum_i\operatorname{av}_y A_i(y)\ge(p-d)/2\), by complementing
the frozen seats. Fix a small constant \(0<\eta<1/10\). Read each
controller's first \(m\) bits as a word in \([q]\), \(q=2^m\),
where \(m\) is a sufficiently large constant chosen below.

At each vertex of \([q]^k\), independently select a uniform
\(s\)-subset of the ordinary seats and give each selected seat an
independent uniform restriction. The remaining \(p-s\) seats use
their own strategy scoring \(G(p-s)\). Everyone in the ordinary team
sees the vertex, and unselected stacks are still used in the
restriction views. Call a vertex bad if the selected score is below
\(s(p-d)/(2p)-\eta k\). For any fixed admissible binary tables
these events are independent over vertices and have probability
at most \(\exp(-c_0 k)\) for some \(c_0>0\). Indeed reveal each
selected index and its restriction in turn. The conditional expectation
changes by at most two, since changing the current index interchanges
at most one other index in a coupled remaining sample. Apply the
bounded-increment martingale inequality. The cases \(s=0\) or a
nonpositive threshold are immediate.

### Controlling vertices with many bad neighbors

Two vertices are neighbors if they differ in exactly one controller
word. Write \(E\) for the bad set, \(D=\lceil\eta k\rceil\), and put
\[
      F=\{v:\ v\text{ has at least }D\text{ neighbors in }E\}.
\]
One may fix the public ordinary choices so that, **for every table**,
\(|F|\le 2^{Ck}\) for some constant \(C\) independent of \(q\).
To see this take an integer \(C_0\) with \(b\le C_0 k\) and
\(L=2^{(C_0+1)k}\). At one vertex the probability of membership
in \(F\) is at most \((kq)^D\exp(-c_0 kD)\le\exp(-c_1 k^2)\)
eventually. For vertices of pairwise graph distance at least three
the tests are independent. There are at most \(2^{pM}\) tables,
and at most \(q^{kL}\) possible lists of \(L\) centers. Hence
\[
        2^{pM}q^{kL}\exp(-c_1 k^2L)<1
\]
eventually. With the resulting choices fewer than \(L\) centers at
pairwise distance at least three suffice to cover \(F\) by balls
of radius two, by maximality. Thus \(|F|\le L(1+kq)^2\) and
\(C=C_0+2\) works for every fixed \(q\).

Start with \(F\) and repeatedly adjoin any vertex having a neighbor
in the current set in each of at least \(D\) different directions.
Call the resulting closure \(C_*\). For every choice of \(D-1\)
coordinates, the projection of the set never changes. Indeed at
an addition at least one of the witnessing directions is outside
the chosen coordinates. By covering all coordinates by
\(\lceil k/(D-1)\rceil\) sets of size \(D-1\), we get
\[
            |C_*|\le 2^{C'k},\qquad C'=C\lceil 2/\eta\rceil
\]
eventually. This argument allows arbitrary mergers during closure.

### Emergency lines

Put \(s_0=\lceil 2^{C'/\eta}\rceil\) and \(m=2^{s_0}+1\).
These choices are legitimate since the constants \(C,C'\) did
not depend on \(q\). Assign each vertex of \(C_*\) to
\(\lfloor(1-\eta)k\rfloor\) incident coordinate lines, with at
most \(s_0\) assigned vertices on any line. Here is a direct
verification. For each nonempty \(U\subseteq C_*\), summing
conditional entropies of each coordinate given the others under
the uniform law on \(U\) gives
\[
        \sum_{\text{occupied lines}} l\log_2 l
                   \le |U|\log_2|U|\le C'k|U| ,
\]
where \(l\) is the number of points of \(U\) on a line.
Consequently \(\sum_{\text{lines}}\min(s_0,l)\ge(1-\eta)k|U|\).
These are exactly the flow cuts with the given source capacities
at vertices, unit vertex-line capacities, and sink capacity \(s_0\)
at each line.

Every vertex outside \(C_*\) is incident to fewer than \(D\)
directions leading to \(C_*\), and has fewer than \(D\) neighbors
in \(E\). Therefore each \(v\in E\setminus C_*\) has at least
\(k-2D\) lines meeting \(E\cup C_*\) only at \(v\). Assign all
these lines to \(v\). No assignments conflict. Every vertex
outside \(E\cup C_*\) is on fewer than \(2D\) lines touching
that union.

On lines not touching the union the corresponding controller keeps
its ordinary strategy for \(G(k)\), using the actual full stacks
of the other controllers. On each line touching the union choose
two positions among the first \(m\) with equal columns on the
assigned words. Such positions exist since there are at most
\(s_0\) assigned words. Predict a common fair bit on both positions
with independent bits across lines. At each vertex of the union,
at least \(k-2D\) independent fair-bit predictions have the
correct parity. The probability of fewer than \(k/2-3\eta k\)
successes on its assigned lines is exponentially small in \(k\).
The dependency degree of these events is at most \(k(q-1)\).
The symmetric local lemma supplies a simultaneous choice. Use fixed
orders throughout, so all controllers, who see the ordinary stacks,
compute the same plan. Each controller can identify its line from
the other words alone.

Inside the union the controllers score at least \(k/2-3\eta k\).
Outside, they lose at most \(2D\) relative to \(G(k)\) and the
ordinary selected score is at least its required mean minus
\(\eta k\). This proves (1) by letting \(\eta\) tend to zero.

### The numerical consequence

Consider a sequence of runs of lengths tending to infinity with
\(w/r\to u<\infty\), passing to a subsequence on which
\(d/r\to z\) and \(e/r\to v\). Thus \(v=2u-1-z\).
In (1) the original team has \(b=n+r\) and deficit \(d\).
All team sizes in the calculation below are given in units of \(r\),
with integer rounding absorbed in \(o(r)\). Changing a size by
\(o(r)\) changes its guarantee by at most \(o(r)\) by deletion.
Write \(\mathcal D(K)\) for the limit of
\((\lfloor Kr\rfloor-2G(\lfloor Kr\rfloor))/r\), extracting a
further subsequence for the one value \(K\) used below.

First \(u\ge1\). Otherwise choose \(2u<k_0<2\) and use all
ordinary seats for restrictions in (1) with controller size \(k_0\).
The new team has size \(n-1\), so its normalized guarantee must
be at most \(u\). But (1) and \(G(k)\ge\lfloor k/4\rfloor\)
give the lower bound
\(\min(k_0/2,u+1/2-k_0/4)>u\).

Suppose now \(1\le u\le16/15\). Put \(K=15/8\),
\(a_0=2u+1-K\), \(P=4u-v-K=a_0+z\).
Use \(K\) controllers, \(P\) ordinary seats and a selected
ordinary size \(y<K-v\) in (1) on the \(n-1\) team.
Here \(0<K-v<P\), since \(K<2u\). The baseline on the
unselected seats supplies at least \((P-y)/4\), which together
with \(K/2\) exceeds \(u\). Hence the other branch in (1) must
not exceed \(u\), even after taking \(y\) up to \(K-v\).
Rearranging gives
\[
       \mathcal D(K)\ge \frac{(K-v)(P-z)}P
                    =\frac{a_0(2-a_0+z)}{a_0+z}.                \tag{2}
\]

For an upper bound use (1) again, this time on the team of size
\(K\). Choose \(x\) controllers and \(p'=K-x\) ordinary seats.
Whenever \(0<x\le2(p'-z)\), select ordinary size
\(y'=xp'/(2(p'-z))\). With the fair baselines for controllers
and unselected seats the two branches are equal. This gives
\[
       \mathcal D(K)\le \frac K2-
                       \frac{x(p'-2z)}{4(p'-z)}.                \tag{3}
\]
For \(x=0\) take the baseline bound \(K/2\).

The following rational intervals cover \(0\le z\le17/15\).
Each indicated \(x\) is legal and makes the right side of (2)
strictly larger than that of (3).

| interval of \(z\) | \(x\) |
|---|---|
| \([0,1/4]\) | \(1\) |
| \([1/4,1/2]\) | \(5/8\) |
| \([1/2,3/5]\) | \(7/16\) |
| \([3/5,4/5]\) | \(5/16\) |
| \([4/5,17/15]\) | \(0\) |

For an exact check, the difference is concave separately in
\(z\) and \(a_0\). Indeed the first term is
\(a_0-2a_0(a_0-1)/(a_0+z)\) for fixed \(a_0>1\), and
\(2+2z-a_0-2z(1+z)/(a_0+z)\) for fixed \(z\). The second term
is convex in \(z\). At both ends of each interval and at
\(a_0=9/8,151/120\), direct substitution gives a difference
greater than \(1/3000\). This contradicts (2)--(3).
Thus even a limiting ratio \(u=16/15\) is excluded.

### How close the upper endpoint can be to half

In the limiting notation above one also has
\[
             z>0,\qquad 4uz\ge 1+z+2z^2 .                       \tag{4}
\]
After taking a subsequence, the limiting deficit \(\mathcal D(x)\)
exists for every \(x\) from zero to \(2u+1+z\). Indeed take a
diagonal subsequence on rational arguments and use the uniform
Lipschitz bound from deletion, since \(j-2G(j)\) changes by one in
absolute value per step. At the endpoints use the actual integer
team sizes or approximating sequences. Taking all ordinary seats
active in (1) gives, for \(0<y<x\),
\[
         \mathcal D(x)\le\max\{x-y,\ z+\mathcal D(y)\}.
\]
If \(\mathcal D(x)\ge t>0\), necessarily \(x\ge2t\) by the
four-seat baseline. Taking \(y\) down to \(x-t\) from above
therefore gives \(\mathcal D(x-t)\ge t-z\).

Begin at \(\mathcal D(2u+1+z)=1+z\) and iterate. For every
integer \(j\ge1\) with \((j-1)z<1\) this gives
\[
 \mathcal D\left(2u-(j-1)+\tfrac12(j-1)(j-2)z\right)
               \ge1-(j-1)z .
\]
The four-seat baseline then requires
\[
         2u\ge j+1-\tfrac12(j-1)(j+2)z .
\]
In particular \(z=0\) is impossible. For \(0<z\le1\), put
\(j=\lfloor1/z\rfloor\) and \(\theta=1/z-j\). Substitution yields
\(4uz\ge1+z+(2+\theta-\theta^2)z^2\). For \(z>1\), use
\(2u\ge z+1\), which follows from \(v\ge0\). This proves (4).

## The asymptotic bound by independent choices and local corrections

Fix \(0<\varepsilon<1/2\) and suppose that \(w\le(1-\varepsilon)r\)
with \(r\) sufficiently large in terms of \(\varepsilon\). Set
\[
 t=r+1,\quad k=\lfloor(2-\varepsilon)r\rfloor,\quad
 p=n-1-k,\quad \beta=\varepsilon/128 .
\]
Thus \(0<p<4k\) and \(t\le k\). Use \(p\) ordinary players and
\(k\) controllers. Freeze \(k+t\) seats of the original strategy
scoring \(w+r\) to constant binary stacks in all \(M=2^{k+t}\)
possible ways. For an ordinary deal \(x\), the first \(p\) seats
give binary score tables \(A_i(y)\), \(y\in[M]\). As every
frozen seat misses at least once in each pair obtained by changing
just its own constant bit,
\[
 \sum_{i=1}^p\operatorname{av}_y A_i(y)
 \ge w+(r-k-1)/2\ge w-k/4+8\beta k .
\]
Also \(k/2\ge w+8\beta k\).

Choose constants \(s=\lceil 2^{3/\beta}\rceil\) and \(m\) so large
that \(\lfloor m/2^s\rfloor\ge1+1/(4\beta)\). Read each
controller's first \(m\) bits as a word in an alphabet of size
\(q=2^m\). Give \([q]^k\) the graph joining distinct vertices
differing in only one word. For each vertex \(v\) and ordinary
seat \(i\), choose an independent uniform restriction
\(Y_i(v)\in[M]\). A vertex is bad for the given tables if
\[
        \sum_i A_i(Y_i(v))<w-k/4+4\beta k .
\]
One can fix all the choices so that, simultaneously for all
binary tables with the displayed mean guarantee, every bad
component has fewer than \(L=2^{3k}\) vertices.

Indeed, for fixed tables the badness events are independent and
each has probability at most \(\exp(-8\beta^2 k)\) by Hoeffding.
A component of size at least \(L\) contains a connected subset of
size \(L\). There are at most \(q^k(kq)^{2L}\) such subsets by
walking around a spanning tree from a root. There are at most
\(2^{pM}\) tables. The union bound is therefore at most
\[
       2^{pM}q^k(kq)^{2L}\exp(-8\beta^2 kL)<1
\]
eventually, since \(M\le2^{2k}\) and \(q\) is fixed.

Each ordinary seat reads all controller words and plays its own
restriction \(Y_i(v)\). The seats need not play the same restriction.
Controllers see the entire ordinary deal and compute the tables,
the bad vertices and the following common instructions.

Assign every bad vertex to \(\lfloor(1-\beta)k\rfloor\) of its
incident coordinate lines, with at most \(s\) assigned vertices
on any line. For a subset \(U\) of one bad component, take a
uniform vertex of \(U\). Summing the conditional entropies of
each coordinate given the others gives
\[
       \sum_{\text{occupied lines}} l\log_2 l
         \le |U|\log_2 |U|\le 3k|U|,
\]
where \(l\) denotes the number of vertices of \(U\) on the line.
It follows that
\[
   \sum_{\text{lines}}\min(s,l)
        \ge k|U|-\sum_{l>s}l\ge (1-\beta)k|U|.
\]
The same holds for arbitrary subsets of bad vertices since
different components share no line. These are the cut inequalities
for the assignment. Give each vertex the required source capacity,
each incident vertex-line edge capacity one, and each line sink
capacity \(s\). Integral flow gives the claim.

For each line there are at least \(\lfloor m/2^s\rfloor\) positions
whose columns across the assigned words coincide. Independently
for each line, choose two distinct positions uniformly from such
a set, and predict the same fair bit at both. An assigned word
scores with probability \(1/2\). Any other word scores with
probability at least \(1/4-\beta\), by counting equal pairs of
bits in the chosen set. Thus at a bad vertex the mean score from
controllers alone is at least \(\lfloor(1-\beta)k\rfloor/2\),
which is at least \(w+\beta k\) eventually. At a good vertex the
combined mean score is at least \(w+3\beta k\).

At each vertex the \(k\) line choices are independent. The event
of scoring below \(w\) has probability at most \(\exp(-2\beta^2 k)\)
and depends on no events outside the neighbors in the word graph.
The symmetric Lovász local lemma applies since the degree is
\(k(q-1)\) and \(q\) is fixed. Hence there are line choices
succeeding everywhere. Controllers choose the first common successful
plan under fixed finite orders and use the line specified by the
other controllers' words. This contradicts \(G(n-1)<w\).

## Dependence on the distance from \(n=4w\)

Consider any sequence of runs with \(r\to\infty\) and finite limits
\(w/r\to u,\ e/r\to v\). Then \(u\ge1\), \(v>0\), and
\[
         \boxed{\quad u\ge 1+\frac{(2-3v)^2}{16v}
                        \qquad(0<v<2/3).\quad}                  \tag{H}
\]
Indeed, for \(0\le v<2/3\), put \(x=1+3v/2\) and take
\(k=\lfloor xr\rfloor\). Use \(p=n-1-k\) ordinary seats. At
each vertex select a fresh uniform subset of \(s=\lfloor yr\rfloor\)
ordinary seats for some constant \(0<y<x-v\). The selected seats use
independent uniform restrictions. All other ordinary seats play in
disjoint four-person teams, earning at least \(f=\lfloor(p-s)/4\rfloor\).
Since \(x<2\le2u\), we have \(y<x-v<4u-v-x=\lim p/r\).

Write \(W=w-f\), so \(W/r\to(x+y+v)/4<x/2\). The mean selected
score at each vertex is at least
\[
       \frac{s}{p}\big(w+(r-k-1)/2\big).
\]
If
\[
                 y(2-x+v)>v(4u-v-x),                            \tag{I}
\]
this exceeds \(W-k/4\) by a positive constant times \(k\).
The preceding bad-component argument applies with target \(W\)
and a sufficiently small fixed \(\beta>0\). Here independence
across vertices holds by construction, and the lower tail for
the selected score is still exponentially small in \(k\). For
example, reveal one selected index and its restriction at a time.
In the conditional expectation of the total, a change of this
outcome costs at most one from its own score and at most one
from the mean sum of all remaining selections. The latter follows
by interchanging the two possible indices in the unexposed
sample. The bounded-increment martingale inequality suffices.
The count \(2^{pM}\) stays the same, as all actually used scores
are entries of the same binary tables. Also \(M=2^{k+t}\le
2^{2k+1}\), including when \(v=0\).

Consequently (I) must fail for all \(y<x-v\). On taking \(y\)
up to \(x-v\) this gives
\[
      0\ge (x-v)(2-x+v)-v(4u-v-x)
              =1+v+\tfrac94v^2-4uv.
\]
This excludes \(v=0\) and proves (H).

## Asymptotic quadratic restriction for \(e=o(r)\)

Suppose along a sequence of runs \(k=r\to\infty\) that
\(e=o(k)\) and \(4w(e+1)\le(1-\gamma)k^2\) for a fixed
\(0<\gamma<1/2\). We combine two kinds of controllers. A small
group uses exactly its first two bits to absorb moderate variations
of the ordinary score. Other controllers act in blocks, correcting
the exceptional deals.

### A test on the cube of four words

Fix \(\delta=1/1024\) and \(a=\gamma/64\).
Let \(h\to\infty\), \(N=4^h\), and consider real tables \(Z,T\)
on \([4]^h\) bounded in absolute value by \(\delta h\). For any
nonempty \(U\), write \(l=|U|\) and
\(H=\sum_i(4|\pi_{-i}U|-l)\). For \(H\le8\delta h l\)
let \(z_U\) be the Walsh projection of \(1_U\) onto degrees at
most \(\lfloor h/4\rfloor\), counting nonconstant word coordinates.
Use \(F_U=\min(1,2z_U^2)\). Say a table \(B\) passes the test if
\[
       \sum_\alpha F_U(\alpha)B(\alpha)\ge -a l/2
                 \quad\text{for all these }U.
\]
Two useful facts follow.

1. If \(Z-4a\) and \(T+a\) pass, then
   \[
                 \sum_U(Z+T)\ge-H/4 \quad\text{for all }U.
   \]
   For \(H>8\delta h l\) the bounds on \(Z,T\) suffice. Otherwise
   \(\sum F_U(Z+T-a)\ge-a l\).
   As in (D) below, \(\|1_U-z_U\|_2^2\le3H/h\) in the
   unnormalized sum norm. The pointwise bound
   \(|1_U-F_U|\le 2(1_U-z_U)^2\) follows by completing the
   square. Therefore the error in replacing \(F_U\) by \(1_U\)
   is at most \(18\delta H<H/4\) when \(H>0\), and zero for
   \(H=0\). This proves the assertion.

2. If the entries of \(B\) are independent, of nonnegative means
   and bounded in absolute value by \(2\delta h\), then the test
   fails with probability at most \(\exp(-2^h)\) eventually.
   Indeed \(l\ge N2^{-h/4}\) by the conditional-entropy calculation
   (C) below with \(8\delta h\) in place of \(P\). The number of
   possible projections is at most \((2N+1)^J\), where
   \(J\le 3^{h/4}2^h\le N2^{-h/2}\), and \(l\) is determined
   by the constant coefficient. Since \(\sum F_U^2\le 2l\),
   the failure probability per projection is at most
   \(\exp(-c l/h^2)\) by Hoeffding for a constant \(c>0\).
   The union bound proves the claim.

### The allocation

Let \(p=n-1-k,\ t=k+1,\ M=2^{k+t}\). Choose \(s\le(1-\gamma/4)k\)
as large as possible with \(s\equiv p\pmod4\). Here \(s<p\)
eventually since \(n\ge 2w+r+2\) and \(2w\ge r+2\).
As in the proof of (H), sample \(s\) ordinary seats and use
independent restrictions on them. The rest of the ordinary
players give a baseline \(f=(p-s)/4\). Put
\[
            W=w-f=(k+s+e+1)/4,\qquad
            \mu=W-k/4=(s+e+1)/4 .
\]
For every admissible set of ordinary binary score tables, the
random selected score \(X\) has
\[
 4(\mathbb E X-\mu)
 \ge \frac{s(k+e-1)}p-(e+1)
 \ge\left(\frac{1-\gamma/4+o(1)}{1-\gamma}-1\right)(e+1)
 \ge \gamma/2 .
\]
Here admissible means only that the sum of the row means is at
least \(w-1/2\), which follows by complementing the frozen seats.
As before, \(\Pr(|X-\mathbb E X|>c_0 k)\le
2\exp(-c_1 k)\) for every fixed \(c_0>0\), for some \(c_1>0\).

Choose a fixed multiple \(B\) of four large enough for the
inequalities below. Take \(h/k\to\gamma/32\) with \(K=k-h=B b\)
divisible by \(B\). The \(h\) four-word controllers have a vector
\(\alpha\in[4]^h\). The other \(K\) controllers are in \(b\)
blocks of \(B\) players. We require \(2b\le\delta h\), possible
by the choice of \(B\). With \(\beta=\gamma/256\), eventually
\[
              (1-\beta)K/2-B/2\ge W .
\]
Indeed \((K/2-W)/k\to3\gamma/64\).

Fix \(R=\lceil 2^{6B/\beta}\rceil\) and
\[
       m_0=1+\lceil k^{2/B}\rceil,\qquad
       m=2^{BR}m_0,\qquad q=2^{Bm}.
\]
Read the first \(m\) bits of all \(B\) members of each block
as a single word from \([q]\). Thus the block vector is
\(v\in[q]^b\). Note that \(\log q=O(k^{2/B})=o(k)\). Make
the ordinary random choices independently at every \((v,\alpha)\),
writing \(X(v,\alpha)\) for the selected score. All these choices
will be fixed publicly.

### A common choice for the ordinary seats

For fixed ordinary score tables define
\[
 Z(v,\alpha)=\max\{-\delta h,\min\{\delta h,X(v,\alpha)-\mu\}\}.
\]
Its mean is at least \(4a\) eventually. Indeed
\(\mathbb E X-\mu\ge8a\). Replacing \(X-\mu\) by the smaller
variable \(8a+X-\mathbb E X\), the upper truncation loses
at most \(O(k)\exp(-\Omega(k))\) in expectation, and the lower
truncation cannot hurt.

Call \(v\) exceptional if \(Z(v,\cdot)-4a\) fails the four-word
test. For each fixed \(\alpha\), put \(v\) in the bad set if it
is exceptional or \(X(v,\alpha)<\mu-\delta h\). For each fixed
table and \(\alpha\), these events are independent over \(v\)
and have probability at most \(\exp(-c_2 k)\) eventually. We can
fix the ordinary choices so every bad component in \([q]^b\) has
size less than \(L=2^{3k}\) for every table and every \(\alpha\).
The same connected-set count gives failure probability at most
\[
          2^{pM}4^h q^b(bq)^{2L}\exp(-c_2 kL)<1
\]
eventually, since \(p\le k^2,\ M=2^{2k+1}\), and
\(\log(bq)=o(k)\).

At each fixed \(\alpha\), assign each bad vertex to
\(\lfloor(1-\beta)b\rfloor\) incident lines in the block cube,
with at most \(R\) assigned words per line. The previous
conditional-entropy and flow argument applies verbatim with
\(\log_2 L=3k\le6B b\). Every member of a block knows the
line specified by the other blocks and knows \(\alpha\).

### A block lottery with a small mean loss

For each such line choose \(m_0\) positions whose columns on the
at most \(BR\) binary strings in the assigned block words
coincide. Call a member special if on these positions their own
stack is constant. On an assigned block word everyone is special.
We need a finite lottery with the following properties.

* If everyone is special, the block scores \(B/2\) exactly.
* Otherwise its score differs from \(B/4\) by at most two, and
  its expectation is at least \(B/4-B/(4(m_0-1)^B)\).

Start from the ordinary four-word modular strategy repeated in
teams of four, with a uniform common translation of the target
words. The baseline is exactly \(B/4\) and each member has
individual mean \(1/4\). Use fresh random choices for changes.

At a member seeing \(j=0\) nonspecial peers, change to predicting
a common bit on two uniform distinct positions of the selected
set. The bit is the parity of the other members' constant bits
plus a public seat bit and a shared fair bit, modulo two.
Balance the public bits in the block. This scores \(B/2\)
exactly when everyone is special. Otherwise at most one member
changes by this rule.

For \(0\le j\le B-1\), set
\[
           a_j=\left(\binom{B-1}j(m_0-1)^j\right)^{-1}.
\]
Choose one uniformly designated member. For \(j\ge1\) only
this member may change, with conditional probability \(B a_j\),
valid for all large \(k\). The new prediction is again a fair
common bit at a uniform pair of positions. Thus each member
seeing \(j\) nonspecial peers changes with probability \(a_j\),
including \(j=0\) by the first rule. With at least one nonspecial
member there are at most two changes.

If there are \(l\) nonspecial members, each such member loses
in mean at most \(a_{l-1}/(4(m_0-1))\) from baseline, by counting
equal pairs. Every special member gains \(a_l/4\). For
\(1\le l<B\) these bounds cancel because
\((B-l)a_l=l a_{l-1}/(m_0-1)\). For \(l=B\) the total possible
mean loss is \(B/(4(m_0-1)^B)\), as required.

### Simultaneous implementation

Fix actual ordinary stacks, known to all controllers. For
every \(\alpha\) and every block line choose an independent
outcome of its block lottery. At a bad \((v,\alpha)\) the
assigned blocks alone score at least
\(\lfloor(1-\beta)b\rfloor B/2\ge W\) deterministically.

Define \(T(v,\alpha)=0\) at bad pairs. Elsewhere add the actual
block scores minus \(B/4\) over blocks that are not entirely
special. The omitted blocks only give positive bonuses. We
have \(|T|\le2b\le\delta h\) and
\(\mathbb E T\ge-K/(4(m_0-1)^B)\ge-a\) eventually. For each
fixed \(v\), the entries over \(\alpha\) are independent.
Thus some choice of the block lotteries makes \(T(v,\cdot)+a\)
pass the test for every \(v\), since \(q^b\exp(-2^h)<1\)
eventually. All choices can be made in fixed finite orders
after the ordinary score tables are known.

If \(v\) is exceptional every \(\alpha\) is already covered.
Otherwise the selected ordinary score plus the block scores
is at least
\[
       W-h/4+Z(v,\alpha)+T(v,\alpha).
\]
At a nonbad pair this is because the lower truncation is
inactive. At a bad pair \(T=0\), and the blocks alone give
\(W\). Therefore the remaining nonnegative integer demand,
capped below by zero, is at most \(h/4-Z-T\), which is
positive. Since the two tests pass, the first fact on the
four-word cube gives every Hall cut. Match the remaining
demand to coordinate lines as in (B) below.

All four-word controllers see \(v\), the ordinary stacks and
the entire plan. Each can reconstruct the demand at every
hypothetical \(\alpha\), and knows its own line. Each block
member sees the ordinary stacks, the actual \(\alpha\), the
other block words and every peer within its own block. Those
are all the inputs needed to execute the fixed block plan.
All ordinary seats see \((v,\alpha)\) and use their prescribed
roles, with no dependence on the lottery outcomes. The total
is at least \(f+W=w\) on \(n-1\) seats, a contradiction.

## A fully explicit bound using a shared restriction

As an intermediate result, useful also for comparison at finite
parameters, one has
\[
 \boxed{\quad 2r-3< 6P+3\log_2 P+3.\quad}                         \tag{A}
\]
In particular
\[
       w>\frac{7r}{12}-1-\frac18\log_2(r/3+3).
\]
For the last implication, either \(c\ge r/6\) or substitute
\(2c+3<r/3+3\) in \(r<6c+12+\frac32\log_2(2c+3)\).
The argument establishes a stricter asymptotic slope than the direct
endpoint comparison. It does not give an absolute bound on lengths.

### Controllers and the ordinary players

Suppose to the contrary that \(k=2r-3\ge K=6P+3\log_2 P+3\).
Use \(a=n-1\) players, including \(k\) controllers and
\(p=a-k=2d+e+2=P-e-1\) ordinary players. We have
\[
   w=(k+P)/4>p,\qquad t=r+1=(k+5)/2.
\]
Use the original winning strategy on \(a+t=n+r\) seats. Freeze
the last \(k+t\) stacks to constant binary stacks in all
\(M=2^{k+t}\) possible ways. At a fixed ordinary deal \(x\) let
\(A_x(y)\in\{0,\ldots,p\}\) be the score of the first \(p\) players
on restriction \(y\). Changing one frozen bit makes the corresponding
seat miss at one of the two endpoints. Consequently
\[
   M^{-1}\sum_y A_x(y)\ge w+t-1-(k+t)/2
           =\mu=(p-d)/2=(P+1)/4.
\]

Read each controller's first two bits as one of four words. We claim
that a single public map \(Y:[4]^k\to[M]\) can be chosen so that for
*every* table \(A:[M]\to\{0,\ldots,p\}\) of mean at least \(\mu\)
and every \(U\subseteq[4]^k\),
\[
         \sum_{v\in U}\bigl(w-A(Y(v))\bigr)
                          \le\sum_{i=1}^k|\pi_{-i}U|,            \tag{B}
\]
where \(\pi_{-i}\) forgets the \(i\)th word.

This suffices. Ordinary players use restriction \(Y(v)\), where
\(v\) is the actual vector of controller words. Controllers see \(x\)
and compute \(A_x\). Give each \(v\) exactly \(w-A_x(Y(v))\)
demand copies. Match those copies to distinct incident coordinate
lines in the word cube. Condition (B) is precisely Hall's condition.
Each controller knows the line on which its word is missing and
announces the word at the matched vertex, arbitrarily for unused
lines. A fixed ordering makes the matchings agree. This guarantees
\(w\) points at \(a=n-1\), a contradiction.

### The possible bad subsets

Put \(N=4^k\), \(q=|U|\), and
\[
       H=\sum_{i=1}^k\bigl(4|\pi_{-i}U|-q\bigr).
\]
Only sets with \(q>0,\ H<Pq\) need checking, since otherwise the
right side of (B) is at least \(wq\). For these sets,
\[
           q\ge Q=N(3/4)^{3P}.                                  \tag{C}
\]
Indeed, for a uniform point of \(U\), the conditional entropy of
coordinate \(i\) given all other coordinates is the mean of
\(\log l\) on its occupied lines of size \(l\), weighted by \(l/q\).
Their sum is at most \(\log q\) by the chain rule and conditioning.
Consequently
\[
  q\log(N/q)\le\sum_{\text{occupied lines}} l\log(4/l)
        \le 3\log(4/3)\sum_{\text{occupied lines}}(4-l)
        = 3\log(4/3)H,
\]
using the four possible sizes. This proves (C).

Use the Walsh basis of the word cube identified with
\((\mathbb F_2^2)^k\). Degree counts how many word coordinates are
nonconstant. Let \(z\) be the Fourier projection of the indicator
\(u=1_U\) onto degrees at most \(L=3p-1\). Use the unnormalized
sum norm \(\|g\|_2^2=\sum_v |g(v)|^2\). If \(E_i\) averages a
function on each \(i\)-line, orthogonality gives
\[
  3p\|u-z\|_2^2
     \le \sum_i\|u-E_i u\|_2^2
     =\sum_{\text{occupied lines}}\frac{l(4-l)}4
     \le 3H/4.                                                    \tag{D}
\]
Every Walsh coefficient of \(u\) is a multiple of \(1/N\) in
\([-1,1]\). Therefore there are at most \((2N+1)^J\) possible
projections, where
\[
    J=\sum_{j\le L}\binom{k}{j}3^j\le 3^{3P-4}2^k.               \tag{E}
\]

### A one-sided approximation and the random map

Choose \(Y(v)\) independently and uniformly. Fix \(A\) and put
\(B(v)=A(Y(v))-\mu\), so \(\mathbb E B(v)\ge0\) and
\(-\mu\le B(v)\le p-\mu\). Use the weights
\[
                F(v)=\min\{1,pz(v)^2/(p-\mu)\}.
\]
For every \(v\),
\[
             B(v)(u(v)-F(v))\ge -p(u(v)-z(v))^2.                \tag{F}
\]
For \(u=0\) this follows immediately from the definition. For \(u=1\)
it follows from \(\mu(1-F)\le p(1-z)^2\), which holds because
\[
          z^2/(p-\mu)+(1-z)^2/\mu\ge 1/p .
\]
This one-sided choice is needed to charge the entire approximation
error to the projection slack in (B). Indeed (D) and (F) show that
\(\sum_v B(v)F(v)\ge-q/4\) suffices for (B), since
\[
       \sum_{v\in U} A(Y(v))\ge
          \mu q-q/4-H/4=(Pq-H)/4.
\]

Also \(\mu\le p/2\), so \(\sum F^2\le\sum F\le2\sum z^2\le2q\).
Hoeffding's inequality bounds the probability of
\(\sum B F<-q/4\) by \(\exp(-q/(16p^2))\). This test is identical
for all \(U\) giving a fixed \(z\), since the constant coefficient
of \(z\) is \(q/N\). There are at most \((p+1)^M\) candidate
tables and at most \((2N+1)^J\) projections. Thus it suffices that
\[
          16p^2\big(M\log(p+1)+J\log(2N+1)\big)/Q<1,             \tag{G}
\]
with unmarked logarithms natural.

For the first term of (G), use \(M/N=2^{-(k-5)/2}\), \(p\le P\),
\(k\ge K\), and \(\log(P+1)\le\sqrt P\). It is at most
\[
                32P(8/27)^P<1/2\qquad(P\ge7).
\]
For the second use (E), \(\log(2N+1)\le2k\), and
\(K\le8P\) for \(P\ge7\). The bound is
\[
  (32/81)P^2 k\,2^{6P-k}
       \le (32/81)P^2 K\,2^{6P-K}\le32/81.
\]
This proves (G), hence (A).

## A quadratic restriction when the first threshold is close to four times the target

In fact \(w(e+4)\ge r^2/64\). Suppose otherwise. Since \(w\ge r/2\)
we have \(e+4<r/32\), so \(r>128\). Set
\[
 k=\lfloor3r/2\rfloor,\quad p=n-1-k,\quad
 s=\lfloor k/8\rfloor,\quad t=r+1,\quad M=2^{k+t}.
\]
Then \(k\ge193,\ p>s,\ s\ge r/6\). Use the \(k\) controllers
with four words each as in (B). At each controller vertex \(v\)
choose independently both a uniform \(s\)-subset of the \(p\)
ordinary seats and a uniform restriction of the last \(k+t\)
seats of the original strategy to constant stacks. The chosen
ordinary seats use their part of this restriction. All remaining
ordinary seats use disjoint four-player teams to score at least
\(f=\lfloor(p-s)/4\rfloor\). They see the full controller word
and know this partition. Every ordinary seat's actual stack is
still used in the views for the restriction.

The target after this baseline is \(W=w-f\). For \(P'=4W-k\)
we get \(s+e+1\le P'\le s+e+4\le 3k/20\) and \(W>s\).
At each ordinary deal the \(pM\) binary entries of the survivor
score tables determine the random sum \(X(v)\) of the chosen
ordinary scores. This sum belongs to \([0,s]\) and
\[
 4\mathbb E X(v)
   \ge \frac{s}{p}\big(4w+2r-2k-2\big)
   =s+\frac{s}{p}(2r-k+e-1)\ge P'+1 .
\]
Indeed \(2r-k+e-1\ge15r/32\), \(p\le4w\), and
\[
   \frac{s}{p}(2r-k+e-1)\ge\frac{5r^2}{256w}
                   >\frac54(e+4)\ge e+5 .
\]

Use the proof of (B)--(G) with \(W,P',s,X(v)\) replacing
\(w,P,p,A(Y(v))\), and use \(\mu=(P'+1)/4\le s/2\).
Independence across vertices is unchanged. The number of tables
is now at most \(2^{pM}\), so the sufficient inequality becomes
\[
  16s^2\big(pM\log 2+J\log(2N+1)\big)/Q<1,
 \qquad N=4^k,\quad Q=N(3/4)^{3P'},\quad J\le3^{3s}2^k .
\]
Here \(Q/N\ge2^{-5P'/4}\ge2^{-3k/16}\), while
\(M/N=2^{t-k}\le2^{-5k/16}\) and
\(J/N\le2^{5s-k}\le2^{-3k/8}\). Also
\(p<4w<r^2/64\le k^2/64\) and
\(\log(2N+1)\le2k\le k^2/64\).
Thus the left side is at most \(k^4 2^{-k/8}/128<1\)
for \(k\ge193\). The resulting controller strategy scores \(W\)
in addition to the baseline, which is impossible.

## Other local restrictions on deleting several players

Take two guesses on countable binary stacks. Write \(G(a)\) for the
optimal guaranteed score and use \(G(0)=0\). Suppose a run exists, put
\(a=n-1,\ g=w-1,\ t=r+1\), and fix a strategy on \(a+t\) seats
guaranteeing \(g+t\). Thus \(G(a)=g\). All the conclusions below apply
to **every** set \(T\) of \(t\) seats. Call the other seats \(A\).
For their stacks \(x\) and the stacks \(y\) at \(T\) let \(f(x,y)\)
be the number of misses in \(T\). The original seats in \(A\) then
score at least \(g+f(x,y)\).

For any fixed \(x\) the strategy remaining on \(T\) can be held to
\(G(t)\) points. Thus a choice \(y(x)\) making
\(f(x,y(x))\ge h=t-G(t)\) always exists. In particular \(h=3\)
for a two-step run. The issue is what the remaining players would have
to know to use such a choice. The next two necessary conditions apply to
arbitrary choices of the stacks to delete, including choices whose
guarantee varies with \(x\).

### A weighted sensitivity bound

Designate any reserve \(B\subseteq A\), with \(b=|B|\). Suppose
\(y(x)\) is a function of \(x_B\) and one fixed finite label
\(u_i(x_i)\in[q_i]\) at each \(i\in A\setminus B\). No regularity is
assumed on the labeling functions or on this choice. Write \(I(x)\)
for the seats outside \(B\) at which changing just that label can
change \(y(x)\). Restrict the labels to their images. At some \(x\),
\[
  f(x,y(x))\ \le\ b-G(b)
       +\left\lceil\sum_{i\in I(x)}(1-1/q_i)\right\rceil.       \tag{S}
\]

To prove this fix \(x_B\) and use the finite product of the remaining
labels. On any line in direction \(i\) the choice is either constant
or nonconstant. In the former case the corresponding player knows
the chosen tuple. On each nonconstant line select one label to guess.
This can be done so that each vertex \(u\) receives at least
\(\lfloor\sum_{i\in I(u)}1/q_i\rfloor\) correct guesses. In fact send
\(1/q_i\) from each nonconstant \(i\)-line to every incident vertex.
This fractional assignment gives the stated integral demands. Hall's
theorem, or integral flow, meets the demands by choosing one vertex
per line. Use fixed orders to make these decisions agree.

Players in \(B\) run their own strategy guaranteeing \(G(b)\). Every
other seat uses the tuple it knows or the tuple computed with its
guessed label. Relative to the score \(g+f\) of the retained original
players this loses at most \(b-G(b)\) in the reserve, and at most the
ceiling in (S) elsewhere. The strategy must be held to \(g\) somewhere.
This proves (S).

For example, if \(f\ge h\) and the choice reads only one binary
label per retained player, at some input at least \(2h-1\) players
must each be able to change the choice single-handedly. With \(t=3\)
this gives five such players. If only \(b\) retained stacks affect
the deleted players' announcements, fixing those stacks permits a
choice attaining \(h\), so \(b-G(b)\ge t-G(t)\). These assertions
also apply when the *choice of an adverse tuple* is cheaper to compute
than all the deleted announcements.

### Adaptive binary questions without fixed labels

There is also a decision tree variant. At each internal node ask an
arbitrary yes/no question of a single retained stack outside the
reserve. Allow the question and the identity of the player to depend
on \(x_B\) and previous answers. On each root-to-leaf path ask each
player at most once. At any node whose two children question the same
player, assume those two questions coincide. The variant permits
different questions of a player on different parts of the tree.
For \(d(x)\) the length of the actual path and \(y(x)\) the leaf
output, at some \(x\) one has
\[
       f(x,y(x))\le b-G(b)+\lceil d(x)/2\rceil.                \tag{T}
\]

Indeed each player can determine whether reached on the true path
and the transcript before their own question. Guessing that one
answer correctly lets the player compute the true output since that
player is never queried again. At nodes of even depth starting at
zero, group the question with the next question. If both children are
internal and ask distinct players, call the potential child answers
\(v_0,v_1\). The left child guesses \(v_1\) and the right child guesses
\(1-v_0\). Precisely one of these hypothetical child guesses fails.
If both children ask the same question of the same player, the
children guess 0 and 1 respectively, again with one failure. The
parent sees the answers of both possible children, and guesses the
branch on which its child's guess fails. This costs at most one
error per pair. With a single internal child the parent guesses that
branch, and with no internal child anything suffices. This costs
at most one on the corresponding last segment. Simulate at each seat
as in (S) to obtain (T).

Neither condition gives an absolute bound on \(r\). An arbitrary
strategy can have very complicated dependence on all the retained
stacks. They constrain any attempt at an obstruction by selecting
the deleted stacks using small amounts of information.
