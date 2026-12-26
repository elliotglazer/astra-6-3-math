# Direct combinatorial bounds for the four-player question

## A universal lower bound

For every set \(K\) of at least three positions, **three players cannot
guarantee one completely correct announcement of three colors**. Strategies
can be arbitrary functions. The proof below uses ordinary product measure
on clopen sets and on their open or closed hulls. No strategy is assumed
measurable. This also rules out more than three positions by truncation.

### A cut lemma

Let \(X=C\times 2^I\) with \(C\) nonempty, compact, metrizable and
zero-dimensional. To each point assign a nonempty finite graph \(s(x)\)
on a set \(Y\), with no isolated vertices and at least one edge.
Assume the closure of each fiber \(\{x:s(x)=g\}\) has empty interior.
Then there is a single map \(h:Y\to 2\) such that at least one edge
of \(s(x)\) is cut by \(h\) on a dense subset of \(X\).

First, if \(\lambda\) is infinite and a basic nonempty clopen patch
\(B\) is covered by at most \(\lambda\) closed sets \(F_a\), there is
a coordinate set \(J\subseteq I\) of size at most \(\lambda\), including
the finite support of \(B\) in \(I\), such that every fiber of the
projection \(B\to C_B\times 2^{J}\) onto the corresponding patch,
retaining \(C\), is contained in some \(F_a\).

Here are details of the projection assertion. Take an elementary
submodel \(M\prec H(\theta)\) for sufficiently large regular \(\theta\)
with \(|M|=\lambda\), \(\lambda+1\subseteq M\), containing the data
including \(B\), the cover indexed by ordinals below \(\lambda\), and a
countable clopen base of \(C\). Put \(J=I\cap M\). If a fiber for a
fixed \(z\) is contained in no \(F_a\), for each \(a\) find a basic
rectangle meeting this fiber and disjoint from \(F_a\). Its clopen
component in \(C\) and its finite \(J\)-part lie in \(M\). Keeping these
two pieces fixed, consider all finite assignments outside the fixed
finite part that make a rectangle disjoint from \(F_a\); the family is
in \(M\). One assignment has support disjoint from \(J\). If the empty
assignment works nothing is needed. Otherwise the family contains
more than \(\lambda\) assignments with pairwise disjoint supports:
if not, a maximal disjoint subfamily in \(M\) would have support union of
size at most \(\lambda\), hence contained in \(M\), contradicting the
witness outside \(J\). Thus one can successively select assignments
disjoint from \(J\) and from all previously selected supports for the
at most \(\lambda\) indices. Together with \(z\) they give a point in
no \(F_a\), a contradiction.

Now let \(F_g=\overline{\{x:s(x)=g\}}\). Inside any nonempty open set
choose a basic clopen patch \(B\) minimizing the cardinal \(\lambda_B\)
of a subcover by \(F_g\) among its nonempty basic subpatches. This
cardinal is infinite, since finite unions of closed nowhere dense sets
have empty interior. A maximal disjoint collection of such patches has
dense union and is countable by the countable chain condition of \(X\)
(the finite \(\Delta\)-system lemma and a countable base for \(C\)).

On each patch choose a cover of size \(\lambda_B\), project as above,
and for every projected point select a graph whose closed set contains
its entire fiber. In each nonempty projected basic open subset, the
selected graphs together use \(\lambda_B\) vertices. Fewer vertices
would give strictly fewer finite graphs, hence a smaller cover of its
nonempty open inverse image. There are at most \(\lambda_B\) projected
basic open sets.

Meet all the resulting requirements, one for each such open set on
each patch, by assigning different bits to the endpoints of one edge
of one selected graph, using an edge with at least one fresh vertex.
For precision, number requirements on each patch by ordinals below
\(\lambda_B\). Process all finite indices across the countably many
patches by a single dovetail of length at most \(\omega\); then process
indices \(\alpha\ge\omega\) in order, doing countably many at most at
each. For an infinite \(\alpha<\lambda_B\) the earlier assignments have
size at most \(|\alpha|\cdot\aleph_0<\lambda_B\). Finite stages used
only finitely many earlier vertices. Each required fresh vertex thus
exists. Extend arbitrarily to all of \(Y\).

Every original basic open subset of a patch projects onto a nonempty
open set. A witness there has its whole fiber inside \(F_g\) for a
graph \(g\) with a cut edge. Thus the original open set meets \(F_g\),
and therefore meets the actual fiber of \(g\). This proves the lemma.

### A measure variant for one edge

For an arbitrary assignment of an edge \(e(x)\in[Y]^2\) to each
\(x\in2^K\), and \(\varepsilon>0\), there is a finite coloring \(h\)
of \(Y\) such that
\[
 \mu\bigl(\operatorname{int}\{x:h\text{ does not separate }e(x)\}\bigr)
 <\varepsilon.
\]
Here \(\mu\) is regular Haar probability on the compact product.
Write \(R_h\) for the open set in this formula. If the infimum \(a\)
of these measures were positive, choose successive product refinements
\(h_n\) with \(R_{h_n}\) decreasing in measure to \(a\). For each fixed
finite \(h\), \(R_{h_n}\cap R_h=R_{h_n\times h}\) has measure at least
\(a\). Choose clopen \(B_n\subseteq R_{h_n}\) losing in total less than
\(a/2\), and put \(F=\bigcap_n B_n\). Then \(F\) has positive measure
and \(\mu(F\setminus R_h)=0\) for every \(h\). Since \(F\) uses only
countably many coordinates, its measure support is a nonempty product
\(C\times2^I\) as in the cut lemma, with every nonempty relatively
open set of positive measure. On it no single edge fiber can be dense
on a nonempty relatively open set: color the endpoints differently
and use the relative density and openness of \(R_h\). The cut lemma
for single-edge graphs now contradicts that same density and openness.

### The two-player reduction and proof

Restrict one player of a putative three-player strategy to the two
constant stacks. The other two, with stacks \(x,y\in2^K\), each try
their two announcements corresponding to the two possibilities.
One of the resulting four announcements must succeed: the omitted
player makes the same announcement on both deals, and it fails on
at least one. Thus for each \(y\) there is a union \(A_y\) of two
three-bit cylinders in \(x\), and for each \(x\) there is a union
\(D_x\) of two three-bit cylinders in \(y\), with
\[
 x\in A_y\quad\text{or}\quad y\in D_x
\]
for every \(x,y\). Each union has measure at most \(1/4\).

Fix one edge, the first two positions, of each of the two announcements
defining \(D_x\); write them \(e_0(x),e_1(x)\). For a finite coloring
\(h\) of positions, independently choose one fair bit per color and
let \(y\) repeat these bits on their color classes. Set
\[
 r_h(x)=\Pr_y[x\in A_y].
\]
This is continuous in \(x\), being a finite sum of clopen indicators,
and its integral is at most \(1/4\). If \(h\) separates either edge,
the corresponding announcement has probability at most \(1/4\), and
the other has probability at most \(1/2\). Thus \(r_h(x)\ge 1/4\).
If it separates both, then \(r_h(x)\ge 1/2\).

For any fixed \(h\), the closure \(L_h\) of the set where it separates
both has measure zero. Indeed refine \(h\) by the finite coloring from
the measure variant for \(e_0\) with error less than \(\varepsilon\).
For the refinement the continuous function is still at least \(1/2\)
on \(L_h\) and at least \(1/4\) off an open set of measure less than
\(\varepsilon\), by continuity. Integrating yields
\(\mu(L_h)\le\varepsilon\), proving the claim.

Consequently every fiber closure of the graph
\(s(x)=\{e_0(x),e_1(x)\}\) is null, since one can separate both edges
of a fixed graph with a finite coloring. Apply the cut lemma. Its
coloring and every finite refinement give \(r_h\ge1/4\) on a dense
set and therefore everywhere. The integral bound and full support
force \(r_h\equiv1/4\) for every such refinement. But one can refine
at an arbitrary fixed point to separate both its edges, obtaining
\(r_h\ge1/2\) there. This contradiction completes the proof.

This establishes a lower bound only. The four-player problem still
needs a winning instance or a global countermodel.
