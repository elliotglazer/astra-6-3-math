# A common pair of columns for each completed label word

**Main result.** The common-column rule works with unrestricted
repetitions. An elementary construction below gives a fixed additive
loss for arbitrary numbers of missing and repeated labels. A separate
shorter argument uses a vector-balancing theorem.

## The singleton model

There are \(n\) seats in public order. Each is empty or carries one
label with its fixed bit. Let \(s\) be the number of labels occurring
once, \(e\) the number occurring at least twice, and \(U=s+e\).
Write \(S_i\) for the set
of unique occurrences of bit \(i\), \(S=S_0\cup S_1\), and \(F\)
for all other seats.

Each seat chooses \(b,t\) from the other seats only. It is eligible
if in \(F\) or in \(S_b\). The score is the sum over \(b\) of the
smaller of the two eligible counts for \(t=0,1\) at \(b\).

## An elementary rule with a constant loss

For every integer \(k\ge1\), there is a rule with
\[
  \operatorname{score}\ \ge\
  n/2-U/4+\frac{k-1}{4k}e-\frac{7k+6}{2}.
\]
In particular \(k=2\) gives \(n/2-U/4+e/8-10\).

### The two choices

Give a singleton seat weight \(2k\). Give the first two occurrences
of a repeated label weight one each. All remaining occurrences and
empty seats have weight zero. Call the two weight-one positions of a
repeated label its first and second markers. Call the label pure if
it occurs twice and heavy if it occurs at least three times.

In any list of positive total weight cut immediately after the first
seat where the cumulative weight reaches or exceeds half the total.
Count that seat on the left. For a list of weight zero take the
left side empty. Write
\(0,1\) for the left and right sides. At seat \(v\), temporarily fill
the hole with a new singleton and perform this cut. Write \(r_v\)
for the side of the hole. Choose
\[
          b_v=r_v\oplus
          \bigoplus_{\text{distinct visible labels }i}\xi_i.
\]

To choose \(t_v\), retain the temporary cut and the classification
of the visible labels. A label crosses the cut when its first marker
is on the left and its second marker is on the right. Sort the visible
seats in the following order, omitting the hole.

1. Singletons on side \(r_v\), sorted by bit and then by label.
2. The marker on side \(r_v\) of each crossing pure label, sorted by label.
3. For crossing heavy labels, the first marker if \(r_v=0\), or
   **all occurrences after the first** if \(r_v=1\). Sort by label
   and then in seat order.
4. For labels with both markers on side \(r_v\), those two markers,
   sorted by label and then in seat order.
5. Every other visible seat, in seat order.

Let \(I_{-v}\) be the inversion count of this list against the public
order. Use \(t_v=(v+I_{-v})\bmod2\), with one-based indices. The
temporary label needs no bit, since it never occurs in the sorted list.

### Two permutation facts

If, on a set of seats, the lists just used are deletions of the
respective seats from one fixed sorted list, then \(t_v\) equals
the parity of the seat's sorted rank plus a common phase. Indeed if
the full list has inversion count \(I\) and \(v\) has rank \(j\),
the cofactor sign is \((-1)^{v+j}\), giving \(t_v=I+j\bmod2\).
Thus on a consecutive part of such a list the two values alternate.
The same holds after omitting consecutive pairs of ranks.

Also suppose for two seats \(u,v\) their two visible sorted lists
agree up to putting the surviving seat in the same slot, leaving
every other entry unchanged. Then \(t_u,t_v\) are opposite. Indeed
these are the two deletions from a single list with \(u,v\) adjacent.

### The true profile

Write \(M=ks+e\) for half the true weight, and let \(W_i\) be the
weight strictly before seat \(i\). Use \(c_j\) for the position of
the first seat reaching weight \(j\), taking \(c_j=0\) for \(j\le0\)
and \(c_j=n\) for \(j>2M\). The following three cuts will be used.
\[
           c_-=c_{M-k+1},\qquad c=c_M,\qquad c_+=c_{M+k}.
\]
Unless stated otherwise a reference list for a side and cut means
the five sorting steps applied to the full profile at that cut,
using that side in place of \(r_v\).

Put \(p=\bigoplus_{i\text{ present}}\xi_i\). Every \(F\) seat uses
\(b_v=r_v\oplus p\). A singleton is eligible exactly on side \(p\)
of the true cut \(c\). Its provisional cut is unchanged, and its
visible list is its deletion from the corresponding reference list.
Each side has weight at least \(M-(2k-1)\). Subtracting the entire
repeated weight \(2e\), the number of eligible singletons is at least
\[
              \frac{s}{2}-\frac{e}{2k}-\frac{2k-1}{2k}.
\]
Within each bit class on this side the \(t\)'s alternate by the
first permutation fact. For any choices of the successful parities
at \(b=0,1\), the contribution of the singletons is at least
\[
               s/4-e/(4k)-3/2 .
\]

We next count \(F\) seats. Each collection on a single side with
alternating parities contributes at least half its size minus \(1/2\).
Each pair on one side with opposite parities contributes one.

### The pure labels

For a pure label with markers \(u<v\), the provisional list for
either actor promotes both markers to singletons. It gains \(2k-1\)
at each and the half-total increases by \(2k-1\).

If \(u\le c<v\), the provisional cut is still \(c\). On either
side the promoted mate is outside that side and stays in the last
sorting group. Thus the visible list is a deletion from the reference
list for that side at \(c\). The two groups of pure crossing markers
therefore cost at most one point in total relative to half their size.

If \(v\le c\), both actors are on the left in the provisional cut.
If \(W_u\ge M+2k-1\), both are on the right. In either case the
two visible lists place the surviving singleton in the same slot,
giving opposite parities. The only pairs left aside are those with
\[
                      M\le W_u\le M+2k-2.
\]

### The heavy labels

For a heavy label write \(u<v<w\) for the first three occurrences.
When the hole is \(u\) or \(v\), the provisional list gains \(2k-1\)
there and one at \(w\). When it is later, it simply gains \(2k\)
at the hole. In all cases the half-total increases by \(k\).

* If \(v\le c_-\), then both first markers are provisionally left.
  For either deletion the threshold cannot be reached before \(v\),
  and from \(v\) on the cumulative weights in the two computations
  coincide. If \(u>c_+\), both are provisionally right with the
  common cut \(c_+\). In both cases the surviving marker is in the
  same slot in the two visible lists. It is the first marker of the
  remaining label, with the other marker at \(w\). Thus \(u,v\)
  give opposite parities.
* If \(u\le c_-<v\), the actor at \(u\) uses the left side and
  has provisional cut \(c_-\). Indeed from \(u\) up to \(v\) the
  cumulative weight has gained \(2k-1\). The later occurrences
  remain in the last sorting group on the left. The visible list
  is exactly the deletion of \(u\) from the left reference list at
  \(c_-\). All such first markers alternate.
* If \(u\le c_+<v\), every actor after the first uses the right
  side with provisional cut \(c_+\). For a label of multiplicity
  at least four, its surviving occurrences after the first are
  still in sorting group 3. Hence the deletion rule applies to
  these actors in the right reference list at \(c_+\). For a
  label of multiplicity three, either deletion moves the surviving
  right occurrence into the same slot in sorting group 2, so the
  two parities are opposite. Omitting all such consecutive pairs in
  group 3 preserves alternation on the others.

The two crossing calculations concern different actors and cost
at most one point in total. Every heavy first or second marker still
unaccounted for must lie in \((c_-,c_+]\). Its prefix weight is
therefore in \([M-k+1,M+k-1]\).

### Empty seats and later occurrences

Suppose \(v\) has weight zero. The provisional list gains \(2k\)
at \(v\) and nowhere else. If \(W_v\ge M+k\), its side is right
with provisional cut \(c_+\). Those belonging to a label crossing
\(c_+\) were already counted in sorting group 3 above. All others
use deletions from the right reference list at \(c_+\). Indeed
removing a later occurrence of an internal label does not change
the groups of its two markers. These remaining actors form the
terminal segment of the last sorting group, and so alternate.

For \(W_v<M+k\) the side is left. If \(W_v\le M-k\), the visible
positive-weight seats selected on the left are exactly those through
\(c_{M-k}\). This includes equality, since at equality the hole
itself can be the seat that reaches the provisional threshold.
The visible list is the deletion from the left reference list
at \(c_{M-k}\). Any label of \(v\) has both markers before \(v\),
hence both among those selected. The actors of this kind form an
initial segment of the last sorting group.

For each remaining prefix weight \(M-k<W_v<M+k\), the provisional
cut is at the hole itself. All such actors at a fixed prefix weight
are in a single gap between positive-weight seats. The same markers
and singletons are selected throughout that gap, and the labels of
these actors, if present, have both markers before the gap. Their
visible lists are deletions from one list and their parities alternate.
Thus the zero-weight actors not counted earlier cost at most
\((2k+1)/2\), allowing at most \(2k\) left groups and one right group.

### The resulting loss

Prefix weights of distinct markers are distinct integers. Each pure
pair left aside costs at most one point, charged at \(W_u\) in
\([M,M+2k-2]\). Each unaccounted heavy marker costs at most \(1/2\),
charged at its own prefix weight in \([M-k+1,M+k-1]\).
The two charges cannot use the same integer. Together they cost
at most \((2k-1)+(k-1)/2\).

Relative to \(|F|/2\) the total loss is at most
\[
             1+1+(2k+1)/2+(2k-1)+(k-1)/2=(7k+2)/2.
\]
Adding the singleton estimate proves the claimed result, even with
an extra \(1/2\) to spare. The count works simultaneously for all
choices of the successful parities.

### Choosing the weights from the view

One can also make the loss from \(n/2-s/4\) sublinear in \(e\)
without knowing \(e\) in advance. At a view with \(j\) repeated
labels use \(k(j)=\max(1,\lceil\sqrt j/4\rceil)\). Every actor
uses \(k=k(e)\) except those on pure labels, who all use \(k(e-1)\).
The proof for the pure actors applies on its own, using the reference
cut for their common parameter. Charge at most \(2k-1\) for the
omitted pure pairs and at most \((2k-1)/2\) for the omitted heavy
markers, without combining the two sets of integer charges. All
other estimates are unchanged. Consequently
\[
 \operatorname{score}
   \ge n/2-s/4-\frac{e}{4k}-4k-\frac52
   \ge n/2-s/4-2\sqrt e-\frac{13}2 .
\]

### Arbitrary tags

Start with \(N=d+m\) actors and \(d\) labels. Repeatedly discard the
first actor carrying at least two still uncovered labels and cover
all of its labels. Every survivor sees the same sequence on deleting
itself. If \(a\) discarded actors covered \(g\ge2a\) labels and
\(h\) are absent globally, the survivors have \(n=N-a\) and
\(U=d-g-h\). With \(k=2\), the score is at least
\[
             d/4+m/2+(g-2a+h)/4+e/8-10 .
\]
For instance \(h\ge 2m+40\) suffices for \(d/4+m\).
Each actor completes all absent label bits with its chosen \(b\).
For every eligible actor the resulting word is the full profile's
word with precisely its missing bits filled by \(b\). Thus the
common columns for that word suffice.

## A second uniform rule using vector balancing

Put \(h=d-U\), where \(d\) is the size of the label universe.
There is one rule for every profile, with
\[
\begin{aligned}
  \operatorname{score}
    &\ge n/2-s/4-1-3\sqrt{2\pi(h+1)}\\
    &=n/2-d/4+(h+e)/4-1-3\sqrt{2\pi(h+1)}.
\end{aligned}
\]
In particular the coefficient on \(h+e\) can be any fixed
number below \(1/4\) at the cost of an absolute additive constant.
For coefficient \(1/8\), a loss of \(115\) suffices.

### The rule for \(b\)

The compressed profile \(P\) records each label as absent, a
singleton of specified bit, or repeated with specified bit.
It forgets multiplicities beyond two, the number of empty
seats and all seat indices. For a profile of the other seats
use the sign \(z_P=(-1)^{b}\) assigned below.

In a full profile \(P\) order its singleton labels by bit,
then by label. Let \(p_i\) be the parity of the one-based
rank of singleton \(i\) in this list. Write \(P-i\) for the
compressed profile obtained by removing that label. For each
pair of parities \(\tau_0,\tau_1\) we impose a discrepancy
bound on the row
\[
   \sum_{i\text{ singleton in }P}
       \mathbf 1_{\{p_i=\tau_{\xi_i}\}}(-1)^{\xi_i}z_{P-i}.
\]
For fixed \(h\), take all four rows for every compressed
profile with \(h\) absent labels, even if some profiles
cannot occur on the given number of seats. A given variable
\(z_Q\) has \(h+1\) absent labels. It can enter a row only by
adjoining one of these labels as a singleton, with either
bit. For each such parent it enters just two of the four rows.
Consequently each column has Euclidean norm at most
\(2\sqrt{h+1}\).

By [Guo, Fang and Lu, *Vector Balancing via Directional Total
Variation*, Theorem 1.1](https://arxiv.org/pdf/2609.11189#page=1),
we can choose the signs so that every row has absolute value
at most \(6\sqrt{2\pi(h+1)}\). The variable sets at different
values of \(h\) are disjoint. Fix any unused signs arbitrarily.

### The rule for \(t\)

In the full profile, sort the seats stably by the following keys.

1. All singletons come first, ordered by bit and label.
2. Repeated labels follow, grouped in increasing label order.
3. Empty seats come last.

At seat \(v\) sort just the other seats, recomputing the
multiplicity classes from that view. Let \(I_{-v}\) be the
inversion count of the resulting permutation in their original
seat order. Use
\[
                         t_v=(v+I_{-v})\bmod 2 .
\]
The seat indices are one-based. This rule requires no
knowledge of the missing seat's label or bit.

Write \(I\) for the full inversion count and \(j_v\) for the
rank in the full sorted list. Whenever the list on deletion
is the full list with the one entry removed,
\[
                         t_v\equiv I+j_v\pmod 2.
\]
Indeed deleting a row and the corresponding column of a
permutation matrix multiplies its sign by \((-1)^{v+j_v}\).
This applies to singleton seats, empty seats and all seats
of multiplicity at least three.

For a label of multiplicity two, deleting either occurrence
moves the surviving one from the repeated part to its
singleton position. The number of entries it crosses is
the same in both deletions, since the pair was consecutive.
Thus the two parities \(t_v\) are opposite. The two views
also have the same compressed profile, so both use the same
\(b\). Together they contribute exactly one point at either
choice of the successful parity for that \(b\).

All remaining seats in \(F\) have the same \(b\), because
their deletion leaves the compressed profile unchanged.
Their sorted ranks alternate after one omits the consecutive
two-seat groups just considered, which remove even lengths.
It follows that for any two successful parities, the \(F\)
contribution is at least \(|F|/2-1/2\).

### Counting the singleton wins

For any possible successful parities take \(\tau_0,\tau_1\)
to be those parities shifted by \(I\bmod2\).
For a singleton \(i\), the eligible indicator is
\((1+(-1)^{\xi_i}z_{P-i})/2\). Hence the score on singletons
is exactly half the number whose \(p_i\) equals
\(\tau_{\xi_i}\), plus half the corresponding discrepancy
row. The first number is at least \(s/2-1\), since each bit
class is consecutive. Thus the contribution is at least
\[
                 s/4-1/2-3\sqrt{2\pi(h+1)} .
\]
Adding the \(F\) contribution proves the bound. The estimate
holds simultaneously for all four choices of successful
parities, as required for the sum of the two minima.

### Returning to arbitrary tags

Initially use \(N=d+m\) seats. While there is a seat covering
at least two still uncovered labels, discard the first such
seat and cover all of its labels. Every survivor sees this same
sequence after deleting itself. Suppose \(a\) seats covered
\(g\ge2a\) labels and \(h\) of the original labels are missing.
The residual singleton model has \(n=N-a\) seats and \(d-g\)
label places, still with \(h\) missing. Apply the rule above
in the surviving seat order. Its score is at least
\[
       d/4+m/2+(g-2a+h+e)/4-1-3\sqrt{2\pi(h+1)} .
\]
As \(3\sqrt{2\pi x}\le x/8+36\pi\) for \(x\ge0\), this is at
least \(d/4+m/2+(g-2a+h+e)/8-115\).
In particular \(h\ge4m+920\) suffices for \(d/4+m\).
For the column implementation each actor fills all absent
label bits with its single chosen \(b\). For every eligible
actor the resulting completed word is exactly the full
profile's word with the missing bits filled by \(b\).
This proof concerns the two common choices of columns and
does not require pairwise identification of partners.
