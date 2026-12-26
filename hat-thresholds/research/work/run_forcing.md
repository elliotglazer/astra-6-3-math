# Direct forcing with two guesses — working reduction

These notes record exploratory arguments in chronological order. The current
large-matching proof is in [run_forcing.tex](portfolio/run_forcing.tex), with
the helper calculation in [run_priority.tex](portfolio/run_priority.tex) and
the common-column rule and imbalance switch in [first_low.tex](portfolio/first_low.tex).
That proof uses the threshold parameter and preserves the smaller regime on
all lines below the threshold. It supersedes the fixed-rate version below.
The opening selector approach is conjectural and is separate from that proof.

## Parameters and score accounting

Set m=r+1, d=4q+2 large, and N=d+m. The desired upper table has N seats and
must score q+m. As in Consecutive, one further actual seat of greatest rank
is ignored in the upper strategy. The lower test has d designated Cohen stacks
and one last eventually-zero stack. The latter costs 1/4 in expectation,
leaving the d designated seats an expected d/4=q+1/2. Thus a bound on all lower
scores of at most q+3/4+o(1) in expectation would suffice by integrality.

In a mixed profile the two forced pivots have at least two labels together.
For the remaining seats remove the pivot labels from consideration. Choose a
lexicographically first maximum set P of these seats matchable to distinct
remaining labels in their tags. Include the two pivots in P from now on. Put
B=[N] minus P and a=|B|. If M is the set of absent labels, a>=m+|M|. A seat with
a private label, one appearing at that seat only, MUST appear in every maximum
matching, since otherwise adding the edge to that label enlarges the matching.
Consequently actual helpers in B add no labels and score upon guessing their
sign, and their deletion preserves P. The apparent helper count on omitting
any other seat is a or a+1, by the rank inequality. On omitting a seat v with a
private label, the lexicographic basis is exactly P minus v. Indeed any basis
after deletion can be enlarged by v, and any lexicographic improvement would
also improve P. Thus v knows the actual other helpers as the apparent B minus v.
This matching convention avoids the large changes in greedy counts.

At most a-m-|M| nonpivot seats have at least two private labels. All private
labels occur in P and all such seats have one matched label. One can choose a
maximum matching assigning a private label whenever a seat has one, by changing
its own edge. This leaves at least one distinct unmatched label per multi-private
seat. Every other seat is either eligible unconditionally (no private label)
or eligible via its one exceptional label. Matching alone does not bound the
number of nonprivate suppliers when a is small.

## Mode and address of a small-profile actor

Use G=F_2^2. Assign nonzero directions v_j nearly evenly to public seat
indices. Let u=sum_j sigma_j v_j over all seats, with sigma the ultrafilter
sign. A seat sees its edge {u,u+v_j}. A mode e picks one endpoint from each of
the two parallel edges. Predict the sign leading to its selected endpoint s.
At the actual profile the prediction is correct exactly when u belongs to e.
There are four modes per direction. A mode can be an independent random color
of the visible line in a factor, common to all cases where a given view occurs.

If the apparent missing set is M' and i belongs to M', declare a separate
exception for the hypothesis that the true missing set is M=M' minus i.
The declaration has a structural profile (the visible tags, pivots and seat
index), the selected target s, and the word y of the other apparent helpers'
signs, in seat order. When the hidden seat adds just i, this word is the true
helper word. Directions are public because a seat need not know which member
of M' it adds. There is nothing wrong with declaring one exception per candidate
missing label. Only the predicted sign and two columns must be common.

For a fixed small-profile shape P and syndrome s write C(P,s) for the number
of supplying candidates who select s. The lower attack state of M names at
most one blocked request per label. A candidate not blocked gets its exception
and scores whenever it picked s. A blocked candidate may be granted its
exception by spending one reserve unit. For k blocked winners in a single
profile, achieving q+m supplying hits needs (k-C+q+m)_+ reserve units. If the
helpers can infer the whole word y by looking at the actual state at M,
achieving q+m-a supplying hits costs only (k-C+q-(a-m))_+. Call this a recovery
profile. Other helpers need not score.

For fixed structural shape and s, if all the k_y have disjoint paying
labels and C>=q+m+a, then allowing the largest k_y recovery suffices at
total cost <= (sum_y k_y - C + q-(a-m))_+. Put h=C-q-m; recovery
costs (k_y-h-a)_+ and ordinary costs (k_y-h)_+. If the largest is below h+a
and another exceeds h, the sum bound follows from h>=a by retaining the unused
largest cost threshold at the other addresses. If the largest exceeds h+a,
all other costs subtract at least h. For several different structural shapes,
overlap and the ability of helpers to recognize the recovery profile must be
checked separately.

If only one profile ever needs recovery, its actual helpers know the state,
M, P, B and their visible helper signs. They can use the stated word when it
matches the visible ones. At other profiles this may disrupt supplying seats
with apparent missing set equal to the recovery M. For a different actual M0,
at most one such seat with a private label can occur, since its private label
is the unique element in M minus M0. At the recovery profile itself, no such
disruption occurs. Nonprivate suppliers, larger profile regimes and their
boundaries remain to be checked.

## A stronger way to block a lower request

For each missing set M, use a sparse random factor on T=I minus M as in
Consecutive. At i in T a line u specifies the other T-coordinates. Its incidence
set is all x_i whose M-coordinate completes u to an edge. When assigning a new
designated bit while lifting a column box, use arbitrary values on the allowed
part of that incidence set. On the rest of the incidence set, where no
agreement is needed, put a state-dependent bit b_i. Outside the incidence set
split fairly. This is stronger than fair splitting at an unallowed incident
mask. The operation is permissible for a genuinely new position since the
box's visible constraints are all in the allowed part, and lifted copies outside
the box may get new bits arbitrarily. Freeze singletons and empty sets as
before. Retain the descriptor (M,u,address) at every marked position.

If a smaller player requests a pair with one local incident descriptor, use
the first such descriptor as the primary request. The state can set b_i opposite
the proposed bit. Then the player must fail unless that primary request was
granted. No second request needs to be charged. Foreign descriptors occur at
negligible mass using the sparse common-completions estimate of Consecutive.
If neither position is local and both avoid foreign incidence, score by the
artificial fair row. For each i use a single family R_i of independent fair
bits across all its masks, following the fair branches of each slot at all
unexceptional positions and ignoring that bit at the exceptional positions.
For fixed R, the artificial comparison uses only the visible masks and thus
is a permitted deletion color. Before adapting states, any regular guess has
probability 1/4 conditional on the other R's.

## Coupling deletion colors

One can independently color deletion lines at i by whole mode vectors.
When the same color is used in more than one profile, the shared coordinate
corresponds to the visible structural shape, so no player needs to know the
hidden tag. An edge has an independent attack state. The following standard
weak regularity argument couples the decisions for different possible modes.

Fix the R rows and finite possible deletion outputs, including artificial hit
flags. On factor T, replace each refined line indicator 1_{mode=c,output=t}
on T minus i by its conditional expectation on bounded partitions of its proper
faces. The error is small against products of proper-face indicators.
Indeed, whenever such a discrepancy exceeds epsilon, refine all the indicated
proper-face partitions by the witness sets. The squared L2 norm of that one
conditional expectation rises by at least epsilon squared. The total energy
is bounded by the number of refined indicators. For each i there are therefore
a bounded number of atoms, independently of the factor size. By telescoping,
the joint law of the line indicators is approximated by independently sampling
their conditional frequencies given all these proper-face partition atoms.
In the telescoping step fix the i-coordinate, so that every other line
indicator, including the replaced ones, is a bounded function of a proper
face of T minus i. Random independent mode colors themselves are uniform
against all such partitions by a union bound (the number of indicators is
exponential in O(l^{|T|-2}), versus a concentration exponent of order
l^{|T|-1}). Thus the mode coordinates can be taken exactly uniform independent
of the latent partitions up to arbitrarily small total variation. The
random sparse edge state is independently uniform against all line products
as in Consecutive. Finally one can couple a response table t_i(c) to every
possible mode c at once, with a joint edge available for every desired mode
vector and state up to an arbitrarily small error. Take errors small compared
with the finite number of state and mode vectors. Other factors can be
included as finite output parameters in the reverse-order construction of
Consecutive.

Crucial caveat: interpreting an averaged artificial-score inequality after the
coupling requires preserving marginal distributions. For fixed R and each
fixed state and vector of modes, sampling the latent table above realizes the
same output law up to arbitrarily small total variation. Thus a uniform
average over states and modes can be compared before and after coupling.
Changes of a state M by the adversary can change the deletion outputs at every
j in M. This is the still-open leakage problem. For an apparent missing set
M'=M plus i, the color of its visible mask tuple can instead be a separate
factor on I minus M' with state the visible mode. Such a mode is visible
at all j in M', whereas i's other group M information is restricted to
the proper face. The common mode then works for each possible i in M'.

## Selector extension to several profiles, fractional version

The proof in work/run_coding_selector.tex extends cleanly to a family of
complete structural profiles when every label i is an active supplier, every
profile has balanced directions, and different profiles share an individual
seat mode at at most one label. Give i the product of independent uniform modes
over its visible shapes. A response is H, F, or a request targeting one
(profile,syndrome) it covers. Define C_z for target z as its coverage, k_z as
its number of requests, S_z=C_z-k_z. Write H,F for selected counts, h,f for
the expected counts under uniform modes, and assume f>=3h. In a product of
marginal laws at the seats we can require H<=d/4, C_z>=d/3-O(1) and
S_U-H >= (|U|-1)(d/3-O(1)) for all nonempty target sets U.

Indeed sort the prices, let z be the highest, and work on prefixes. If h<=d/8,
condition each seat's mode on covering z. Then H<=2h, C_z=d, and all other
coverages are at least d/3-O(1) by independence or the three-direction count.
For any prefix U, S_U-H >= C_U-d, which suffices. If h>d/8, start uniform,
so f>3d/8. The general lower bound S_U-H>=C_U-d+F gives ample slack for
prefixes of size at least two. Restore S_z-H>=0 by moving H mass not covering
z to the complementary mode for z at the same seat. The amount is at most
d/2-f<d/8, by the argument in the single-profile proof. H cannot rise and F
cannot fall. For a prefix of size two, C_U cannot decrease, since one new
endpoint is z. For larger prefixes at most two other endpoints in the same
profile are lost per change, plus at most one per different profile over
all seats by the sharing condition. Thus the indicated prefix bounds hold.
Use minimax exactly as in the single-profile proof. Each marginal law is
dominated by twice the uniform law, so all targets capable of receiving at
least cd attacks had uniform expected attacks at least cd/2; there are at most
2/c such targets.

Unresolved details include integral rounding with many structural profiles,
pivot and unrepresented label costs, leakage through multiple changing missing
states, and the medium/large helper regimes. In particular these notes do
not yet give a consistency result.

# Near-pair upper profiles

Fix m. Let d=4q+2 large, n=d+m-2=4q+m. Remove pivots and their labels,
leaving at most 4q labels on n seats. Put B,S,F equal to the seats with
at least two, exactly one, or zero private labels respectively. Private
means appearing at that seat only. Write R=F union S, b=|B|=2q-j, t=|S|.
Then t+|M|<=2j and |R|=2q+m+j. This construction is different from
the matching convention earlier.

In the auxiliary game every actor can make an ordinary two-bit guess at
fixed positions, or guess its sign. A correct sign counts at F, at S
unless blocked, and need never count at B. Use a binary vector group G
of size Q between d^6 and 2d^6 and public odd vectors g_v assigned below.
At actual syndrome u=sum sigma_v g_v an actor knows {u,u+g_v}. Include
this edge and the seat index in its address for a missing-label request.
At actual missing set M, suppose one can block up to alpha Q addresses
per label i outside M, for alpha a small fixed positive constant. True
F actors see the lists at M. The following gives q+m points for j<=cd
for a sufficiently small fixed c. A separate rule is needed outside
this range.

Rank R by seat number. Give the first half class zero and the rest class
one, with a fixed convention for ties. Normally guess the sign making
total parity equal the class. Each actor calculates the classes as if
its own tag were empty. For each repeated label record the first two
seats carrying it. Let Z be the union of these pairs and z_v the number
of pairs witnessing v. At most 2j labels are repeated so sum z_v<=4j.
For v in R, deletion can alter private counts at other seats only at
labels of multiplicity two containing v, thus at most z_v seats. At
most D_j=ceil(12sqrt(j+1)+6) apparent classes are wrong at R, since
if z_v<=sqrt(j+1) an error requires rank within 2sqrt(j+1)+2 of the
median, and there are <=4sqrt(j+1) exceptions.

The set T=F minus Z sees the exact B,S,F,Z, witness pairs and M. For
a v in R outside T, deletion and re-insertion with empty tag changes
the B,S,F partition at at most 1+z_v seats and Z at at most 2z_v+1.
With the median too, the type vector (B/S/F,Z-membership,class)
differs from the true one in at most 10(z_v+1) places, ignoring class
outside R. The set T does not itself know the identities of private
labels on S if the ambiguity is not controlled. In fact any actor in T
leaves all private labels of others unchanged, so it knows their
identities too.

## Ordinary overrides and transfer supports

Choose a finite nonnegative sequence L_0,L_1,..., eventually zero,
with L_0=0 and
   (j-m)/2 + (L_{j+1}-L_j)/8 >= 3 D_j + j/20 + 4
for all j. Set L_{j+1} to the least nonnegative number satisfying
the inequality. Eventually the required increments are negative
with divergent negative sum so the sequence returns to zero.

At apparent parameter j' each seat uses ordinary predictions on a
p_{j'}=L_{j'}/d fraction of its syndrome edges, selecting four words
in equal proportions. The following approximation suffices. Choose
the ordinary actions independently at each seat, parameter and edge
with the indicated probabilities. In G and every affine hyperplane
each seat then has each word on a fraction p_{j'}/4 within d^{-2},
and each mask touches only O_m(log d) ordinary edges over all seats
and parameters. These estimates hold simultaneously for some choices
by the binomial and bounded-sum tails and Q>=d^6. Keep all actions
fixed. For v in B outside Z its apparent j is j+1, since its deletion
alters no other private counts. At v in T the apparent j is j.

Each non-overridden seat may flip its prediction only at certain
marked syndrome edges, directed from the endpoint of parity equal to
the seat's nominal class. First consider a simple marking rule
sufficient inside j<=cd. Choose a large odd constant P, p=1/P, and
c sufficiently small relative to p. Group the apparent T actors by
public direction and class and rank them in seat order. Allow a flip
from source x when its integer encoding modulo P equals the seat's
rank modulo P. For any v in R outside T the possible apparent rank
is within 10(z_v+1) of the insertion rank in the true T, using either
possible class. Thus T can reserve one unit for v at those source
masks, using both classes, including possible ordinary override masks
at all parameters as well. Over G or any affine hyperplane the
resulting total reservation E(x) has mean at most j/100+o(1), by
sum z_v<=4j, |R outside T|<=6j, the finite override list, and P large.
Pointwise E(x)<=6j. Reserve a further unit for each v in S whenever
its syndrome edge might be blocked for the corresponding unique
label. These added charges have mean <=4 alpha t over G and affine
hyperplanes and pointwise total <=2j. Denote their sum also by E.
The ordinary reservation for v outside T covers any incorrect sign
due to its ordinary action. A mistaken nominal class at R is separately
charged in D_j.

## Accounting and flows

Assign g_v as evenly as possible over D=ceil(C log d) odd vectors,
for a sufficiently large fixed C. We can ensure every codimension-two
subspace contains at most .30D of these vectors by random sampling,
since an odd vector belongs to any given such subspace with probability
at most 1/4. Use a union bound over at most Q squared choices. Distinct
vectors are available by the same experiment. Split each direction
and class of T into two accounting teams A and D' by alternating
the ranks. Each team has size n/4+O(j+log d), with numbers of each
class n/8+O(j+log d). The arcs of that team are the allowed transfers
of its members. At each source mask, direction and source parity,
the marked count is p times the team's count in this direction and
parity within O(1), before ordinary overrides. This uses P odd.

The team A computes the actual ordinary benefits for D', and vice
versa. More precisely at v in T the benefit is the indicator of an
ordinary win minus the nominal sign point, on overridden edges,
and zero elsewhere. For v in B outside Z the benefit is the ordinary
win alone on its overridden edges. Give the latter to A to compute.
Each table is visible to its calculating team. On G or any affine
hyperplane the mean benefit per T seat is -p_j/4 within O(d^{-2}),
because the nominal parity endpoint is taken once per full edge.
For an affine hyperplane meeting edges singly, this assertion applies
when it contains equally many masks of each parity. This is all that
is needed below, since the linear subspaces used are generated by
odd vectors. For v in B outside Z the benefit mean is p_{j+1}/4
within O(d^{-2}). Write g_A,g_D' for the total calculated benefits
and mu_A,mu_D' for these computed mean estimates, which need no
knowledge of actual raw bits.

Let c(x) be the nominal points in R from total parity x. Put
   H(x)=q+m-c(x)+D_j+E(x).
Over any of the needed cosets we have
   mean H <= mu_A + mu_D' - 2 .
Indeed mean c=|R|/2, and mu_A+mu_D' =
(L_{j+1}-L_j)/8+o(1) for bounded j, identically zero beyond
the finite support. Apply the choice of L and alpha sufficiently small.
Allocate public demands H_A=floor(mu_A)-1 and H_D'=H-H_A.
Each team needs net incoming transfer >= H_team-g_team. This demand
is integral, has nonpositive total on every needed coset, and absolute
value O_m(log d+j+1) at each mask. Its constants are independent
of c. All input to a team's calculation is visible to all its members.

For clarity, require the same sampling approximation for the ordinary
words on every affine subspace of codimension at most two, by the
same union bound over Q^{O(1)} subspaces. This checks the parity
intersection needed for the preceding mean estimate.

Consider either team. Let w_g count all seats of each direction g.
A codimension-two subspace has at most .15d+O(log d) of its seats,
since each direction group was halved. If no hyperplane contains all
but .001d of the team, work in G. Otherwise restrict to such a
hyperplane V, ignoring arcs of directions outside it and working
separately on its two cosets. Within V every proper linear subspace
misses at least .08d of the retained seats. It follows also that V is
spanned by the retained odd vectors. In the full-space case any
proper subspace misses at least .001d seats.

In either case before marking, an undirected edge of difference g
has total multiplicity w_g. Fourier characters on the chosen subspace
give Laplacian gap at least twice the last missing-seat bound. Hence
an arbitrary cut with smaller side l has at least .001d l crossing
edges, or .08d l in the hyperplane case. The imbalance of in- and
outdegrees at each vertex is bounded by O(j+log d) in the full space
and O(j+log d)+.001d in the hyperplane case. Thus at least .0004d l
edges cross in each direction for c sufficiently small. Marking
multiplies this lower bound by p up to O(l log d), by the per-direction
counts, and ordinary overrides cost a further O_m(l log d). This
checks all cuts for the demands if c is sufficiently small relative
to p and d is sufficiently large, using the nonpositive total for
the larger sides. Integral flow yields the promised transfers.
Choose each flow in a fixed order.

The two teams' true transfers and the reserved possible mistakes
give at least c(x)+g_A+g_D'+H-g_A-g_D'-D_j-E(x)=q+m.
This establishes the near-pair claim by itself.

A profile with j>cd can have some actors believe themselves in the
near-pair regime. Their sign changes need bounding at the transition.
The following stronger marking scheme supplies such a bound.

## Stronger marking at the transition

The bound mean H above has slack at least 3 by taking d large; thus
rounding both team estimates is harmless. To bound erroneous transfers
outside the near-pair regime, replace the rank-residue markers by
the following ones. In this version split each class and direction
of T into accounting teams by FIRST HALF and second half, not by
alternation. Add the team membership to a seat's type. Changing r
other types changes the two half lists at only O(r) positions in
total: in each sublist a symmetric difference of size h changes
at most 2h+2 memberships, and unchanged sublists stay put. Thus
a deletion of v in R changes at most 100(z_v+1) types.

Choose a large multiple K of four, p=2^{-K}, then c small enough
for the cut estimate. Within each public direction make K partitions
into blocks of large constant size D0. Permit <D0 leftovers per
partition. Arrange that the bipartite seat/block incidence graph
has no short cycles (length <=4K) except in O_{D0,K}(1) neighborhoods.
Indeed independent uniform partitions have bounded expected number of
such cycles by exposing disjoint pairs within each partition. For
a cycle with a seats in a class of size l, there are <=l^a K^a
choices of ordered seats and rounds. The required pairs in one
round must be disjoint because the cycle uses distinct block nodes.
The probability of the constraints is <=(2D0/l)^a altogether.
Ignore short cycles, their distance-2K neighborhoods and leftovers
as potential transfer seats, retaining their tests.

At each source mask x and round, each v tests a binary predicate
of the other block members' types and their earlier bit histories
at x. Choose the tests so that for every assignment of these finite
categories each category splits nearly evenly, within eta D0.
For random independent predicate entries the failure probability for
one input is <=C_K exp(-2 eta^2 D0) by the binomial tail. A bad event
shares entries with only O_K(D0) other inputs since changing only one
seat's input is the only way to preserve a predicate entry. Use the
symmetric local lemma, taking D0 sufficiently large after eta. Summing
these estimates over blocks and iterating, for each type in a direction
class a given K-bit word occurs on 2^{-K} times its population up to
O_K(eta) times the class size and O_{D0,K}(1) exceptional seats.

Allow a flip only if all K predicates pass. The last count suffices
for all cuts with additive O_K(eta d) error per mask, so eta can
be taken as small as needed. At a nonexceptional actor each of its
K tests depends on a backward tree of inputs excluding itself,
with the K trees disjoint away from the seat. Otherwise the incidence
graph has a cycle of length <=4K nearby. Hence a mistaken flip at
v requires at most 100(z_v+1) failed tests of v on the true types.

Choose the predicate arrays independently per mask, round and block,
uniformly among the arrays meeting the local splitting requirement.
For every fixed input and seat the K bits are independent fair bits
by roundwise exposure and complement symmetry of the allowed arrays.
For a fixed type vector and seat the fraction of masks with at most
K/4 failures is <=2 exp(-K/8), simultaneously for all type vectors
and seats for some choice of arrays. Indeed use binomial tails and
independence across masks, taking a union bound over exp(O(d log d))
cases with Q>=d^6.

For v in R outside T reserve wherever the true test vector has
<=100(z_v+1) failures. Actors with 100(z_v+1)>K/4 number O(j/K),
and the others have the tail bound just proved. Thus the mean
reservation is at most j/100 also on hyperplane cosets, for K
sufficiently large. More importantly the pointwise sum of these
reservations is <=j/100+epsilon d by the simultaneous splitting
estimate applied to types outside T and summing over all words
with <=K/4 failures. Here epsilon can be much smaller than c
by taking eta small after c. When j>cd, every v in R seeing a
smaller parameter has z_v>0 and thus is outside T. So any erroneous
changes to the nominal parity rule due to these sparse flips alone
cost <j/50 at each mask. Ordinary overrides themselves cost O(log d)
in total.

This deals with the transfer actions across that boundary. It does
not handle transition to a different sign rule or the address policy
of another regime. In particular if many actors believe themselves
in the near-pair regime at an actual j just above cd, a further
argument is needed to handle their blocked addresses. One can allow
the larger blocked sets only for declarations at apparent j<=cd/2
and run the corrective flow through j<=cd. Beyond cd the number of
such declarations made by R actors is O(1/c), since each requires
z_v>=cd/2 and sum z_v<=4j.

# Joining the upper regimes and the F-small reduction

The following finite conditions suffice for the rest of the upper
argument. They are targets for a lower-mask proof. This section does
not assert their simultaneous adversarial realizability. Throughout,
F and S mean the true zero- and one-private sets after removal of
the pivots, as in the near-pair section.

## Compressing the profiles

Besides the auxiliary public syndrome on G used for the flow, take a
second public binary vector group V of size between 2n and 4n with
DISTINCT odd seat directions h_v. Its syndrome s has the same parity
as u. A mode is an independent choice of an endpoint on every edge
parallel to the seat's direction. A view sees its own edge. The
selected endpoint gives its nominal sign prediction.

After the pivots, greedily select spectators as long as some seat
would add more than L labels to the union, choosing the greatest
gain and breaking ties by seat index. The constant L is very large
compared with 1/c. Record the spectators, their indices, their label
union with the pivots, and each nonspectator's tag outside this union.
All the latter tags have size <=L. Use P for the resulting profile.
Every omitted nonspectator leaves the same spectators and union.
Its role as a 0-, 1- or multi-private actor is exactly the one computed
from the residual tags, since all erased labels are already covered
by other seats. In particular its actual view computes P minus its
own residual tag. Only nonspectators are counted via these modes.
The coordinate for a view is indexed by the omitted seat, the visible
compressed data, and its syndrome edge. The same coordinate can serve
at most sum_{k<=L} binom(d,k) full profiles times two endpoints. Two
different full profiles share at most one coordinate at a fixed
target pair (P,s),(P',s'), since all data except a single residual
tag must be identical. For identical P and different s,s', the only
possible shared coordinate has direction s+s', hence at most one
seat. The number of profiles is exp(O_L(d log d)). A blocked lower
request for a hidden label i may correspond to several completions
of the residual tag. Different high-load targets share at most one
such incidence per pair.

Write h=|M|, f=|F| and e=4q-2b-t-h=f-m-b-h. Let sigma_F and sigma_S
count spectators of those two types. Since each such spectator covers
at least L new nonprivate labels, L(sigma_F+sigma_S)<=e. With f',t'
the retained F and S counts and ell=d-t', we have
    f'-m = b+h+e-sigma_F,
    ell = 2+2b+h+e+sigma_S,
    f'-m >= ell/2 - 1,
    f'-m-h >= (ell-h-2)/4.
These inequalities explain why the virtual credit of one half per
inactive label in the selector costs at most one extra unit. They
also allow the singleton charge of one quarter per inactive label,
with all h actually absent labels charged in full.

## What the mask states need to do

Set A=cd with the near-pair constant above. Write hat j for the
apparent value when omitting an actor. Use the median rule on a
public initial segment N(hat j) of seats, and the compressed mode
outside it. The public segment is all seats through A, shrinks
linearly with integer rounding until empty at 2A, and stays empty.
The median here is taken on the apparent R intersected with this
segment. At apparent j<=A/2 run also the near-pair overrides and
corrections. Thus these are computed exactly as described there.

Use the following nominal address before any corrections or recovery.
Include the oriented target s, its public V edge, the G edge, the
seat, the visible compressed data and which rule was used. At each
possible missing i the actual missing set would be M=M' minus i.
Specify the corresponding exception. If the nominal prediction
survives, membership ensures a point when its sign is correct.
A transfer at a seat with one private label is not relied on.
A compressed-mode nominal request specifies its exact mode bit
and endpoint. A median request need only be grouped by its syndrome.

Consider this sufficient blocking policy.

* At apparent j<=A/4 use the broad blocking permission of the
  near-pair claim, with at most alpha Q addresses per (M,i).
* At larger apparent j allow sparse groups where at most beta d
  labels i per group are blocked entirely, beta much smaller than c.
  Alternatively allow addressed blocking with in total at most d
  principal requests over all groups, at most one per label i.
  Each blocks only its stated address unless granted an exception.
  A constant number of lists per label would also be harmless for
  the upper estimates, adjusting constants. The sparse and principal
  alternatives may be taken on distinct groups.
* For each M there can be a list Y_M of recovery syllables s in V.
  Suppose sum_M |Y_M|<=B0, a constant independent of d but possibly
  very large. A designation in this list is visible with the state
  of M. On a view with apparent j>A/4 prefer the endpoint of the
  V edge belonging to Y_{M'}, in a common order. Use this as a sign
  prediction even over ordinary actions or flips. If the previous
  sign prediction is unchanged retain the same exceptions. In full
  medium and far profiles where no corrections occur this instruction
  simply overrides the nominal prediction as needed. The state is
  consulted only at M', the labels actually absent from the view.
* Include s in Y_M whenever >=beta d principal requests at M target s.
  This needs at most 1/beta designations in total. The state may
  explicitly include further designations for gross undercoverage.

An exact profile state always estimates its own M correctly at every
F seat. Thus when s belongs to Y_M all eligible F seats prefer s
except possibly |Y_M|-1 seats, since only one has each direction.
At s not in Y_M no more than |Y_M| F seats are affected. A switch
by S at a profile of missing set M is possible only when M plus
its unique label i has nonempty recovery data; there are at most
B0 such seats. If there is a single recovery designation globally,
at its own M there is no such erroneous switch and every F with
apparent j>A/4 chooses s exactly.

## Checking the joins

For j<=A/2 all R actors see hat j<=j and compute on the full segment.
At j<=A/4 use the near-pair proof unchanged. At A/4<j<=A/2 add
beta d+2B0 to the public error budget. An entirely blocked sparse
label costs at most one, and the other blocked declarations are
bounded by their G edges as before (take a factor two in alpha if
needed). A principal address has negligible mass on the flow group.
At s not in Y_M the erroneous recovery preferences lose at most 2B0
points. At s in Y_M the correcting T seats alone count at least
|T|-B0>=q+m. The added charges fit the j/20 mean margin and the
cut estimates by taking beta much smaller than c. The actual
correction flow need not know s, since it charges the uniform bound.

At j>A/2, at most O(1/c) actors in R can see hat j<=A/4. In fact
j-hat j<=z_v and sum z_v<=4j. Thus broad blocking can be ignored
at this cost. Erroneous near-pair transfers cost at most j/50 by
the stronger marking; ordinary overrides cost O(log d). During
A/2<j<=3A a recovery s in Y_M already has at least
|F|-O(1/c)-B0>=q+m points from the eligible F seats. Here use
|F|=2q+m+j-t>=2q+m-j. This check does not require actual T.

Consider now an ordinary syndrome not in Y_M in this same transition
range. Compare the true near segment N(j) with each actor's segment
N(hat j). Endpoints differ by at most 1+O(z_v/c). Except at O_c(sqrt d)
actors in R the chosen rule agrees with its true segment and the
median class of the near actors is also the right one: omit actors
with z_v>sqrt d and bound rank changes at the segment end and median.
The true near segment supplies half its R count within O_c(sqrt d).
Require that the true complementary segment of retained nonspectators
in R supplies at least half its count minus beta d among nominal
modes, or add s to Y_M. These are ordinary coverage tests on declared
targets, one for each public segment. There are at most n+1 suffix
tests at each P,s, and a departure on any of these can be charged to
the underlying P,s. Alternatively retain O(1/beta) suffixes at spacing
beta d and absorb another beta d of error. The number of spectators
is <d/L. With no recovery designation, total nominal losses from
addressed or sparse blocking are at most beta d, and recovery switches
cost at most 2B0. Comparing with |R|/2=q+(m+j)/2 proves the target
when 1/L and beta are sufficiently small relative to c.

## Far profiles

For j>3A every retained R actor sees hat j>2A: its omission can
change at most L other nonspectator private counts and at most d/L
spectator counts. Thus every retained R uses a mode, with no flow or
ordinary action. At a target a=(P,s) let C^S_a count retained single
actors whose modes select s, and C^R_a likewise for all retained R.
Let k_a count the retained single actors whose selected s requests
are blocked before grants. P determines t' and f', even when true
b is not determined by P.

Require nominal C^R_a >= (t'+f')/2-beta d except at a bounded
number of exceptional targets where s is added to Y_M. If s is not
in Y_M then k_a<=beta d. Thus the ordinary supply is enough by
j>3A, allowing 2B0 losses. When s belongs to Y_M, the helpers in
retained F give f' points up to the bounded spillover. The supply
after grants is at least
     f' + C^S_a - k_a + granted_at_a - 2B0.
It suffices that C^S_a>=q+m-f'+2B0 and that the reserve pays the
positive part of q+m-f'+2B0-C^S_a+k_a. The virtual coverage
C^S_a + (d-t')/2 and corresponding safety may therefore use a
threshold q+gamma d on nonpriority targets, for any fixed gamma>0
and large d. On sparse groups with no grants, the stronger nominal
lower bound C^S_a>=t'/2-beta d suffices except where explicit
recovery pricing is arranged. If the small inactive allowance of the
priority target has no slack, the corresponding Y_M designation must
be the only one globally, so the exact q+m-f' threshold suffices.
Other activated or undercovered targets have to be ruled out then.
If a grant covers more than one profile completion, it can be paid
once; summing the individual positive parts is an overestimate.

These are sufficient conditions on a single admissible full vector
of upper states and modes. They still leave a lower problem:
different missing groups must be made compatible while controlling
what gets disclosed to players in the missing sets. In particular a
mode at apparent M' is a visible variable to all labels in M',
not just to one label. The per-row assumption of the current selector
requires a separate justification in that setting.

# Obstruction to the automatic-hit lower game

The new observation in this section prevents the scheme above from
proving the desired result as stated. It applies to the lower
abstraction charging one point for any allowed local request.
It is not a theorem excluding the desired run in the actual hat game.

Take d=4q+2 sufficiently large and k a multiple of four of order log d,
with a sufficiently large constant. Use a group M of k absent labels,
and J the other d-k labels. Fix a structural profile with two pivot
labels, one per pivot, m+k helpers, and one single-private seat for
every other label in J. Allow all tags to have a common first pivot
label if necessary. The second pivot carries its own label too. This
is a far profile without spectators. Only the single-private actors
and helpers are relied upon.

For each programmed sign vector, a nonpivot i in J can tell from its
view whether its sign guess in that profile is correct. It knows the
programmed signs, its own visible modes, and the recovery data at
M plus i. These items do not require the state at M. Every observer
in M also sees those items, and the actual granting status at M.
The following argument is pointwise at every fixed state and raw
input. Let C_z be the outsiders with correct simulated sign for
program z; omit the pivots here. Let A_z be those also allowed.
We must have |A_z|>=q-k since the helper contribution is <=m+k.
Charge a full hit to a lower actor making such an allowed request.

It suffices to sample polynomially many sign programs on which every
outsider is right at most half the time. For the far-profile modes,
take a linear section of the simultaneous syndrome map onto its image
and sample uniformly on that image. Include both public groups if
needed. Every seat's direction toggles the endpoint of the unordered
edge, also under recovery preferences. Hence average |C_z|<=(d-k)/2.
The requests may contain further visible data from those signs.

Here is a lower-team policy guaranteeing q+1 in this abstraction.
Use no last seat. From the first two raw bits at the k observers
compute a public binary-vector syndrome w of length p=O(log d).
Break it into independent parts under formal uniform sampling.
One samples z, another samples 16 consecutive members of J by
choosing a nearly uniform cyclic starting point, and a final pair
samples a uniform two-bit guess. A starting point taken modulo |J|
from at least 1000|J| binary possibilities has total variation at
most 1/1000 from uniform.

All outsiders see w. Those outside the 16 selected seats play
ordinary checksum teams and guarantee floor((d-k-16)/4)=q-k/4-4.
A selected member of C_z makes its programmed request. Every other
selected member uses the sampled ordinary word at the first two
bits. Write W(w) for the number of allowed selected requests plus
the actual successes of the selected ordinary guesses. Every
observer can compute this whole table, since it sees the raw
outsider words and all relevant states. At every fixed state and
all fixed outsider words its mean is at least
   16 ((q-k)/(d-k) + 1/8 - 1/1000) > 5
for sufficiently large d.

To implement w, assign each observer an injective linear map from
its two raw bits to a two-dimensional subspace of F_2^p, and sum
all the mapped words. We may require every nonzero character to
be nonconstant on at least k/2 of the subspaces. Indeed independent
uniform subspaces have probability at least 3/4 of nonconstancy
for each such character, so the binomial tail and union bound work
for k>=32p. We can also take k>=192.

An observer's possible syndromes form a four-point affine line in
its direction. Its word guess can select any point on this line.
We require k/4+5-W(w) line selections at w. For any subset U of
the 2^p vertices the number of incident lines is at least
   k|U|/4 + (k/12) min(|U|, 2^p-|U|).
Indeed the graph of cliques on all these lines has nontrivial
Laplacian eigenvalues at least 2k by the character bound. So
at least k min(|U|,2^p-|U|) edges cross. A line meeting U in
l>0 vertices contributes 1-l/4 beyond the basic count, at least
l(4-l)/12. This proves the bound. The requested charges on U are
at most k|U|/4+16 min(|U|,2^p-|U|), since the global excess is
nonpositive. Hall's theorem with copies of each demand now chooses
the points, using a fixed order. Total score is at least q+1.

All of these choices are legal functions of the corresponding
visible data in the abstract lower game. The attack therefore cannot
be refuted by giving the adversary extra freedom to select a vector
of states after seeing the strategy. A successful forcing argument
using these masks must exploit restrictions on actual success at
granted requests beyond the automatic charge of one.

# Fair split of the exceptional nominations for large missing sets

Here is a finite upper rule which would avoid adaptive edits altogether at
large missing sets, subject to a stronger hypothesis on the lower lift.
Continue to remove the two pivots. Use b,t,f,j as above, h=|M|, and put
e=4q-2b-t-h. Then e>=0, f=m+b+h+e, and
    W=2f+t=4q+2m+h+e.
The number of distinct repeated labels is <=e. Fix the public seat order.
For each repeated label mark two seats carrying it. Write z_v for the
number of marks at v, so sum z_v<=2e. Deleting v can alter the private
counts of at most z_v other seats, since only labels occurring exactly
twice can become private.

Give F weight two, S weight one, and B weight zero. The ideal class of a
positive-weight seat is zero if its preceding weight is strictly less
than W/2 and one otherwise. The two classes have weight within two of
W/2. To predict its sign, a seat places itself in S, computes the other
roles after deletion, and predicts the sign giving total parity equal to
its own estimated class. For each possible new private label it also
declares a bit. Partition its estimated S seats of its own estimated
class in the public order into two halves with sizes differing by at most
one. Its declared bit is its own half. The bit and sign are functions
of visible data only. In particular the estimated role of the actor is
S in all these computations, including when the true actor is F.

A state at M specifies a coin c. For a true S actor v adding private
label i, grant its nomination iff the declared bit for i equals c.
Correct predictions at F score automatically. Then for E=e+1 the score
at any total parity and either c satisfies
    score >= W/4 - O(sqrt(E)).
To prove this, let u=ceil(sqrt(E)). Omit the <=2e/u seats with z_v>u.
For every other actor in R, the change in the sum of absolute differences
of weights upon deletion and reinsertion is at most 2z_v+1. Hence
the preceding weight minus half the total changes by at most 2u+1.
Only O(u) positive-weight seats are that close to the true cut.
For each specific remaining S actor v, the entire estimated S list of
each class differs from its ideal list at O(u) places. Indeed at most u
other roles change, and the same cut estimate applies to every other
unchanged S role for that calculation. Consequently the estimated rank
in the class and the length of the class both change by O(u). Only O(u)
S actors in each class are close enough to their respective half cuts
to give the wrong bit. The ideal count adds all F in the actual parity
class and at least half the S there minus one. This proves the estimate.

In particular there is a constant K=K(m) such that h+e>=K implies
at least q+m points. No bounded occurrence assumption on the tags and
no extra mode or exceptional recovery syndrome is needed in that range.
Applying the rule only in part of the range still requires checking
the join, since different actors have different apparent h and e.

## Lower hypothesis for a fixed fair coin

With a coin shared by all nominations at M, every fixed nomination gets
activated half the time. What would suffice at the lower test is that
for every i outside M, conditional on its entire visible data and all
other coins that could affect its two positions, the joint read of each
distinct pair, averaging over this hidden coin and private slot sampling,
is uniform. An approximate upper bound 1/4+o(1/d) for each word also
suffices. If a lower bidder can choose either a bit pair in the same
batch or one bit in another batch, both cases need that estimate.
A bound 1/2 upon grant and 1/4 otherwise by itself only gives 3/8.
A bound 1/2 upon grant and zero on suppression suffices for a single
specified guess, provided other lower decisions are unchanged. This
last provision is an issue when the suppression is chosen adaptively.

For instance if the two bits in each granted pair are one common fair
bit and denial makes them complements, the within-pair average is
uniform. For several pairs, using fresh independent fair bits per pair
also keeps all cross reads uniform, even with one common grant coin.
A single sign shared by many disjoint pairs would cause an obstruction.
Write X_l,Y_l for L disjoint bit pairs in {-1,1}, all 2L variables
pairwise uniform. For any random sign sigma on the same space,
    sum_l Pr[X_l=Y_l=sigma]
       = L/4 + E[sigma sum_l (X_l+Y_l)]/4
       <= L/4 + sqrt(2L)/4.
This excludes a fixed family of L>=3 disjoint pairs which are each both
equal to one common sign on an event of probability at least 1/2, even
if the events differ. The estimate does not apply to pairs selected by
an upper actor after seeing other data unless uniformity also holds
conditionally with those choices fixed. It pinpoints a requirement for
any strategy using newly independent signs or a different lifting law.

# A fresh-column baseline using paired label discounts

The weighted coin argument above would need repeated signs. This separate
lemma uses only column pairs selected afresh at a center outside two actors.
For a given center W of labels, allow its specified visible masks and,
at each i outside W, either no mask or masks selected by one fair bit
condition on that label. A pair of fresh positions is supplied on which
both candidate stacks are constant whenever all new labels meet these
individual conditions. Their two constants need not agree. In this
auxiliary game, paired actors with a common center score one point by
copy and complement of the other constant if both are supplied.

After the pivots, take exactly 4q label places, including dummy unused
places if necessary. Pair them publicly. Label i carries a hidden fair
bit xi_i. Each pair with both labels present discounts one of its labels
by the XOR of the two bits, orienting in the public order. A pair with
one label present discounts that label. Each discounted label marks the
first actor carrying it. Write A for all unmarked actors and z for the
number of pairs containing no present label. Then
    |A| >= 4q+m - (2q-z) = 2q+m+z.
Distinct marks on one actor improve this bound.

Deleting any collection of actors of A preserves the discounted labels
and all their marks exactly. Indeed each discounted label remains present
at its original first carrier. A selected label disappearing leaves its
discounted partner present, so that discount also persists. In particular
every actor in A can compute A. Pair it in seat order, ignoring a possible
leftover. A member of a pair can compute its partner and the center outside
those two actors. Each label i absent at the center that actually occurs
on one or both of those two actors was selected, and its partner is present
at the center. Specify the one bit of i that makes i selected given the
center partner bit. A label without a present partner is given no masks.
This is an honest product box, even when both actors carry a common label
and one actor carries several such labels. It covers every actual paired
occurrence. At this center the columns are chosen once, so there is no
common-sign requirement across different centers.

This gives floor((2q+m+z)/2) points, enough if z>=m. More generally if
u is the number of repeated marks on seats already marked by another
label, z+u>=m suffices. The unresolved near-minimal case has z+u<m
and needs <=m additional active actors, possibly spread over many
singleton-present label pairs.

The following restriction applies to any attempt to fix this by a
similar exact preservation of all active actor identities. Suppose on
arbitrary partial profiles one marks actors and deletion of any unmarked
actor preserves the entire remaining marked set. Then starting at a
maximal-mark profile, arbitrary successive deletions of unmarked actors
leave all those marks. In particular if many selected labels can be
deleted one at a time, the same maximal mark count persists through
many different numbers of missing labels. A replacement orientation
guaranteeing fewer marks when many labels are missing must either use
more information or allow some change to other actors' marking upon
deletion. Only finding the actual partner, as opposed to all active
actors, would suffice to use fresh paired centers.

# Compact ranks for a completely visible role list

Here each actual actor is F or S and knows all other roles exactly.
Some actors can be excluded in advance provided the remaining actors
know the excluded set. Every S carries one private fair bit. A fresh
box for a particular S may condition on that bit having a value
computed only from other actors. Within a matching edge between actors
v and w, it suffices if the threshold for v omits w and conversely.
Use two separate pairs of fresh columns, both centered outside v,w,
one for each actor. Each sees the other actor's first bit at the
partner's own column pair, so copy and complement works. The two
actor-specific predicates on the same potential label may differ.

On a fixed ordered block of actors, a profile is a word in {F,S0,S1}.
An S actor is selected when the parity of all S bits equals the parity
of its own rank within S in public order. All F actors are selected.
The selection threshold at an actor assuming itself S is determined
from the other actors only. Given the others, changing one's own letter
from F to S with the selected bit defines an edge. Bipartition the
graph of profiles by parity of the number s of S actors. At each
profile the outgoing degree is f, the number of F actors. Incoming
degree is the number of selected S actors, either floor(s/2) or
ceil(s/2). Therefore total degree D obeys
    f+floor(s/2) <= D <= f+ceil(s/2).
Apply the local bipartite list edge-coloring theorem of Borodin,
Kostochka and Woodall with each edge's list the first max(D,D')
positive integers, D and D' being its endpoint degrees. This gives
a proper coloring. A line at each actor has a unique edge and hence
a rank, determined by the others alone. At an actual profile all
selected ranks are distinct. They are at most f+ceil(s/2)+1, so there
are at most two holes in that interval. This proves rank compression
up to a constant without needing any actor to learn its own role.

For example take a fixed number g>=8 of public blocks of the same
length 2L. Assume roles, S masks and block assignments of all other
actors are truly known to each candidate. Every block has between L
and 2L selected actors. Bound all ranks by 2L+1, ignore 2L+1 and
group the rest in layers k=1,...,L using ranks k and k+L. Pair layers
(1,2), (3,4), etc., ignoring a possible last one. Compare with the
ideal interval [1,f+ceil(s/2)] at each block, using f and s of that
block. Ignore any pair of layers hit by an actual hole or overflow or
within distance two of any endpoint in the folded layer order. There
are O(g) bad pairs of layers, accounting for O(g^2) actors. Within a
good pair of layers each block contributes either two or four ranks.
All actors in that pair can compute this multiplicity vector and their
own ranks, since assuming self F changes their own endpoint by at most
one. A deterministic perfect pairing across blocks exists since the
total is even and no block holds more than half. For instance order
the ranks blockwise and pair opposite positions. Each endpoint knows
the actual identity at the other endpoint since that role block is
external. Both actor thresholds are computed on disjoint blocks, and
their center can reconstruct the two hypothetical ranks. The conditions
on a good pair yield one point. A rule can be filled on all other
views arbitrarily, following the same deterministic calculations and
using a fallback if the calculation fails. Thus
    score >= (sum f)/2 + (sum s)/4 - O(g^2).

This argument assumes exact knowledge of the other role data, also
inside one's own block. In the original mask profile such knowledge
can fail if omitting an actor exposes a new private label elsewhere.
In a discount version the omitted actor can similarly turn a complete
pair's partner into an apparent singleton. The rank lemma alone does
not control those changes.

# A two-step correction lemma for sparse ordinary overrides

This finite statement concerns assignment of ranks. Its hypotheses on the
information recorded by a state matter when applying it to actual tags.

Let d be large, L=(log d)^3 and K=C_0 L^2 for a fixed constant C_0>0.
There are n=O(d) named seats, finitely many states x with a rank h(x),
and a set A(x) of at least δd seats per state. Constants such as δ>0
are fixed independently of d. Each x has up to d^B tests, and a
constant number r of colors. A transition from x at a seat v outside
A(x) determines at most one state y=y_v(x). Require
    h(y)<h(x), A(x) ∪ {v} ⊆ A(y), |A(y) \ A(x)| ≤ B.
There are at most d^B predecessors of any state. Here B is constant.
All sums over v at x in the proof run over the defined transitions.
A test j specifies deterministic real coefficients b(x,j,v,c) bounded
in absolute value by B. One test j(c) at x is the designated test for
each color c. It is harmless to include zero tests.

Give each state an independent uniform permutation of its A(x) and
choose fixed disjoint intervals of ranks, one per color. In interval
c take its first k(x,c) ranks as the base selection, 0≤k(x,c)≤K.
The intervals must be long enough also for each correction below.
Put p(x,c)=k(x,c)/|A(x)|. Write I0(x,v,c) for the base membership
indicator. Define
    D(x,j)=Σ_{v,c} b(x,j,v,c) [I0(y_v,v,c)−p(y_v,c)].
For a designated test, round D(x,j(c)) to nearest integer to obtain
Δ(x,c), then clip at ±M, where
    M=ceil(C_1[√(K log d)+log d]).
Take the first k(x,c)+Δ(x,c) ranks of interval c as the final selection,
with indicator I(x,v,c). Assume k≥M for all nonzero designated tests,
so both signs are feasible. The interval length k+M suffices. For a
zero designated test Δ=0 and the base interval alone suffices.

For C_1 large enough there exist simultaneous permutations such that
all tests at all states satisfy
    |D(x,j)|≤M−1,
    |Σ_{v,c} b(x,j,v,c)[I(y_v,v,c)−I0(y_v,v,c)]|
        = O(√(M log d)+log d) = o(L).
In particular the actual inherited deviations in all designated tests
are canceled by the corresponding local counts Δ to error o(L). One
can reverse signs by including them in b. No global bound on the
number of states is required.

Proof. First, at x the random summands of D can be grouped by y.
Each group uses at most B seats, since each v giving y belongs to
A(y) \ A(x). Groups are independent and centered, bounded by a constant,
and have total variance O(K) by the bound p≤K/(δd). Bernstein gives
failure probability d^(−T) for the first bound at any fixed test,
for an arbitrarily large fixed T by choosing C_1 sufficiently large.

Next consider the drift
    R=Σ_{v,c} b(x,j,v,c) D(y_v,j(c))/|A(y_v)|.
On expansion this uses centered membership indicators at states z
two transitions below x. All paths to a fixed z use two different
seats of A(z) \ A(x), of size ≤2B, and each ordered pair determines
the path. Thus each z group has absolute value O(1/d). There are
O(d²) groups and they are independent and centered. Hoeffding gives
|R|≤C_2√log d except with probability d^(−T). When all relevant base
bounds hold there is no clipping, and replacing D by Δ in R changes
it by O(1) due to rounding.

Finally, consider
    Σ_{v,c} b(x,j,v,c)
        [I(y_v,v,c)−I0(y_v,v,c)−Δ(y_v,c)/|A(y_v)|].
Expose all permutations at distance one or two below x in increasing
rank h. At exposure of y every Δ(y,c) is known conditionally, and
the permutation of y is fresh. The grouped summand involving y has
conditional mean zero, is bounded by a constant, and has conditional
variance O(M/d), because the chance any specified membership changes
is at most M/(δd). The sum of these bounds over groups is O(M).
The martingale Bernstein inequality gives absolute value at most
C_3(√(M log d)+log d) except with probability d^(−T). This estimate
uses the clipped definition without any conditioning on earlier
success events. Adding the drift proves the claimed estimate when
the events hold.

All three bad events for one test depend only on permutations at
distance one or two below x. Their dependency degree is polynomial
in d by the bounds on predecessors, transitions and number of tests.
Take T above that exponent by at least two. The symmetric Lovász
local lemma gives the simultaneous conclusion.

For an application to a graph of tags of size at most two, A consists
of actors carrying two globally private labels. Forget identities of
those private labels and their bits. At v outside A, erase its tag
and restore it as two anonymous private labels, when enough labels
are available. The number h of absent labels strictly decreases:
v lost at most one private label. The set A gains v and at most two
others, because only labels on the erased tag can become private.
Provided the state retains full tags of the other seats, the possible
preimages cost only a polynomial in d. At most two additional seats
need their anonymous labels restored by name, all restored tags and
bits have bounded size, and v has only O(d²) possible old tags.
The same bound applies in a channel where all changed seats are
outside a public block J and the state records only the support of
tags in J and their bits, unchanged on every transition. In this
projection A is restricted to seats outside J. A test must then be
determined entirely by that projected state. Truncating multiplicity
data at different depths in different states of the same channel
does not automatically have this property.

## Two extensions, including sums over deleted singleton labels

The sampling set A(x) may be any subset of size at least δd of a
larger set C(x), with monotonicity required only for C. Require each
transition to have v outside C(x) and in A(y), together with
C(x) ∪ {v} ⊆ C(y) and |C(y) \ C(x)|≤B. In the proof replace A by C
only in the path multiplicity arguments. This covers assigning one
of several possible channels to each seat by a rank rule that need
not preserve its previous assignments upon insertion.

Allow now an extra family of lists indexed by x, polynomially many
per x, of at most O(d) states y_i with one coefficient a_i and test
j_i at each, |a_i|≤B. Require that each y occurs among polynomially
many such lists. For any single list and fixed state z, suppose that
the paths y_i→z used by its tests contain only O(1) pairs (i,v), where
v specifies a transition from y_i. Then simultaneously we can require
    | d^(-1) Σ_i a_i D(y_i,j_i) | = O(√log d).
Indeed on expansion every z contributes a centered independent group
bounded in absolute value by O(1/d), and there are O(d²) groups as
for R. The extra polynomial multiplicities preserve the same proof
by Hoeffding and the local lemma. Rounding the D terms costs O(1).

For example in a channel J recording its residual support U_J, use
the list formed by erasing one label i of bit b from U_J. If every
transition used in D is at an external survivor of the greedy matching,
and preserves the remaining residual support of J, the states z retain
the different U_J \ {i} and hence determine i in each list. This gives
the needed bounded multiplicity, and the inverse operation on lists
has polynomially many choices by filling i and its bit. The estimate
applies simultaneously over all other permitted projected supports,
including the changes of matched contacts appearing in an iterated
deletion formula. Restricting the sum to the actual global singleton
labels at J costs O(M/d) times the number of repeated or cross-block
residual labels removed, by the simultaneous bound on D.

## Disjoint assignment of ordinary channels

Use G fixed public blocks L of size at most 2d/G, with G large. After
the greedy matching of b≥δd two-label seats, let b_L count those in L
and let U_L be the set of all residual labels present in L, including
ones present also elsewhere. A block J is eligible when
    |J|−b_J−|U_J| ≥ δ' d
for a small fixed δ'>0. If the number of globally repeated labels is
at most κd for κ small enough, and the residual universe has at most
n−2b+O(1) labels, there are at least two eligible blocks. Indeed the
sum of these lower bounds on local free seats is at least
b−(G−1)κd−O(1), while a single block has size at most 2d/G.
Choose G first large, then κ and δ' small relative to δ and G.

At a seat v in L hypothesizing two private labels, restore v to the
greedy matching and use v's public rank among the matched seats of L
to select cyclically among the eligible blocks J≠L. For an actual
two-private-label seat this computes the correct assignment. Each
eligible J receives at least
    (b−b_J)/(G−1) − G − κd
genuine two-private-label seats, since every matched seat without
two globally private labels uses at least one globally repeated label
and those matched labels are disjoint. Thus its permutation set is
large. For a true high survivor v, deleting v leaves the greedy list
unchanged. Restoring v as an isolated edge adds only v to that list
and preserves U_J for every J≠L. Hence the set of eligible choices
for this hypothetical assignment is unchanged as well. This uses
|U_J| inclusive of cross-block labels, even if high scoring treats the
same labels as locally free. A channel projection needs the greedy
list and all outside-J tags plus the relevant J support data. This
argument does not control hypothetical deletion of a non-isolated
matched actor, which may instead change the subsequent greedy list.

# Sparse ordinary guesses for a large matching, using later blocks only

This section replaces the earlier tentative channel assignments. It uses
the elementary bound in work/first_low_roles.md and the signed correction
lemma (21)–(26) of work/run_priority.md. All asymptotics are for large d.
It establishes the large-matching estimate away from an imbalance and
explains the required joins. It does not assert the forcing lift.

## Set-up and statement

Use N=O(d) actors and D=O(d) labels, N≥D. Each actor has a tag of size
at most two. Each present label has one bit, shared by all its carriers.
All data except the actor's own tag and its unseen bits are visible. Let
h be the absent count and e the number of labels occurring at least twice.
Discard greedily in the public order every actor with two labels not
yet covered, putting both labels into the covered set W. Write b for
the discard count.

A survivor has at most one residual label. Call the survivor S if it
has a globally private label, F otherwise. Write s and f for these
counts, c for the number of distinct globally repeated residual labels
outside W, and a for the number of actors carrying two globally private
labels. The latter actors are necessarily discarded. We have
    f+s+b=N, 2b+s+c=D−h, f−b=N−D+h+c, b−a≤e.
The high guesses are those using a common pair for each completion bit
u, with W fixed and all holes filled by u. Every survivor sees the same
W. An S actor needs u equal to its private bit. An F actor can use
either u. A credited high guess also requires the actor's parity choice
t to equal the successful parity τ_u. The two values τ_0,τ_1 are
arbitrary. Ordinary guesses are made at two fixed public positions,
and an actor may target any one of four values z of the total binary
pair checksum. For actual checksum z*, exactly those targeting z*
are credited on their ordinary action. This uses no box eligibility.

Fix β>0 and regard N/d,D/d as bounded. Use G fixed public consecutive
blocks A, each of size at most βd/8, scanning the blocks in order.
Choose positive δ very small compared to β/G and κ sufficiently small
compared to δ and G. Set
    L=(log d)^3, K=L², M=C_M√(K log d),
    P_h=min((h+1)L,K)/d for h≥0, and P_h=0 for h<0.
Write block counts with subscripts. Suppose
    b≥βd, e≤2κd, max_A (b_A−f_A) ≤ T,    T=o(d/L).
The proof also permits T=εd/L for sufficiently small fixed ε.

There is one rule working on all such profiles, with credited total
for every z*,τ_0,τ_1 at least
    N/2−D/4 + γ(L+h+c) − O(K(N−D)/d)                         (A)
for a fixed γ>0. In particular when N=4q+m−a_0 and D=4q−2a_0−r
after preliminary large-tag removals this is
    q + m/2 + r/8 + γ'(L+h+c)
for large d, since N−D=m+a_0+r≤m+2r and m is fixed.
At all profiles the number of ordinary guesses and additional changes
to the original high actions is O(K). This last crude count uses the
bounded fallback conventions below and does not require the assumptions
for (A).

## Baseline high actions and what a channel sees

Write c_A for the number of repeated residual labels confined to block A.
Ignore all labels originally shared across blocks when calculating the
local high roles, and use the survivors of A in the elementary common
column rule with k=2. This can be done on the true greedy list because
every survivor sees that list on omission. A label originally shared
between blocks is either in W or is globally repeated outside W, hence
contributes no S. The local S,F classes are exactly the global ones
restricted to survivors of A. The columns used by actual high guesses
are always the global pair with center W and all its visible bits.

At v let E_v be the original high eligibility (zero on discards), and
let u_v,t_v be the original high choices with arbitrary dummy values
on discards. Let Q_v=E_v 1[t_v=τ_{u_v}]. From the separate F and S
bounds in the elementary lemma, for every pair of successful parities,
    Σ_{v∈F_A} Q_v ≥ f_A/2−O(1),
    Σ_{v∈S_A} Q_v ≥ s_A/4−c_A/8−O(1).
Thus Σ_v Q_v≥N/2−D/4+h/4+c/8−O(G), since Σc_A≤c.

A channel J helps only blocks A preceding J. Its projected state X
records the full graph of tags and label bits outside J, and the set
T_J of all labels present in J with their bits. It need not record the
matching within J. Exterior actors with two globally private labels
are marked as such without the names and bits of those two labels.
The omitted names are immaterial to all calculations below. One may
use two fresh anonymous placeholders per such actor, counted against
D. The full data in blocks through A determine their part of the
greedy list. A residual label seen there and absent outside A will
not be covered later. Every label shared by A with another block is
ignored in the calculation of the local high roles. Therefore all
u_v,t_v,E_v,Q_v in A are determined by X for A<J, with τ fixed.
The same holds after inserting any specified earlier actor as a fresh
two-private-label tag whenever the visible missing count permits this.
This direction of the channel avoids any dependence on the possibly
unknown matching changes within J.

## Assigning earlier actors to later helpers

Let k_J=|T_J|, let a'_J count actors whose two labels are both unique
within J, and put g_J=|J|−k_J+a'_J. As in the availability calculation
in work/run_priority.md, g_J is at most the number of survivors of J
minus the number of distinct residual labels there. It satisfies
    g_J ≥ f_J−C e.
Indeed k_J≤2b_J+s_J+e, since every other label present in J is
globally repeated, and a'_J≥a_J≥b_J−e. In this inequality a globally
private label on a non-isolated discarded actor is counted within
the 2b_J term. One insertion or omission changes the g vector by at
most five in ℓ¹.

For each A put
    w_J=(g_J−4δd)_+, W_A=Σ_{J>A} w_J,
    λ_A=clip(W_A/(δd)−1,0,1),  φ(a)=clip(a/(δd)−1,0,1).
When W_A>δd divide the public ranks in A into consecutive intervals
of lengths proportional to w_J for J>A, rounding cumulative endpoints
down. Assign each actor in A to the resulting J. Otherwise no primary
flags are used in A. In every actual primary calculation at v∈A only
the g's of later blocks are used, so these assignments are exact for
v. We will also evaluate the protocol at auxiliary integer vectors g,
held as parameters rather than part of any random key.

When b≥βd and max(b_A−f_A)≤T, at least two blocks have b_A≥βd/(2G)
by the upper bound on block sizes. In each, a_A≥b_A−e and
g_A≥b_A−T−Ce. Thus for δ and κ small in the stated order there is
an earlier A with a_A≥βd/(3G) and λ_A=φ(a_A)=1. This supplies a
linear number of two-private-label actors operating at full rate.

## Primary ordinary choices

Let r_v∈{0,1,2} be the actual number of globally private labels on v.
Write X[v] for the projection with v's tag replaced by two fresh private
labels. This is known to v, including h_v=h−2+r_v. If h_v<0 no
ordinary choice is allowed at v. In particular X[v]=X for a true
two-private-label actor. The count a_A(X[v]) differs from a_A(X) by at
most three, since only the two removed labels can become private at
someone else's position.

At v∈A assigned to J, take a primary ordinary guess with probability
    p_v=λ_A φ(a_A(X[v])) P_{h_v}.
Use probability zero on an unassigned actor. The random key is
(J,v,X[v]) alone, giving an independent uniform threshold and an
independent uniform checksum target for each key. In particular it
does not contain the vector g. This is an existence argument for a
single deterministic table. For the chosen tables put
    Z_{v,z}=1[v takes the primary action targeting z]−p_v/4,
    Z_v=Σ_z Z_{v,z}.
For a fixed profile these variables are centered and independent
across v. In the following sums use the g assignments of the indicated
projected state and parameter. Define
    B_{A,J,z}(X;g) = Σ_{v∈A assigned J} (E_v Z_v/2−Z_{v,z}),
    D_{J,u}(X;g) = ½ Σ_{A<J} Σ_{v∈A assigned J}
                         E_v 1[u_v=u] (−1)^{t_v} Z_v .
These are computed on the projection for J. At any true profile, the
total centered primary score change relative to the original actions
is exactly
    Σ_v (Z_{v,z*}−Q_v Z_v)
      = −Σ_{A,J}B_{A,J,z*} − Σ_{J,u}(−1)^{τ_u} D_{J,u}.       (B)
In particular no sign correction is involved in the coefficient of
the raw checksum.

## Simultaneous primitive estimates

Call a label internal if present in J and absent outside J. Write X−i
for erasing an internal label i from T_J. On ideal deletion of a
globally private residual label in J with its contacts retained this
is exactly the projected change.

The following bounds hold simultaneously for a choice of all primitive
keys, uniformly in projected states, all integer parameters g in the
bounded ranges above, and the finitely many blocks and target values.
Here C_M is sufficiently large depending only on fixed parameters.

1. Absolute values of all B,D are at most M, and at most O(K) primary
   flags are selected in total. Changing g by bounded ℓ¹ distance
   changes B and D by O(log d) at every projection.

2. Uniformly over any two subsets I,I' of the internal labels,
       |Σ_{i∈I,j∈I',i≠j} D_{J,u}(X−i−j;g)| ≤ d^1.9.            (C)
   This is the two-deletion estimate for the variant of the signed
   correction lemma using R D−R B R D, where B in that expression
   denotes the singleton summation operator of work/run_priority.md,
   not the raw-checksum array here.

3. For A<J and z, and for θ_v=1 or θ_v=Q_v at either successful
   parity pair, we have
       |Σ_v θ_v B_{A,J,z}(X[v];g) / max(δd/2,a_A(X[v]))|
                    ≤ C√log d.                                 (D)
   Here v runs through actors in A with fewer than two private labels
   and h_v≥0. Only the g parameters of blocks later than A enter this
   formula. They are unaffected by any of these exterior replacements.

Proof of these estimates. At each fixed state and parameter the
centered summands in a B or D test are independent over actors,
bounded, with total variance O(K). Bernstein suffices for assertion 1
and for the total number of primary flags, summed over channels.
For the continuity assertion, whenever both assignments are used,
their interval boundaries move by O(1) seats, since W_A≥δd and
the perturbation is bounded. At all other seats, changing λ_A by
O(1/d) changes the threshold by O(K/d²), with the same key. Thus
the expected number of changed flags is O(K/d) on this part, and
the deterministic centering changes in total by O(K/d). If W_A
crosses its cutoff, all active probabilities there are O(K/d²)
instead. A tail bound at C log d suffices in all cases.

For (C), different unordered pairs {i,j} give disjoint families of
keys since every exterior operation preserves the remaining T_J.
For each fixed pair different actors use independent keys. An ordered
pair and its reversal can be grouped at cost at most two. Thus the
centered sum is a sum of independent bounded variables of total
variance O(d²K). Bernstein bounds its failure probability by
exp(−Ω(d^1.8/K)), even before the union over at most 4^D possible
choices of I,I'. Make a single bad event for failure at any such
subsets for a given X,g,J,u.

For (D) expand into primitive variables at keys
    (J,w,(X[v])[w]),     v,w∈A.
The projection in that key has a set of exterior two-private-label
actors containing the corresponding initial set as well as v and w.
Restoring either actor as a private pair adds at most three positions
to this set, and never removes one. Since v was outside the initial
set, at most six possible v's can occur at a given key, and w is
specified there. This works also if w=v or w was originally a private
pair. The independent centered groups by key are bounded by O(1/d)
each, and number O(d²). Hoeffding proves the asserted bound.

Finally all these events have polynomial dependency degree. Each uses
only polynomially many keys even for the grouped event (C). Inverting
a replacement of an exterior tag at a specified position costs
polynomially many choices of its old tag and bits, and of the old
names and bits on at most two further pairs that became anonymous.
Previously anonymous pairs have no stored names. Restoring one or two
deleted internal labels costs polynomially many choices. There are
only a fixed number of these operations, polynomially many parameter
and actor choices, and no requirement to recover the actual interior
of J. The symmetric local lemma proves simultaneous existence by
choosing all tail constants sufficiently large.

## Ordinary corrections on apparent two-private-label lines

Now keep the primary table fixed. Let R=C_R M/d, with C_R sufficiently
large depending on G and δ. At a seat v in A, let h_v be the number
of unseen labels on its observed line minus two. If h_v<0 no ordinary
guess is used. Otherwise, when the primary action was not selected,
take an ordinary guess at each target z with additional probability
    R + Σ_{J>A} B_{A,J,z}(X_J[v];g)
                      / max(δd/2,a_A(X_J[v])).                  (E)
Here X_J denotes the appropriate projection. Only g components in
later blocks are used. These numbers are nonnegative by assertion 1
and their sum over z is O(M/d). They are computed by inserting
v as a fresh private pair and are therefore known to v. In particular
it is immaterial that v may actually be a non-isolated matched actor
whose omission changes the later greedy list within J.

For v a true private pair in A, X_J[v]=X_J. If a_A<δd/2 then all
B_{A,J,z} vanish because every a_A(X[w])≤a_A+3<δd. Otherwise the
sum of the signed increments in (E) over true private pairs is exactly
Σ_{J>A} B_{A,J,z}. These actors lose no credited high action. For the
remaining v, the expected signed change in the score for fixed z*,τ
is bounded by O(√log d) in total, by (D) applied at θ_v=1 to the
z* term and at θ_v=Q_v to every term. This accounts also for the
possible loss of the original high guess.

## Signed high corrections and deterministic realization

Use the signed high rule of work/run_priority.md, with the two-deletion
variant, at each donor block J for the array D_{J,u} in (B). Its
support hypothesis holds because the array uses the data in J only
through T_J, with the integer parameters g held fixed. Its double
singleton summation estimate is (C), and the sup bound is M. The
carrier sets of J contacts in W on its survivors involve at most e
distinct labels. The mixed contact deletions and ideal singleton
deletions are all permitted projections. The number f_J of true F
donors is at least g_J. For small f_J all the D terms vanish, since
the channel requires g_J>4δd, and a bounded estimation error in g
does not affect this cutoff conclusion. At fixed true g the signed
contribution is
    Σ_{J,u} (−1)^{τ_u} D_{J,u} + o(L)+O(c M/d).
Inserting oneself as empty may change g by a bounded amount. Using
that vector as a fixed parameter throughout the donor calculation
costs O(log d) in the aggregate by the continuity assertion in 1
and the bounded operator norm of the signed correction on these
contact-deletion arrays. The loss from exceptional residual-repeat
donors is O(c M/d) as in (26).

The unsigned part of this rule redirects a fixed probability
R'=C' M/d, uniformly over the four high actions (u,t), contributing
R'/2 at F and R'/4 at S in place of R'Q_v. Use the additional ordinary
and high action probabilities disjointly, keeping the original high
guess on all remaining mass. Their total additional probability is
O(M/d) on each line. All such redirects are skipped on a line already
using the primary action, which costs O(K M/d)=o(1) in the aggregate.
For the base contribution use (B), and for the extra ordinary choices
use (D) and (E). The two sets of signed corrections cancel (B).
This leaves only the ordinary mean rates p_v+4R 1[h_v≥0] and the
uniform high redirect, to the indicated error.

To realize the additional choices use independent coins indexed by
the seat and the full observed tag-and-bit profile, after fixing all
primary choices. Clip invalid out-of-domain donor probabilities to a
no-change fallback off the required regime. For a fixed profile, fixed
ordinary target and high parities, the variance is O(M) for both the
credited total and the number of redirects. Every such key extends to
only polynomially many profiles by specifying one tag of size at most
two and its bits. Thus Bernstein and the local lemma give simultaneous
error O(√(M log d)+log d)=o(L). This also proves the crude O(K) bound
on total changes at all profiles, by imposing the count estimates
regardless of eligibility for the sharper score bound.

## The deterministic mean

Replace the ordinary rate on every v∈A with r_v=i by
    p_{A,i}=λ_A φ(a_A) P_{h−2+i} + 4R 1[h−2+i≥0].
This costs O(K/d)=o(1) in total by the Lipschitz bound on φ and the
change of a_A by at most three. The rates are nondecreasing in i and
O(K/d). Every nominal survivor retains a coefficient 1−p_{A,i}−R'
on its original high action, which is positive for large d. Applying
the separate F and S bounds gives the following contributions.
The F actors give at least
    f_A/2 − f_A p_{A,0}/4 − O(1).
The S actors give at least
    s_A/4 − c_A/8 − O(1).
The b_A matched actors give at least
    b_A p_{A,0}/4 + a_A (p_{A,2}−p_{A,0})/4.
Here the first term for matched actors uses the ordinary actions of
all non-isolated matches, even if deleting one of those actors can
change the remainder of the greedy matching. Their expectation is
available because the primary choices in A never require the hidden
interior of any later J.

The negative block imbalance terms are bounded by
    C K/d Σ_A(f_A−b_A)_+ ≤ C K/d (N−D+h+c+GT).
If h≤L/2, the block with a_A≥βd/(3G) and both weights one gives
at least βL/(12G) from the positive slope term, since P_h−P_{h−2}
is at least L/d throughout that range. If h>L/2, the existing h/4
surplus supplies a positive multiple of L. Since K=L² and T=o(d/L),
the term C K G T/d is o(L), and the same term for T=εd/L consumes
an arbitrarily small fixed multiple of L by choice of ε. The cM/d
errors and the K(h+c)/d term are o(h+c). Combining these bounds with
the earlier o(L) errors proves (A) with the indicated N−D correction.
