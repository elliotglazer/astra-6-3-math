A route to the singular step in cardinal-descent.md

Given S of size <κ, project the X decisions c to assignments x on S,
extending each c by any bits on S consistent with it, retaining all
possible extensions. Give each row a rank α<θ=cf κ by domain size of
the original c. For each threshold r among finitely many averages of
upper tables, record (x,v,α) where v is the finite Y-pattern of width
≤d on which P>r. Need the following statement.

Rank compression. For arbitrary D of triples (x,v,α) as above, and
positive b, construct independent b-wise fair bounded-arity
parametrizations X*,Y* and a cutoff α*<θ. For every u of width ≤d on S
and y in Y*, if there is an (x,v,α) in D with x in X*, u⊂x, v⊂y,
then there is an (x',v',α') in D with u⊂x', v'⊂y and α'≤α*.
No condition x'∈X* in the conclusion. Equivalently define early
neighbors N_u^α={v:∃x⊃u (x,v,α')∈D, α'≤α}.
A candidate u is bad at rank α (relative to chosen X*,Y*) when some
surviving triple and y witness the hypothesis but y misses all early
neighbors. Bad families decrease as restrictions are applied or α rises.

If rank compression holds, stage j of the descent can restrict X on S_j
as well as Y. For R=Q|S_j, any surviving decision violating inequality,
at the actual x|S_j rather than the minimum, gives a rank-bounded
witness with u fixing its input on support of R. Use the regular proof's
witness lemma to thin all rank-bounded witnesses to <κ many. Thus
S_{j+1} small even for singular. Iteration over finitely many
substitutions is harmless with increased independence level at later
steps. Need lifting through the X restriction too, via 2d-wise
norm preservation (start with protected initial Q supports or count
distinct restrictions directly).

New finite trick. Given any h, can design a b-wise fair finite block
forcing that for ANY h input assignments there is one target pattern
satisfied by all h outputs simultaneously. Same random affine proof,
using probability ≥2^{−th} that t affine forms give prescribed values
at h inputs (the constant pattern is consistent). In particular, for
M disjoint u's there is an X block forcing each x to hit at least one.
For K disjoint v's there is a Y block forcing any M y's to hit one
common v. If K previous rows with those v's each hit one of the
u's, not all M u's can be bad after that Y block. Choose one bad y
for each u. One v is hit by all of them, contradicting its own row.

If λ=max(|S|,θ) regular >θ, then one may greedily service all
groups of M disjoint u's having ≥λ disjoint low v alternatives at one
fixed low rank. Remaining groups are sparse in v. If at every cutoff
there are arbitrarily fresh groups of u's whose low v alternatives can
be covered by <λ many Y coordinates, choose cofinally many disjoint
such groups. Force X to hit one in each group. All surviving rows now
have v touching a common <λ set of positions. Need recurse on the
universe of labels, including λ=θ and singular λ. Also exploit symmetry
that for fixed v, high u's failing due just to this v can be excluded
by hitting cofinally many disjoint such u's on X or reducing u-width.

