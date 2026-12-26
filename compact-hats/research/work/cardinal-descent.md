# Descent for the centered junta inequality

Let P_x(y) ≤ Q_y(x), where x in 2^I and y in 2^J, and each function of
the argument in parentheses is a centered junta of at most d variables with
values in a fixed finite alphabet. No dependence on the indexing
parameter is assumed regular. The aim is equality everywhere. A minimal
counterexample, if any, has size κ=max(|I|,|J|)>ℵ₀.

## A uniformly bounded number of sections

Any jointly finite Boolean-cube function with values in a finite set V,
Walsh degree ≤D, depends on a bounded number of positions N(V,D).
Indeed nonzero coefficients are fair averages with signs, but for a
top-degree support the coefficient is the average over only those
bits with other variables set to arbitrary constants. Alternatively, a
nonzero first derivative has support of relative size ≥2^{−(D−1)}
(by induction on degree), and norm at least a fixed positive constant
on its support. The sum of its squared norms is at most D times the
squared norm of the function. Thus there is a uniform bound.

Given a finite list of y's, let S₀ consist of their Q supports. We aim for a
bound of 2^{N(V,2d)} different Q_y's on this list. This suffices, since
finitely many distinct Q_y's involve a fixed finite set A of variables.
Then, for any x, average P over replacing the bits in A in every way. This
gives a continuous function with zero integral in y dominated by zero at
each y, hence identically zero. Equality in each summand follows.

## Lower decisions

A decision (c,P) is an assignment c on <κ positions of I and a centered
allowed lower junta P for which P(y) ≤ Q_y(x) for every y and every x
extending c. Every assignment of <κ positions has an extension giving
a decision. For each possible P the set of suitable x is closed, and
these ≤κ many closed sets cover the whole cube. Recursively over the
cover, if the current assignment is not already sufficient, add finitely
many bits avoiding that closed set. A union avoiding every member is
impossible. This step includes singular κ.

## Eliminating a failed projection

For a centered candidate R on I (allowed tables include partial fair
averages of the upper tables), call y bad for R if some decision (c,P)
satisfies P(y)>min_{x extending c}R(x). Such a failure has a witness
on a pattern of at most d coordinates in J, with a particular decision.

Given an infinite cardinal τ and ≤τ candidates, a protected set of
≤τ bits in J, and b=2d, we can restrict the Y cube by substitutions
on disjoint uniformly bounded finite blocks outside the protected set.
The resulting bit functions have uniformly bounded arities and are b-wise
independent fair bits on a new cube. For each candidate choose ≤τ
witnesses such that every point of this restricted cube bad for that
candidate satisfies one of the chosen witnesses.

Indeed close the protected set T countably many times as follows. For
each candidate and each finite pattern p on the current T, consider
witness patterns p∪r with r outside T and nonempty. If a maximal
pairwise disjoint family (by domains of r) has size ≤τ, include all its
domains in the next T. At the end |T|≤τ. Choose a witness for every
available pattern wholly in T. If p∪r is available with r outside
the final T and nonempty, there are >τ pairwise disjoint alternatives
outside T, by maximality at a stage containing p. For each (R,p) with
such alternatives choose a bounded finite number of them of equal size,
all with mutually disjoint outside domains across all requirements.
Impose that at least one of the selected r's holds, independently on
each block. For prescribed patterns of length t≤d take M copies.
One way to code them is to take M linear t-tuples in h independent
uniform bits whose component linear forms are b-wise independent, and
whose affine shifts hit the requested t-bit vector in at least one
tuple at every input. Choose h large and M=h². Independent random
linear forms fail b-wise independence with probability at most
sum_{i=1}^b binom(tM,i)2^{-h}. For any successful choice, independent
uniform shifts miss the required pattern somewhere with probability
at most 2^h(1−2^{-t})^M. Both bounds are <1 for sufficiently large h.
No choice of the input can therefore omit all witnesses. The blocks
are disjoint from earlier protected bits and from one another.

## Regular descent

If κ is uncountable regular, form S₀ ⊂ ... ⊂ S_{d+1} in I, all of size
<κ. At stage j apply the preceding construction to all candidates supported
on S_j, protecting earlier blocks. Put in S_{j+1} the domains of all
selected decisions together with S_j. This is the only use of regularity.
On the final restricted cube Y*, for each y, some j≤d has no Q_y
coordinate in S_{j+1} minus S_j. Let R_y be Q_y averaged off S_j.
Then y cannot be bad for R_y. Otherwise a selected decision witnesses it,
and its domain lies in S_{j+1}. At a minimizer of R_y compatible with
this decision, average the remaining unconstrained Q_y bits. This
contradicts the decision inequality.

Write S=S_{d+1}. For p in 2^S choose a decision extending p, with lower
function P^p. For every y in the restricted cube, P^p(y)≤R_y(p).
These functions are centered juntas, with a new uniform arity bound
after substitution. Apply induction on the smaller side |S|. When the
other side is too large, use projection of the closed cover of the Y*
cube by the sets where each candidate upper dominates all the P^p.
There are ≤max(ℵ₀,|S|) such upper functions. The projection lemma makes
each fiber lie in some one such set. Average P^p over the fiber and
apply induction on the two small cubes. Equality lifts first throughout
each fiber (full support and domination), then to the selected R_y
by centering in p. Thus P^p(y)=R_y(p) on Y*.

## Lifting the finite bound

Partition S by the bit vectors of any finite collection of p's. Allow
arbitrary independent bits z on these finitely many cells, and denote
the resulting stacks by p_z. The function G(z,y)=P^{p_z}(y) is jointly
finite. On Y* its z-degree is ≤d. Every higher z-coefficient is a
linear combination of d-juntas on Y, so its squared norm is unchanged
on Y* by 2d-wise independence. It vanishes identically. Thus G has
total degree ≤2d on the full cube. The uniform bound from the first
paragraph applies to G, so at most 2^N distinct P^p occur in any
finite list. Consequently the whole family P^p is finite. Distinct
P^p remain distinct on the restricted cube, by preservation of their
squared distances. Choose finitely many restricted y's distinguishing
them, one for each pair. Thus the map p↦P^p is determined by the
finitely many supports of the R_y's at these samples. The average in p
of P^p is zero on the restricted cube, hence also on the full cube by
the same squared norm argument. For each of the original listed y's,
P^p(y)≤Q_y(p) as supp(Q_y)⊂S. Both sides are centered in p, hence
equal everywhere. Since finitely many P^p have total support bounded
by d·2^N, at most 2^{d·2^N} different Q_y's can occur on the list.
