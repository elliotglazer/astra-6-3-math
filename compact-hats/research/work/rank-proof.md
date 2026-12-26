# Rank compression (proof found)

A change of variables (code) on a cube substitutes a new independent cube,
so each original bit depends on boundedly many new bits and each new bit
is read by boundedly many old bits. The finite bounds can depend on the
whole construction. Any b original output bits must be fair independent.
Such changes compose by requiring enough independence at the next change.
Domains are sets, allow dummy bits. Always choose input cardinal ≤max(size
of original, ℵ₀) and finite for finite.

Lemma. Let I,J arbitrary, d,b finite positive. Let A be a finite product
of infinite regular cardinals with product order (also allow singleton).
Let D be ANY relation of triples (x,v,a) where x∈2^I, v a pattern on
≤d bits of J, and a∈A. There are separate b-wise codes X*,Y* and cutoff
a*∈A such that for every pattern u of width ≤d on I, every x∈X*,y∈Y*,
if u⊂x and there is (x,v,a)∈D with v⊂y, then there is
(x',v',a')∈D with u⊂x',v'⊂y,a'≤a*. No requirement x'∈X*.

Pattern reduction lemma: for at most τ (finite or infinite) families of
Y patterns of bounded finite width, after a b-wise code, select ≤τ
(infinite) or finitely many (finite) witnesses in total so on image any
active family has an active selected witness. For infinite τ we can
project patterns to T⊂J size ≤τ such that for each family on the new
image even the projection of a pattern of that family implies some full
pattern of that family is matched. T left free from encodings. Proof as
in descent-body. For finite families process a finite number one by one,
translating through prior code. For one family if enough disjoint patterns
force at least one. Otherwise fix finite transversal, work off root given
each of finitely many patterns on root and use induction in width (need
uniform arity increase across root cases handled by restricting first to
all residual families as a finite collection, see variant below). Alternative
finite-family proof: process all with infinite matchings, reserve finite
disjoint blocks; all others have finite common transversal. Declare
transversal and all reserved coordinates protected. Group remaining patterns
by their restriction there, residual widths strictly smaller. Use induction
once on all residual families off protected. Good.

Prove rank lemma by induction on |I|=λ (all finite b,d,products).
Finite λ immediate by finite witness reduction for each of finitely
many u, then take a common upper bound of selected ranks. For infinite
λ first prove normalized problem with all rank factors ≤λ, |J|≤λ.
Then extend to arbitrary J with factors ≤λ: for each (u,a) take family
of v with witness x⊃u at rank ≤a. Use pattern reduction to T of size
≤λ, forcing projected activation to imply full activation for each
family. Apply normalized case to all projected triples on T, then use
original image off T. If some rank factors >λ, discard those factors
first, then after finding normalized cutoff use witness reduction for
each u for those v with a triple of low retained rank. Translate v through
current Y code. Choose ≤λ witnesses in total and restore missing ranks
bounded by regularity. Thus it suffices to solve normalized problem.

Start normalized case. Maintain X,Y as current independent-input codes
of required strength b on their respective original coordinates. Always
represent composites using support bounds (both directions). Maintain
B⊂I of size <λ starting empty. A stage assigns rank a_B and enlarges
B to B+ still <λ and further restricts X,Y by codes, so that FOR EVERY
surviving x,y and active (x,v,a), any u⊂x with no witness at cutoff a_B
for y contains some coordinate in B+\B. Do d+1 stages, take common
upper bound. The stages are disjoint in added coordinates, giving
the claim for all u simultaneously.

At start of stage let L be input bits that determine x|B, |L|<λ.
For all possible (v,a) using ORIGINAL v and rank a (≤λ many), consider
each pattern p on B of size ≤d. Write bad(p,e;v,a) if there is NO
(x',v,a') with a'≤a and p∪e⊂x'. Consider nonempty e off B of
width permitting p∪e of size ≤d, realizable by current X code, whose
chosen input supports avoid L and which are bad. The support of e is
the union of input sets for its output positions, finite, nonempty.
Force the following dichotomy by allocating disjoint finite blocks:
for each pair (v,a) there is a bound ρ(v,a)<λ on matching numbers
of these bad e for every p⊂x|B WHEN (x,v,a)∈D survives the new code.
Here matchings are disjoint by input supports. If a matching exceeds
the number of already used bits by a fixed finite margin, pick enough
disjoint realizations avoiding earlier bits and force some e holds
via the block lemma. This kills ALL such triples at p. Otherwise take
a small transversal of input bits for all bad e. Schedule pairs by initial
ordinal ≤λ, process all p for a pair consecutively. Before the end
of pair ξ number of used bits bounded by max(ℵ₀,|ξ|,|B|)<λ if
uncountable, finite bounded per pair when λ=ω since B finite.
Use a fixed nondecreasing cofinal sequence (λ_i)_{i<cf λ} of positive
cardinal bounds <λ including all finite bounds for countable λ. For
each pair choose i(v,a)<cf λ such that all non-killed p have a
transversal of ≤λ_i(v,a) input positions. Bounds valid for original
pre-stage code. All blocks off L.

Now form projected relation on input cube L. For every surviving
(x,v,a) and realizing inputs record (z|L, t, (a,i(v,a))) for every
input pattern t implying v in current Y code (use full assignments
to the inputs of v). X survival means after external blocks only,
new X restrictions later do not matter for original membership. Use
inductive rank lemma for |L|<λ and product A×cf λ to restrict these
input bits and Y input bits. Strength large enough to preserve b for
original coordinates. Use width sufficiently large to cover all t and
the input patterns for p. It gives a cutoff (a_B,i*). Hence whenever a
surviving x,y and (x,v,a), v⊂y, and p⊂x on B of width ≤d are given,
there is some pair (v',a') with v'⊂y, a'≤a_B, (x',v',a')∈D for
some x' surviving external blocks extending p, and i(v',a')≤i*.
For that pair p was not killed. It therefore has a transversal of
size ≤λ_{i*} for all bad e. For each p use pattern reduction on current
Y input cube to select <λ total such representatives covering the
required y's. If B finite, take finitely many. Add to B the output
positions of I reading any bit of L or of the chosen transversals
computed for the pre-stage X code. Size <λ, since the bounds are now
uniform and input incidence bounded. For any u⊂x with no new bit hit,
write p=u|B. If u=p the chosen pair works. Otherwise e=u\p is
realizable in the pre-stage code off L, avoids that transversal so
is not bad. Thus u has the required witness of rank ≤a_B with v'⊂y.
This proves the stage and the rank compression lemma.

Main: for κ least failure, use X decisions domains ranked by increasing
cardinal upper bounds along cf κ. Let S₀ countable containing supports
of countably many distinct Q_y. At stage j, X is restricted on S_j
via earlier codes, independent outside. For each threshold r among
partial upper average values form D on X-inputs over S_j and current
Y inputs. Triple (s,v,a) means a decision (c,P) of rank ≤a compatible
with the assignment of s on S_j and P(y)>r on the entire pattern v.
Use rank lemma (finite many r processed one by one through current codes)
to get uniform low-rank witnesses for any width-bounded u on s, and
witness reduction to select <κ representatives (only <κ many u).
Use enough width so one can fix any ≤d original S_j positions by a
pattern on inputs. Selected c domains unite inside new S_{j+1}
of size <κ by uniform rank bound. If y has Q-support missing the new
layer then any decision agreeing on S_j with a surviving input has
P(y)≤R_y(s), for R_y=Q_y averaged off S_j. Otherwise take threshold
r=R_y(s), fix its inputs by u. A selected low witness agrees with u
and puts P(y)>r, impossible by averaging, since its c is inside S_{j+1}.
After d+1 stages reduce to |S|<κ and restricted Y; no witness needs to
survive future X substitutions. Use 2d-wise codes and lift via distinct
columns and L² distances. Countably many distinct original Q suffice.

