**Development record.** The first calculation isolates a question answered in the second by assigning finite ranks to the addresses themselves. The [published-source check](ApN-covering.md) supplies the construction used in §L.4 of [the paper](../manuscript/sequence-hod.pdf).

# Direct attack on local conservation for length ω₁

24 December 2026. Working note. The separation itself is open in this note. The covering input below is isolated from the new combinatorics.

Let $B=\mathsf{ZF}+\mathsf{DC}_{\omega_1}+\mathsf{CM}$, with dependent choice on arbitrary countable histories and unbounded measurables. The aim is to find a structural $\Pi_2$ sentence true in $B+(V=\mathrm{HOD}_{\mathrm{Ord}^{\omega_1}})$ which is unprovable in $B$. Use the countable-code argument of the 17 December note cited in the manuscript, with the extra requirement that $\mathcal P(\omega_1)$ is wellorderable. The extra requirement is preserved in its model construction since the full forcing adds no subsets of $\omega_1$ and the ground wellorder remains available. It is expressible with finitely many full power sorts.

## The witness and the restricted ideal

Write $J=[X]^{\leq\omega_1}$ for a non-wellorderable set $X$. Let $\mathcal F$ consist of the nonempty upward subsets of $J$ closed under binary intersection. Include the improper filter $J$. A family in $\mathcal F$ is bounded if it has a common member. Assume (G), that ordinal-indexed unions of bounded families are bounded. The full family is unbounded since it contains all principal demands for single points. The other witness conditions are CH, the displayed wellordering requirement, and the absence of any real coding a well-founded countable model of $\mathsf{ZFC}+\mathsf{CM}$. As in the countable-code note, the arithmetic guard $\neg\mathrm{Con}(\mathsf{ZFC}+\mathsf{CM})$ also suffices.

Call $D$ small if every function $D\to\mathcal F$ has bounded range. Every wellorderable set is small. Subsets, surjective images and unions indexed by a small set of small sets are small. For the last assertion, replace each fiber by the intersection of the demands on it, using $J$ for empty fibers. This is a member of $\mathcal F$ by boundedness, and no simultaneous choice of bounds is being made. This argument gives closure under finite products as well.

The countable-code note proves, relative to its covering input, that $\alpha^\omega$ is small for every ordinal $\alpha$. Its minimality proof starts as soon as some such map has unbounded range. It only uses the global surjection principle to supply that first map. All countable tuples of ordinal parameters below a common bound therefore have a small space of codes.

An affirmative proof from this witness would follow if every $\alpha^{\omega_1}$ were small. Indeed, definability from individual $\omega_1$-sequences gives a surjection onto $\mathcal F$ from such a space, by Collection and rank satisfaction. Throughout the reduction assume otherwise, take the least $\lambda$ for which there is an unbounded map
$$
                    f:\lambda^{\omega_1}\longrightarrow\mathcal F,
$$
and fix it. The minimum is a cardinal of cofinality $\omega$ or $\omega_1$ by (G). It is strictly above $\omega_2$, since $\omega_1^{\omega_1}$ is wellorderable by coding graphs and $\omega_2$ is regular by $\mathrm{AC}_{\omega_1}$.

## Interface with covering

The combinatorial input is as follows.

1. There are row indices $I\subseteq\lambda$, and for each $S\in[I]^{\leq\omega_1}$ a nonempty family $\mathcal R_S$ of tables on $S$. Each answer row is a finite or countably infinite list of ordinals below its index. Restrictions are allowed. Tables on any two domains agree on the overlap except at finitely many indices.
2. There is a wellordered family of ordinary ordinal functions, and a fixed countable list of extra constants. Each $x\in\lambda^{\omega_1}$ is the output of a list of $\omega_1$ finite terms using one ordinary table, those extra constants, ordinal constants below some $\beta<\lambda$ and reads from one member of $\mathcal R_S$ on a domain of size at most $\omega_1$. Every read first computes its row index by earlier subterms. These may also use reads. Position in the row is coded by an integer. The syntax includes tags for the elementary operations used by the representation.

These are the assumptions of the reduction below. For their expected derivation, compare §§3–4 of the countable-code note. Use exactly the same auxiliary choice model and the same closure cardinal. The old elementary submodel already takes $\omega_1$ prescribed entries. Include also a cofinal list of length at most $\omega_1$, and use the same lower-row tests. The argument on a top row works whenever there is such a row. For the boundedness of the low exceptions $\nu\leq d_\alpha$ one should avoid requiring a countable list cofinal in $\lambda$. If the exceptions are unbounded, recursively choose $\nu_{n+1}>\alpha_n$ among them. Then $\nu_n<\alpha_n<\nu_{n+1}$ guarantees equality of the two suprema, which is the hypothesis of the intrinsic test, contradicting $\nu_n\leq d_{\alpha_n}$. No statement about closure under $\omega_1$-sequences of the auxiliary elementary submodel is required. Its countable closure is the one used in the row tests.

For fixed ordinary table and $\beta$, the programs form a small set by coding one program by an $\omega_1$-word below $\max(\omega_1,\beta)$. The index sets for the ordinary tables and for $\beta$ are wellorderable. By the intersection observation there must therefore be **one fixed program** whose successful evaluations have unbounded demand. In the rest of the note keep just this program $P$. A trace $t$ gives all its read values, support $U_t$ of rows read, an admissible table there, output $x_t$, and demand $D_t=f(x_t)$.

## Bounded depth is impossible

Consider evaluation in rounds, simultaneously performing all reads whose index subterms have already been evaluated. Call the choices and answers so far a record. At each round, once the preceding record is fixed, the set $S$ of new row indices is fixed and has size at most $\omega_1$. Choose just for this record a reference table in $\mathcal R_S$. Every successful continuation on $S$ is determined by a finite list of row indices and countable lists of replacement entries. This is a small space of possibilities, since it is covered by countable ordinal codes. Thus after $n$ rounds the set of records is small by induction. No simultaneous choice of the reference tables over different records occurs in this proof.

If the program has bounded read depth, one such record determines every output. The same conclusion holds for the union of any wellordered family of bounded-depth programs. It also holds if all but countably many of the output terms have a common finite depth bound, since the other outputs can be supplied as countable ordinal parameters. In fact for any fixed program and each fixed $n$, the number of distinct possible values of the part through round $n$ is small even when later terms are left completely unrestricted. So any unbounded example has uncountably many terms beyond every finite depth. A countable union of families of outputs and a single map of a countable product of records have different roles here.

## A strengthened limit argument

For any small family $\mathcal S$ of sets of at most $\omega_1$ rows, there is a single $A\in J$ with the following property. If a sequence of successful traces $t_n$ satisfies
$$
        \limsup_n U_{t_n}\ \subseteq\ S\cup C
$$
for some $S\in\mathcal S$ and some countable set $C$ of rows, then $A\in D_{t_n}$ for all but finitely many $n$. Here the limsup means the set of indices occurring infinitely often. Thus it suffices that all other rows be used point-finitely. Pairwise disjointness is unnecessary.

To prove this, first enlarge the indexing family to include all $S\cup C$. It stays small by the countable-code result. For each such set $L$, a possible frozen table on $L$ belongs to a small set by the same finite-repair calculation as in one evaluation round. Fix $L$ and this table for now. Consider sequences of countably many finite lists of overrides. One override specifies a row and an entire replacement list. These parameters have a small space of codes, again by the countable-code result.

For a fixed choice of this data, allow a joint table on a domain of size at most $\omega_1$ outside $L$. For computation $n$ use its overrides first, the frozen table next, and the joint table otherwise. Require that all computations succeed and the rows read from the joint table occur for just finitely many $n$ each. To each success assign the filter
$$
          \ell(D_n)=\{B\in J:(\forall^\infty n)\ B\in D_n\}.
$$
Here $D_n$ is the demand of the resulting output at $n$. This is a filter, including nonemptiness by countable choice of one member of each filter followed by union. Its value is independent of the joint table. In two successes any output difference has a first differing read in a finite term. That read is made at the same row on both sides, and it has to be an unoverridden joint-table row. Only finitely many rows on the overlap can differ, and each affects only finitely many computations. Hence the filter is uniquely specified. Assign $J$ if no success exists. Smallness of the combined parameter set supplies a common $A$.

For the given sequence $t_n$, take one joint table on $\bigcup_n U_{t_n}\setminus L$, of size at most $\omega_1$ by choice for countable families. Compare with each original table, both outside $L$ and on the frozen part. Finitely many overrides per computation suffice. They give the original answers inductively and hence the original traces, with only point-finite joint reads. This proves the assertion. In particular, no common bound below $\lambda$ for the repair constants is needed. Both possible cofinalities of $\lambda$ are covered.

For any one $S$ in the family, the traces avoiding $A$ have a finite sublist $t_0,\ldots,t_{k-1}$ such that every avoiding trace $u$ has uncountable intersection outside $S$ with at least one $U_{t_j}$. Otherwise by dependent choice there would be countably many avoiding traces with pairwise countable intersections outside $S$. Their limsup outside $S$ is countable by the union over pairs. The same $A$ works for all $S$ in the family, even though the finite witnesses need not be chosen together.

## The outstanding step

The countable-code proof builds $\omega_1$ disjoint sets of rows by transfinite dependent choice, using a frozen domain containing the earlier sets. Each trace in that proof misses one of them. Here the same construction only forces a remaining trace to meet each of $\omega_1$ disjoint sets uncountably. An $\omega_1$-sized support can do that. A construction of length $\omega_2$ would suffice, but the given choice scheme does not supply it.

The finite-depth and limit arguments leave a specific problem. Can one bound all demands for a single fixed program in this setting when no uniform finite read depth is available? A solution could also use additional structure from the covering theorem or an alternative structural witness.


# Finite ranks for the row indices

24 December 2026. This argument addresses the last step of the reduction in the preceding note. It uses the normal measures and intrinsic row tests, in addition to the finite-agreement interface there.

## 1. The form supplied by local covering

Continue with a least $\lambda$ for which $\lambda^{\omega_1}$ is not small. In the covering argument let $K$ be the choice core in the auxiliary model. Let $I$ index the measure rows below $\lambda$, and in $K$ put
$$
 U_a=\mathcal U(a,0),\quad d_a=\sup(\{0\}\cup(I\cap a)),
 \quad J_a=(d_a,a) \qquad (a\in I).
$$
We can use all earlier measurables in defining $d_a$. The only requirements here are $d_a<a$, disjoint ordered intervals and a normal measure $U_a$ on each $a$. The measure data and their set-length restrictions are available in $K$.

Use the following additional features of the representation.

* Fix the ordinary table $h$ before considering the indiscernibles. The finite terms that compute ordinals and row indices can be written as functions in $K$ of a finite tuple of ordinal constants and a strictly increasing tuple $y_0,\ldots,y_{m-1}$ of indiscernibles. The index $a_j$ of $y_j$ is computed by a function of the constants and $y_0,\ldots,y_{j-1}$. The functions form a countable language in $K$ for each $h$. All choices of ordinal constants are inputs, with syntax specifying their positions. This is the weak-support clause. Substituting the specified earlier formulas for indices does not change the increasing order.
* For every vector $Z\in K$ with $Z_a\in U_a$ for $a\in I$, the representing array for a given covering model has all its points in the corresponding $Z_a$ except at finitely many rows, once restricted to $J_a$. Indeed, otherwise an increasing sequence of offending rows, with one offending point per row, has strictly increasing points and equal suprema of indices and points. The intrinsic test applied to $a\mapsto Z_a$ gives a contradiction. Points at or below $d_a$ can first be treated as bounded constants as in the reduction.

If the top $\lambda$ is measured in $K$, its earlier rows are bounded below $\lambda$. In this case all answers on the lower rows together can be put into the bounded alphabet, and the only top-row parameter needed is the one fixed countable list of the countable-code note, up to bounded exceptions. Then there is no unbounded family. Equivalently one can allow an arbitrary countable top row as a separate small parameter by smallness of $\lambda^\omega$. Below we consider the case with no top row.

## 2. A normal-measure calculation in $K$

Fix the table $h$. We construct a single vector $Z$ of measure-one sets before choosing a bound on constants. Consider a recipe
$$
       f(p,y_0,\ldots,y_{m-1}),\qquad
       a_j=g_j(p,y_0,\ldots,y_{j-1}),\qquad y_j\in J_{a_j}.
$$
Here $p$ is a finite tuple of ordinals below $\lambda$ and the $y_j$ increase strictly. Start with all the recipes just described for $h$, allowing any of the initial input positions to be changed to parameters. The ordinary tables can be made total with defaults. In particular the recipe with the first $l$ arguments moved to parameters has the same values on valid inputs. We will also use recipes with other output sets, for which we describe a uniform choice of codes.

Take $O_0=\lambda$ for ordinary ordinal outputs. For $n<\omega$ let $O_{n+1}$ consist of tagged pairs $(a,[u]_{U_a})$ for $a\in I$ and $u:a\to O_n$ in $K$, where the brackets denote equality modulo the measure. Use separate sorts, with a fixed representative function for each class in each sort, chosen in $K$. If $I$ is empty there are no reads, so assume it is nonempty. No bound on the sizes of the higher sorts is needed.

For a recipe with $m>0$ and output in $O_n$ write $z$ for its prefix, including $p$, and $a=g_{m-1}(z)$. Consider the section $u_z(y)=f(z,y)$ on $a$.

* If $u_z$ is constant modulo $U_a$, the shortened recipe on $z$ returns that constant in $O_n$.
* Otherwise the shortened recipe on $z$ returns $(a,[u_z]_{U_a})$ in $O_{n+1}$.

Include both shortened functions, with arbitrary fixed default values in their output sorts away from their specified cases. Keep the earlier row-index functions. Iterate the shortening operation to length zero. This leaves just countably many recipe forms in $K$. The measure-one sets will ensure that the constants are correct at the actual point and the nonconstant sections are correctly read by their chosen representatives.

For every $a\in I$ choose $Z_a\subseteq J_a$, $Z_a\in U_a$, with the following simultaneous properties. All the listed tests at $y\in Z_a$ are for arbitrary prefix and parameter tuples with entries $<y$.

1. Every section with computed index $a$ takes at $y$ its measure-one constant, or agrees there with its chosen representative, as appropriate.
2. Two sections of the same sort with computed index $a$ agree at $y$ exactly when their classes modulo $U_a$ agree.
3. A nonconstant-modulo-$U_a$ section at $y$ differs from the output of every recipe of the same sort on a tuple entirely below $y$. The latter recipe can include parameters and can have length zero.

For fixed tuples each requirement is measure one. In the third test the other recipe has a fixed value and the nonconstant section takes that value only on a measure-zero set. To apply the tests for all tuples below $y$, first intersect the tests for tuples bounded by a particular $\xi<a$. There are fewer than $a$ of them. Take the normal diagonal intersection over $\xi$, keeping positive $y$. This works in $K$ and supplies the desired vector. In particular there was no dependence on another covering model, nor on a bound for the parameter alphabet.

## 3. An intrinsic finite rank for each possible output

Fix an infinite $\beta<\lambda$. Allow the parameters in $p$ to range below $\beta$, and require
$$
             \beta\leq y_0<\cdots<y_{m-1},\qquad y_j\in Z_{a_j}.
$$
Length zero is allowed. Define the cost of an evaluation by successively shortening it as in §2, omitting the last input in the constant case and counting one in the nonconstant case. Thus cost is a natural number no larger than $m$.

**Claim.** Equal outputs of two such evaluations in the same sort have equal costs.

Induct on the sum of the two lengths. A final constant step on either side shortens that side preserving its actual value and cost by test 1. If both lengths are zero the assertion is immediate. A length-zero evaluation cannot agree with one ending in a nonconstant step by test 3. If both last steps are nonconstant with different last points, then the smaller point and all inputs on that side lie strictly below the larger point. Test 3 applied at the larger point rules out equality. With the same last point both indices must be the same since the intervals $J_a$ are disjoint. Test 2 says that the shortened outputs in $O_{n+1}$ agree. Induction gives equality of the shortened costs, to which each side adds one.

Write $r_{h,\beta}(b)$ for this cost on attainable ordinary ordinal outputs $b<\lambda$. Use zero on unattained ordinals. It is one fixed function of the actual ordinal $b$, even when two covering models compute $b$ at different positions or from different weak supports.

**Decoding.** An attainable output of cost $k$ can be computed using just $k$ row reads on its original array. Record the recipe, the parameter tuple, the constant or nonconstant decisions at each step, and the integer position in the row for each retained point. Start with the length-zero output of the repeatedly shortened recipe and unwind in reverse. A discarded step changes nothing. At a retained step the current value is $(a,[u]_{U_a})$. This supplies the row index $a$ before the read. Take the point at its recorded position in that row and evaluate the chosen representative there. Test 1 recovers the output one sort lower. Induction gives the original value. In particular the computation need not reconstruct the deleted arguments in order to find the row indices. All the auxiliary functions used here are fixed once $h$ is fixed.

One can keep the higher sorts entirely inside $K$. For each finite decoder instruction list, the final ordinal, as well as the index of each successive read as a function of earlier return values, is an ordinal table on finite ordinal arguments in $K$ with defaults on malformed calls. Thus the decoder and the rank function use only sets of ordinals from the core.

## 4. Arranging one program and one rank function

Take the weak supports for all $\omega_1$ entries of a word. Fix $h$ from the associated covering construction and use its single vector $Z$. Choose $\beta<\lambda$ above the old parameter bound, the bounded low exceptions and the finitely many offending row indices for $Z$. We may require $\beta>\omega_1$. In each increasing weak support move all points below $\beta$ to the parameters. They form an initial segment. Every remaining point is in its indicated $Z_a$ and is indexed by a natural number in the retained row. For every read, its index is itself a recipe on the shortened prefix of that support, so the rank and decoder conclusions apply to the index as well as to the final output. Both properties are important.

In the auxiliary choice model choose the thinnings and the representatives canonically in $K$ for each $h$. The sets of ordinal tables and rank functions descend by the prefix-swap argument of the countable-code note. A particular representation consists of the index of $h$, $\beta$, the list of finite instructions with constants below $\beta$, and the indicated short table. Only $\leq\omega_1$ entries from $\lambda$ and some ordinal indices are needed for the variable data, so these representations descend too.

By smallness of the bounded program codes and (G), fix $h,\beta$ and one program with unbounded demand on its valid traces. Require all the increasing-support and $Z$ tests just described in the definition of a valid trace. Write $r=r_{h,\beta}$. For $n<\omega$ put
$$
 C_n=\{a\in I:r(a)<n\},\qquad
 L_n(t)=\{(a,u_t(a)):a\in U_t\cap C_n\},
$$
where $u_t$ is the original table of $t$.

**Claim.** For every $n$ the set of possible $L_n(t)$ is small.

Use a list of at most $\omega_1$ decoders, one for each index to be retained, choosing one witnessing read of that index. The decoders use fewer than $n$ reads each. Include the finite syntax and parameter information for them. This list can be coded by a word of length $\omega_1$ over a bounded alphabet below $\lambda$ and therefore ranges over a small set. For fixed code the simultaneous decoder evaluations take at most $n$ rounds, including the last retrieval of the complete rows at the decoded indices. At each round, for a fixed preceding record, the query domain is fixed, of size at most $\omega_1$. Relative to one reference table on it, at most finitely many whole lists vary. Countable ordinal codes suffice for those variations. The small-union argument in the reduction in the preceding note gives smallness by finite induction. The empty record covers $n=0$. This proves the claim. In particular the stored information specifies the actual set of low-rank rows used and their answers. It does not matter how late these rows were first read by the original evaluation.

## 5. The last step

For each $n$, some fiber of $t\mapsto L_n(t)$ has unbounded demand. Otherwise the claim and intersection over fibers would bound all the demands. Fix such a fiber $T_n$ for each $n$ by countable choice, and write $L_n$ for its common record. These choices are made once. They are not required to be nested.

For a countable sequence of finite override lists consider all sequences $t_n\in T_n$ for which one common table on a domain of size at most $\omega_1$ supplies the answers at the queried rows outside $C_n$, subject to the $n$th overrides. Inside $C_n$ use $L_n$ without any overrides. Require these answers to reproduce the given traces. The associated filter
$$
                    \ell(D_{t_n}:n<\omega)
$$
is independent of the witnesses. Indeed compare two successes. If the outputs at $n$ differ, the first differing read of a differing finite term occurs at the same row on both sides. It is outside $C_n$ and unoverridden. The common tables of the two successes disagree at only finitely many rows on their intersection. Each such row belongs to $C_n$ for all sufficiently large $n$, so there are only finitely many possible indices of difference.

Give an impossible code the improper filter. All override lists together use just a countable sequence of ordinals below $\lambda$. Since $\lambda^\omega$ is small, one $A\in J$ lies in every resulting filter. For each $n$ choose $t_n\in T_n$ avoiding $A$, using countable choice and unboundedness. Take a joint table on $\bigcup_n(U_{t_n}\setminus C_n)$, of size at most $\omega_1$. It requires only a finite list of overrides for each individual trace. This produces a success whose limit filter omits $A$, the required contradiction.

Thus the normal-measure and covering interface rules out the least bad exponent. No compression to countable words or recursion of length $\omega_2$ is used.
