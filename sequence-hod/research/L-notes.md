# A finite diagram for the Chang model · Working derivations

These derivations accompany [the claim ledger](L-ledger.md) and the section on a finite diagram in [the manuscript](../manuscript/sequence-hod.pdf). Work in a choice universe $U$ and put $C=C^U=L(\mathrm{Ord}^\omega)^U$. A stream is a function from $\omega$ to the ordinals. A list in this argument has an ordered countable successor domain, with the conditions of L:lists.

## L01. Moving a prescribed family and all its later witnesses

The position set of a list $a$ is $\delta+1$, and the set of values is a closed set of ordinals with last element $m(a)$. For a nonempty set $A$ of ordinals containing zero and closed with a last element, let $b$ enumerate $A$ increasingly. If $A$ is countable, $b$ is a list precisely when
$$
       \forall\alpha\in A\
       \big(\operatorname{cf}(\alpha)=\omega
         \ \Longrightarrow\ \sup(A\cap\alpha)=\alpha\big).
$$
In fact, a value at a nonzero limit place is already a limit of a countable cofinal subsequence. A positive value at an isolated place is forbidden to have cofinality $\omega$.

Now let $S$ be the union of countably many list ranges with a countable ordinal initial segment containing zero. The additional closure points are among the suprema of initial segments of $S$. Any limit point of the enlarged set was already a limit point of $S$, since every new point has members of $S$ arbitrarily close below it. This proves both closedness and countability after one operation. At each point of cofinality $\omega$, the condition in the display holds by the construction at new points and by the relevant constituent at old points.

Let $b$ enumerate this closure. For any constituent $a$, the inverse list $b^{-1}a$ is continuous at limit places. If its value there were strictly larger than the supremum of its preceding values, applying the increasing continuous $b$ would contradict continuity of $a$. At a successor place its value cannot be a limit, since that would place a countable cofinal sequence below the corresponding value of $a$. The rest of the construction extends $b$ to $e:\omega_1\to\mathrm{Ord}$ by assigning the final interval in order from the last old value. Ordinal addition enumerates this interval continuously. Every small list uses a successor ordinal at a successor place, so the image by $e$ of any additional small list is a list.

There are two distinct uses of the initial segment. For an inverse image of data already on arbitrary ordinals it suffices to include zero. When compressing witnesses while fixing countably many small lists, include the entire initial segment through the supremum of their maxima. That supremum is still countable. No selection of an order map for each new witness is required.

## L02–L03. Order of construction of the fixed syntax

A candidate tuple is $p=(M,T,\ell,d,v)$. Its format is a test on these five sets. For example, to test the domain of $v$, first verify that every pair in its graph has first component $(t,a)$ with $t\in T$ and $a$ a small list on $\ell(t)+1$. Require uniqueness of the second component, that this component belongs to $M$, and that each pair satisfying the domain test occurs. Order comparisons of two lists and of finite tuples use their original coordinates.

One can implement the two comparisons on larger lists by taking the unique increasing enumeration of the union of the two ranges. Form the two small lists using the inverse enumeration and apply $v$ twice. For the set $D_\theta$ of names bounded by $\theta$, the collapse part of $\operatorname{val}$ may be written with a transitive set $A$ and a function $h$ from $D_\theta$ onto $A$ satisfying, for all $u,w\in D_\theta$,
$$
 h(u)=h(w)\ \longleftrightarrow\ u\equiv_p w,
 \qquad
 h(u)\in h(w)\ \longleftrightarrow\ u\,R_p\,w.
$$
Taking $h(t[a])=x$ gives the required formula. Such a function exists exactly when the indicated quotient has the required collapse. It factors through the equivalence relation by the first test, and the second test supplies the membership isomorphism. Conversely the collapse composed with the quotient map is such a function. The formula only asks for set witnesses.

Use this fixed formula to specify $\psi$. Write $B(p,\beta)$ for the existence of a name $t[a]$ with $m(a)=\beta$ and $\operatorname{val}(p,t,a,p)$. Require $B(p,\beta)$, failure of $B(p,\xi)$ at each $\xi<\beta$, and $\operatorname{val}(p,d,\langle0,\beta+1\rangle,x)$. Only now form the finite family $\Phi$ including $\psi$. For a formula $\varphi$ of arity $k$, the conjunct for pattern invariance is a universal test on $k$ labels and two $k$-tuples of small lists. It compares the two copies of $\varphi$ with all of its quantifiers restricted to $M$. Thus even the occurrence of $\operatorname{val}$ inside $\psi$ here involves only $M$-quantifiers. In the later evaluation of $\psi$ in $C$ the same syntactic occurrence uses $C$-quantifiers.

## L04–L05. Moving witnesses and capturing predecessors

In one finite configuration of arbitrary names, compare every pair in that configuration using one common small realization. Clause 2 gives exactly the comparisons obtained using just those two names. For instance, transitivity of the equality test follows by comparing a triple in $M$, and substitution into a $k$-ary test uses the joint realization of the old and replacement names.

For the existential step, take an indicated test $\exists y\,\chi(y,\vec x)$ and use L01 to write the parameter lists as $e a_i$ for small $a_i$. Surjectivity of $v$ gives a small name $s[c]$ for a matrix witness in $M$. The joint order of $c$ with the $a_i$ is the joint order of $e c$ with the original parameter lists. This proves the matrix test. In the reverse direction compress the witness and parameter lists at once. Dropping the witness can change the particular small realization of the parameters. Clause 2 gives the same existential truth for the parameter pattern. These operations also apply to an empty tuple of parameters.

For a predecessor $s[c]$ of $t[b]$ put $q=m(b)$. The positions of $c$ at values at most $q$ contain zero and form an initial segment with a last point. Otherwise continuity at the first omitted limit would put its value at most $q$. Replace the rest by consecutive positions starting just above $q$. This keeps the prefix through $q$, so equality with the original predecessor follows by applying clause 4 to a compressed triple. The replacement has maximum below $q+\omega_1$. For the arithmetic behind the bound, if $q<m+\omega_1$ then either $q<m$ or $q=m+\eta$ for $\eta<\omega_1$. In the second case
$$
              q+\omega_1=m+(\eta+\omega_1)=m+\omega_1 .
$$
In the first case monotonicity gives the same weak inequality. Hence the one bound $m+\omega_1$ works through every finite depth of predecessors.

A proposed descent in a bounded quotient lifts in $U$ to a countable sequence of representatives. The joint compression of L01 gives genuine membership descent in $M$. For extensionality take a distinguishing predecessor by the existential argument, then shorten it relative to the name it precedes. Substitution of equivalent names preserves the failure of membership on the other side. In comparing two bounds the inclusion on names induces an injection of the smaller quotient into the larger. Every predecessor in the larger quotient of an old class is in this image. Therefore the sets of recursively assigned predecessor values are identical at each old class. The collapse functions above agree wherever both are defined.

## L06–L07. The two inclusions

The class $N$ of values is definable from $p$ by the bounded collapse formula with names as witnesses. Formulas about $N$ can be used individually in $U$ by relativization. In particular Collection applies when finding names for all entries of a countable sequence in $N$. After compressing them together, the map $i_e$ of L:closure has the original entries in its range. If $u_n$ are the corresponding small values, $f=\langle u_n:n<\omega\rangle$ is in $M$. Preservation of the zero and successor tests gives $i_e(n)=n$ for every natural number, and the function test and entry tests give
$$
                 i_e(f):\omega\to N,\qquad
                 i_e(f)(n)=i_e(u_n).
$$
The range of this function need not have a common bound on its names fixed in advance. The common small coordinate map is obtained after the names are chosen.

For the height calculation, use the projection names at successors $\xi+1$ for $\xi<\gamma$ for any ordinal $\gamma$. These values form a set by the bounded calculations. They are strictly increasing ordinals by the comparisons and the transferred ordinal test. Thus the transitive image contains every ordinal. It contains all streams by the countable closure calculation. Empty Set, Pairing and Union give finite tuples and finite assignments, including all finite paths testing transitive closure. A stage history asserted by $N$ has the actual successor bases since it has every stream into each indicated ordinal. The satisfaction clauses are correct by induction on formula codes, including the empty assignment, and limits include all earlier stages. For each code and parameter tuple the stage test requires existence of the corresponding slice of the satisfaction table as an element of the next stage. Conversely it permits only such slices and the prescribed base. This yields every genuine stage in $N$. This proves $C\subseteq N$ for any ambient witness.

For the other inclusion assume $p\in C$. Names in a prescribed bound are then the same in $C$ and $U$. The label sets and their elements belong to $C$ by transitivity, and each list can be recovered from an enumeration of its graph by a stream. The cofinality test uses precisely the presence of cofinal streams at nonzero limit ordinals. The pair comparisons are absolute and their quotient sets agree. External wellfoundedness gives a minimal element of every nonempty subset in $C$, which suffices for the collapse recursion there. This computes every name value inside $C$ and gives $N=C$.

At this point $p$ has a name, and $\beta$ least with $B(p,\beta)$ is computed correctly in $C$. To take the minimum it suffices to restrict to ordinals through the last value in any one name of $p$. The lists $\langle0,\beta+1\rangle$ and $\langle0,\beta+2\rangle$ have identical joint comparisons with that minimizing name, even if $\beta=0$. The two corresponding values would both satisfy $\psi(p,\cdot)$ in $C$. Uniqueness in the collapse test and the strictly increasing projections give the contradiction.

## L08. The precise height requirement

Let $D$ be a full rank at height $\eta$ of $U$ or $C$, with no largest ordinal. The two ordinal witnesses in $G$ ensure $\eta>\omega$ and identify $w=\omega$. In computing $\Omega$, for every $0<\xi\le\Omega$ every function from $w$ into $\xi$ in $U$ belongs to $D$. Indeed the function is a stream and its graph has rank at most $\max(\omega,\xi)+3$ using Kuratowski pairs. For a pair $(u,v)$ the rank is at most $\max(\operatorname{rank}(u),\operatorname{rank}(v))+2$, and a graph adds at most one further step above a common bound. Thus $\Omega$ is the true $\omega_1$. The argument uses the candidate bound before establishing its correctness.

A small list on a countable ordinal has graph rank at most $\Omega+3$. For $M$ in the tuple the corresponding bound on the graph of $f:\omega\to M$ is $\max(\omega,\operatorname{rank}(M))+3$. Such a graph belongs to $C$ when $M\in C$ by K02. Let $\rho=\max(\Omega,\operatorname{rank}(p))$. Names, function evaluations as ordered pairs, finite tuples and the comparisons require only ranks below $\rho+n$ for some finite $n$ depending on the written syntax. Each such rank is below $\eta$ even when $\eta=\rho+\omega$. The terms of every literal relativization to $M$ refer only to sets already in $D$. This gives both directions of the guarded test. The conclusion for the positive rank in $U$ holds at every limit $\eta$ strictly above both $\omega_1$ and the witness rank.

## L09–L11. Reading a presentation on interval numbers

Assume the simultaneous comparisons of L:input. Enumerate an occupied interval by positions $\omega_1\cdot\xi+\rho$ for offsets $\rho<\omega_1$. The status of a position as a nonzero limit is determined by the offset when $\rho>0$, and otherwise by whether the interval number is positive. The first occupied position in each interval must have offset zero. Positive successor offsets have a required predecessor and positive limit offsets are countable limits requiring earlier positions in the same interval. Thus storing the ordered occupied offsets and the positions of the arguments in each interval preserves every comparison within it.

The beginnings of occupied intervals must approach any beginning of countable cofinality that is present. Conversely, replacing the list of interval numbers by any list of the same length preserves the needed approach, since the list is continuous at limit positions. At a successor position with interval number $\xi$ the beginning $\omega_1\cdot\xi$ has cofinality $\omega_1$ if $\xi$ is a successor, and cofinality $\operatorname{cf}(\xi)>\omega$ if $\xi$ is limit. The individual offsets in one interval are bounded there by countability. These facts prove closedness of each new support. Across several terms the order of occupied interval numbers determines all comparisons between different intervals. At a common interval the offset data decide all comparisons and coincidences. Consequently a joint pattern of lists supplies exactly the information required by the presentation. All dummy-coordinate choices are fixed with the labels.

For the small evaluation set $X$, the individual arguments used to establish closure under a countable list form countably many finite tests. A single small copy works for all of them because one can fix the initial segment containing the lists for all entries and all natural numbers before shortening the name of the function. Each entry is then the same by its own finite test. In collapsing $X$, pull back any proposed list in the target, form this function in $X$, and collapse it. Its values are the prescribed ones because the tests for being a function on $\omega$ and for each entry hold in $(X,\in)$.

For the final equality requirement of L:code, let $z=E(t[b])$ be the fixed upper value. The number of separated repetitions needed is a set ordinal, for instance the successor cardinal of the cardinality of $z$. Begin each tail at a successor ordinal above the supremum of all coordinates already used and above $m(b)$. Each repetition uses only countably many further consecutive positions. At all limit steps the earlier positions form a set, so the recursion continues. All repetitions give elements of $z$, and two give the same element. The equality test applies to any ordered pair with this common prefix and separated tails because their positions have exactly the same joint order. To include any placement of the original tail, compare to a separated later one. To compare two overlapping placements take the later one above both. No single cardinal bound on all upper values is needed.

## L12. The conditional application inside a full rank

For $W=V_\lambda^{C^U}\models\mathsf{ZFC}$ the specified presentation in $W$ concerns $C^W$. It includes the small supports and term parameters as sets of $W$, all applications over sets of arguments as sets of $W$, and generation of $C^W$ by such individual arguments. Evaluating the small names inside $W$ gives $X\in W$. Each required witness or list in $C^W$ has an individual representation there. The order compressions and the countable choices of small names are operations of $W$. In the repetition argument, the cardinality of the fixed upper value, the family of placements and their evaluations are also computed in $W$. The transitive collapse therefore yields $p\in W$ satisfying $P_0$ in $W$.

The switch to the outer $U$ uses only $W\models G$ and the full-rank calculation L08. In particular the term presentation is only requested for $C^W$ in this conditional application. For $\sigma_{\rm str}$ the required presentation in each candidate full rank satisfying $\mathsf{ZFC}+\mathsf{CS}$ follows from ChStart:J, ChA:local and ChE:terms. See the [change of universe](ChS-notes.md).
