# Reading UG · What reindexing preserves

**Verdict.** I find the lower bound in ChLow:main valid with the concrete coding of the finite diagram specified below. Subformula closure suffices for this coding. An unspecified equivalent sentence about the existence of histories would not by itself justify transporting a particular history. Lower.tex:60–72 gives the essential syntax for histories and pairing. I recommend including it in the choice of $\Phi$ in Diagram.tex:124–158 and fixing the convention for finite tuples there.

I checked the passage from $\mathsf{ZF}+\mathsf{DC}+R_{\sigma_{\rm diag}}$ to the transitive set model, concentrating on the maps on the collapse, the use of Chang stages and satisfaction, and the eventual constancy of definitions. I use D:parameter and D:choice as established results and check their applications. This is a same-model mathematical review under Protocol A. I authored the separate chapter on generic filters for the term models. This argument does not require that construction. This review makes no claim of formal verification.

## Inputs

| File | SHA-256 |
|---|---|
| Lower.tex | `d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73` |
| Diagram.tex | `69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936` |
| Chang.tex | `92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9` |
| D.tex | `90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a` |
| Intro.tex | `914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9` |

## 1. From the rank hypothesis to the collapsed class

The rank calculation in Lower.tex:16–21 only uses the ambient-rank case of L:guard. In a rank satisfying $G$ the height is limit, the first nonzero limit is $\omega$, and every function on $\omega$ into an ordinal in the rank has rank bounded by that ordinal or $\omega$ plus a fixed finite number. Thus the internal first nonzero ordinal not enumerated by $\omega$ is the true $\omega_1$. In $\mathsf{ZF}$ the characterization by a surjection at each nonzero countable ordinal follows by taking least preimages in one direction and using a default in the other. The same rank bound with the rank of the set component $M$ of $p$ applies to arbitrary functions on $\omega$ into $M$. The small lists, individual names and other finite tuples in the exterior tests occur in the rank. Relativizations to $M$ use the same members. These checks give the actual $P_0(p)$ without ambient Choice.

For the collapse, I checked the following uses of choice in Diagram.tex:52–88 and 213–303.

* Countable choice, available from dependent choice, suffices for the countability of a union of countably many countable ranges. Adding the limit points of this union still gives a countable wellorder. A successor position of a constituent list has value of cofinality different from $\omega$, so it cannot turn into a nonzero limit position of the inverse enumeration. This gives joint compression.
* For each fixed formula in $\Phi$, compress the parameter names jointly and use a small name for a witness in $M$. The map of the small indices to the original indices can be extended to the whole of $\omega_1$ as in L:compress. It carries this witness back to a name on arbitrary ordinals. In the other direction, compress the parameters and witness together. This is the existential step for the assigned truth tests.
* The bound $m+\omega_1$ is sufficient for the quotient in L:bounded. For a name below one whose list ends at $q<m+\omega_1$, replace the part strictly past $q$ by consecutive offsets above $q$. Clause 4 applies by a common compression, and $q+\omega_1\le m+\omega_1$. A nonempty subset of the quotient with no minimal member would give a descending sequence by dependent choice. Countable choice lifts it to names, whose lists can be compressed simultaneously, contrary to Foundation in the transitive $M$. A distinguishing predecessor also has a bounded representative. Consequently the set collapses are compatible, with equality and membership precisely the assigned comparisons.
* In the resulting transitive class $N$ the increasing distinguished ordinal values are unbounded since every set length of the sequence is a set by bounded evaluation. For a countable sequence of elements of $N$, Collection followed by countable choice gives a name per entry. Compressing these names simultaneously, taking the sequence of corresponding values in $M$, and applying the map of L:closure recovers the original sequence. This uses just the tests for functions on $\omega$, their entries and the natural numbers. In particular all ordinal streams are present.

This is sufficient for the Chang histories in $N$. The union $C$ of the Chang stages is a transitive inner model of $\mathsf{ZF}$ in this setting. In the reflection argument of K:stages, Chang.tex:41–65, bound the least stages of witnesses to the finitely many true existential tests on a given set of tuples, using Replacement for the fixed relativizations. This requires no simultaneous selection of the witnesses. Iterating larger bounds through $\omega$ gives reflection. Definition over reflecting stages gives Separation and Replacement. To obtain the internal power set, bound the first appearances of the subsets that occur by applying Replacement to the appropriate part of the ambient power set. The construction uses all ambient streams and computes set satisfaction correctly. In particular neither an ambient wellorder nor Choice in $C$ is needed.

## 2. Exact syntax and the images of histories

The following is a sufficient literal convention for Diagram.tex:124–158. It stays within the specified finite list.

1. Take the zero, successor and $\omega$ tests with variables for the tested objects. For finite set operations use the ordinary exact forms

$$
\begin{aligned}
&\forall x\,\forall y\,\exists z\,\forall t\,
     (t\in z\leftrightarrow (t=x\lor t=y)),\\
&\forall x\,\exists z\,\forall t\,
     (t\in z\leftrightarrow \exists u\,(u\in x\land t\in u)).
\end{aligned}
$$

   Use Kuratowski ordered pairs and finite assignments coded as graphs on finite ordinals. Equivalently one can code finite tuples by iterating ordered pairs with an empty terminator. The exact Union test above permits the ordinary finite graph convention.

2. Use the stage assertion in the form

$$
\forall \xi\,(\operatorname{Ord}(\xi)\longrightarrow
                     \exists h\,\operatorname{Hist}(\xi,h)).
$$

   Here $h$ is a function on $\xi+1$ with $h(\beta)=\langle C_\beta,S_\beta\rangle$ for $\beta\le\xi$, where $S_\beta$ consists of the pairs $\langle m,u\rangle$ for true formula codes $m$ and appropriate finite assignments $u$ on that stage. Use a formula in the pure membership language testing this specification. Auxiliary stream spaces and any other witnesses can be quantified inside $\operatorname{Hist}$. One can equally keep the stream space as a further coordinate of each entry. Use the truth clauses for every formula code and assignment, including the vacuous cases at the empty stage. Test the actual successor and limit equations of K:stages, with both directions of the definition step and the whole transitive base as required in Diagram.tex:139–158.

3. Expand abbreviations and Boolean and quantifier syntax while retaining these matrices, then take subformula closure. In particular the matrix under $\exists h$ has both $\xi$ and $h$ free. A test of a relation on several objects is applied to a tuple of names for all its free variables.

These details address two logical tests. First, the assertion that some history exists at each ordinal can hold in both structures without certifying that the image of a specified history works. It is preservation of the matrix with the history variable free that provides this. Second, preservation of membership on old arguments alone does not exclude additional elements of an image set. The exact pairing matrix excludes extra members of the pair. Exact union then gives finite joins by taking the union of a pair. An axiom merely providing some superset of the union would not establish the same step by this reasoning.

Take a definable increasing continuous reindexing $e$ as in Lower.tex:43–52, allowing set parameters in its definition. Besides sending successors to successors, it sends any limit ordinal of uncountable cofinality to one of uncountable cofinality. Otherwise from a countable cofinal list in the image take for each entry the least earlier argument with image past that entry. These arguments would be cofinal in the original limit. Continuity at limit positions therefore gives valid image lists. Equalities and inequalities of indices in any finite tuple of lists are unchanged. Thus reindexing respects equality of names and gives a well-defined map $j_e$ on $N$. The collapse calculation gives, for each $\varphi\in\Phi$,

$$
N\models\varphi(\vec x)
\quad\Longleftrightarrow\quad
N\models\varphi(j_e(\vec x)),
$$

where the right-hand tuple here means the list of images. The class map is definable from the data by the bounded collapse computations. Its restrictions to sets can be used by Replacement. The zero and successor tests fix all natural numbers, and the $\omega$ test fixes $\omega$. The displayed set-operation matrices, with their witness variables free, show that unordered pairs, ordered pairs and finite graphs are transported entry by entry. For finite graph codes this follows by induction on the number of entries. Consequently a finite tuple itself is sent to the actual tuple of images.

By preservation of the stage assertion, $N$ has the stated histories at every ordinal. To check their correctness, finite set formation and transitivity give all finite assignments, syntax data and membership paths. The stream spaces use exactly the actual streams. For a given stage the satisfaction table is the true one by induction on formula construction. The explicit requirement of a member of the next stage for each definable subset ensures that *every* such subset is present, even though Separation in $N$ has not been assumed. Conversely each member outside the prescribed base has one of these definitions. The limit clause takes the actual union. Induction on stages establishes correctness and uniqueness of the recorded entries and gives $C\subseteq N$.

Apply the matrix $\operatorname{Hist}(\xi,h)$ to a given history. Its image is a genuine history through $j_e(\xi)$. By membership of the ordered pair coding the last function value, and by functionality of the image history, this proves the object identities

$$
j_e(C_\xi)=C_{j_e(\xi)},\qquad
j_e(S_\xi)=S_{j_e(\xi)} .
$$

For any code $m$ and assignment $u$ over $C_\xi$, membership and nonmembership in the table now yield

$$
\langle m,u\rangle\in S_\xi
\quad\Longleftrightarrow\quad
\langle m,j_e(u)\rangle\in S_{j_e(\xi)} .
$$

This proves ChLow:stages for **all** formulas over the set stages. The code $m$ can vary inside the set test. No increase of the finite family to include every formula represented by a code is involved. The object identity for $C_\xi$ does not assert that the pointwise image exhausts the target stage.

## 3. Limits of the preservation claim

The immediate conclusion on $N$ is preservation of the fixed tests. It gives no blanket elementarity assertion about $N$. The stage conclusion is much stronger on $C$, since it decides arbitrary set-structure formulas. For the proof in Lower.tex:141–148 even a single reflecting stage for one definition and its uniqueness suffices.

As a separate check, for each fixed first-order formula one can also obtain preservation and reflection on the entire $C$ by $j_e\!\upharpoonright C$. Here is an argument that accounts for the potentially nonelementary inclusions between successive stages. The map on the ordinals is increasing, hence dominates the identity. At a limit $\delta$ of cofinality $\omega$ take a cofinal stream $s$ and a stage containing $s,\delta,\omega$. The tests that $s$ is an ordinal stream with supremum $\delta$ are absolute in the transitive stage. By ChLow:stages the image stream has terms $j_e(s(i))$ and supremum $j_e(\delta)$. Thus $j_e$ is continuous at such $\delta$.

Fix a finite subformula-closed list and parameters in $C$. Take successive reflecting stages $\xi_n$ of K:stages, starting above the parameters and taking $\xi_{n+1}$ strictly past $j_e(\xi_n)$. Least choices suffice. At $\xi=\sup_n\xi_n$ the witness criterion still gives reflection, since a tuple in the union lies in a reflecting stage and a true existential has its witness there. Continuity and the inequalities give $j_e(\xi)=\xi$. Apply the set-stage map at $\xi$ and reflection on both sides. This proves the asserted schematic conclusion on $C$. The argument does not invoke a truth predicate on the proper class or an internally definable embedding in $C$.

## 4. The index changes and the tail parameter

**Lower.tex:38–52 and 77–113.** If $e$ fixes the ordinals through $a$, a name for any $\alpha<h_a$ agrees with its reindexed version through $a$. No larger entry can move down across $a$. Compress those two names and the receiving name for $h_a$ simultaneously. Clause 4 gives $j_e(\alpha)=\alpha$. Also $j_e(h_a)=h_{e(a)}$ by the definition.

In the interval construction, nondecreasing order types permit the prescribed initial-segment copies, including the case of unequal lengths. Each left endpoint is a successor, so a jump at such an endpoint does not violate continuity. The offsets preserve continuity at interior limit points, and the images are cofinal at the supremum of the intervals. Each map fixes zero and sends successors to successors.

For $n\notin s$, the images in the two copies for $g_s,g_{s\cup\{n\}}$ agree on every interval except $I_n$. At $I_n$ one copy is strictly to the left of the other. For different intervals the comparison across the two lists is unchanged since $2i+1<2(i+1)$. The same check applies to $e_{n+1},e_n$. In particular the displaced copy of $I_n$ lies in $I_{n+1}$, while both copies of the next block lie in $I_{n+2}$. Points outside the union, including its supremum, keep the same comparisons. Thus the ordinal comparison for changing bit $n$ is independent of every other bit. If infinitely many changes gave strict comparisons, initialize exactly those bits on the larger side and then switch them in increasing order. The construction of the initial subset and the sequence of switched subsets uses Separation and recursion with the given name. It gives an actual descending sequence of ordinals. This proves eventual constancy in ChLow:finite. The conclusion here is constancy, without an assertion of eventual identity for arbitrary ordinals.

**Lower.tex:117–148.** Put $z(i)=h_{a_i}$. For every $i$, $j_i(z(i))=z(i+1)>z(i)$. Since $j_i$ fixes all finite ordinals and $\omega$, this also gives $z(i)>\omega$ even when the original indices start as low as possible. The stream $z$ belongs to $C$, and both $\lambda=\sup_i z(i)$ and the tail class $r$ belong there. In fact the entire space $\lambda^\omega$ belongs to $C$ by the stage construction.

The image $j_n(z)$ is the stream deleting entry $n$. Its supremum is $\lambda$. Take a stage containing $z,\lambda,r,\omega$ and the set $\lambda^\omega$. It contains every individual stream into $\lambda$ by transitivity. The tests for the supremum and the indicated set of streams eventually equal to $z$ use only graph evaluation, natural and ordinal comparisons, and quantification over streams present there. The target stage contains the original one by ordinal monotonicity. Consequently $j_n(\lambda)=\lambda$ and $j_n(r)$ really is the whole tail class of the deletion stream. All deletion streams agree eventually, so the images of $r$ coincide. Strict increase also shows that each deletion stream differs from $z$ at every coordinate past the deletion. This is a useful test against any inference that the maps leave $r$ fixed. The constancy of its images is exactly what is needed.

For uniformity in $x\in B_r=\operatorname{HOD}^C(r)$ use D.tex:55–83. There is a single fixed formula

$$
\delta(x,r,\gamma,m,u)
$$

saying that the formula with number $m$ defines $x$ uniquely over the rank $V_\gamma$ with parameters $r$ and the finite tuple of ordinals $u$. This formula uses set satisfaction, and the rank is computed in the universe evaluating the formula. Every $x\in B_r$ has such a definition in $C$. Reflect $\delta$ and its uniqueness assertion, including the requisite subformulas, to a stage $C_\xi$ containing the data. This is one fixed reflection argument for all codes $m$. By ChLow:stages, $j_n(x)$ is then the unique object satisfying the transported definition in $C_{j_n(\xi)}$. The ordinals $\xi,\gamma$ and the finitely many entries of $u$ have eventually constant images. The code $m$ is fixed, finite tuple coding commutes with the maps, and $j_n(r)$ is independent of $n$. Hence for sufficiently large $n$ the target set structure and every defining parameter agree. Uniqueness there makes $j_n(x)$ eventually constant. This argument does not require the image definition to define the same object globally or the image stage to reflect the original definition back to $C$.

## 5. The internal measure and the resulting set model

**Lower.tex:150–183.** Let $f:\lambda\to\alpha$ belong to $B_r$ with $\alpha<\lambda$. Take $m$ with $\alpha<z(m)$ and $n>m$ beyond stabilization for $f$. Both $j_n$ and $j_{n+2}$ fix every ordinal below $\alpha$ by clause 4. The first sends $z(n)$ to $z(n+1)$ and the second fixes $z(n+1)$. The graph of $f$ and the parameters of the function test lie in a common transitive stage. Its image is a genuine function by ChLow:stages, with its values at the moved inputs given by the image ordered pairs. Thus

$$
f(z(n))=j_n(f)(z(n+1))
       =j_{n+2}(f)(z(n+1))=f(z(n+1)).
$$

Every such $f$ is constant along a tail of $z$. This rules out any injection of $\lambda$ into a smaller ordinal in $B_r$ and $\lambda>\omega$ gives uncountability.

The measure is formed in $C$ by testing eventual membership of the entries of $z$ on the internal subsets of $\lambda$ belonging to $B_r$. It can be defined there from $r$ and $\lambda$ by testing any member of the nonempty class $r$. They all give the same answer. All its members already belong hereditarily to $B_r$, so the measure itself belongs to $B_r$. No membership of $r$ in $B_r$ is used. The characteristic function of each internal subset gives the ultrafilter decision and strict increase excludes singletons. For an internal family indexed by $\tau<\lambda$, the function returning the least omitted index or the sentinel $\tau$ has range in $\tau+1<\lambda$. Eventual constancy excludes any value below $\tau$ since each member of the family contains a tail. Thus the intersection belongs to the measure. This proves internal completeness. The ambient cofinal stream $z$ explains why one must keep that qualification.

Apply D:parameter in $C\models\mathsf{ZF}$, with empty previous tuple and the set $r$. Then $B=\operatorname{HOD}^C$ and $B_r$ are choice models and $B_r$ is a set-generic extension of $B$. The forcing truth lemma in this application gives a condition forcing measurability of the checked ordinal $\lambda$, exactly the definition of $\lambda\in T^B$ in D.tex:37–39. This argument is for one sequence at a time. The initial successor can be taken arbitrarily high, with intervals of length one, and the distinguished values are unbounded. It follows that $T^B$ is unbounded.

**Lower.tex:185–209.** D:choice therefore applies in $B$ with the empty real, giving a definable transitive inner model $D$ of $\mathsf{ZFC}+\mathsf{CM}$ with all ordinals. For the new sequence, choose a $D$-measurable above the current distinguished value. Take the next successor index high enough to exceed that measurable in distinguished value and to have interval length at least the preceding length. Such indices are unbounded and least choices suffice. This ensures unbounded measurables of $D$ below the new $\lambda$. The witnessing sequence need not be a member of $D$.

For the new parameter $r$ the argument again gives measurability in $B_r$. Inaccessibility descends to $D\subseteq B\subseteq B_r$ since a collapse or short cofinal map in $D$ remains one in $B_r$, and a failure of strong limit in the choice model $D$ would give an injection of $\lambda$ into the power set of some smaller ordinal there, still an injection in $B_r$. Hence $V_\lambda^D$ is a transitive set satisfying $\mathsf{ZFC}$. The witnessing measures at smaller cardinals and all relevant subsets and shorter sequences are present in that rank, yielding $\mathsf{CM}$.

The conclusion about a set satisfying the entire recursive theory can be obtained by applying in $D$ the ordinary theorem of $\mathsf{ZFC}$ that an inaccessible rank satisfies the recursive axioms, using the set satisfaction relation for the rank. Only finitely many instances of the inner-model argument are needed for that proof. The rank and its set satisfaction are absolute to $U$. This proves the claimed consistency consequence using $E_3$ as in Intro.tex:140–146. For the separate remark about $\sigma_{\rm str}$ the limit buffer of Chang.tex:516–544 likewise suffices to recover the full nested rank in the ambient-rank case. The resulting rank has Choice and unboundedly many strong cardinals, hence unboundedly many measurables.

The lower bound proved here concerns the specified finite diagram sentence. The checks above do not yield a corresponding statement for an arbitrary separating sentence or for an arbitrary alternative choice of the syntax of the finite tests.
