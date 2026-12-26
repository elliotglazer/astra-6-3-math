# Order and finite trees in the simultaneous Radin construction

**Text examined.** *A proposed Radin construction for finite hat games*, 26 December 2026, sections 3–5 and their uses through section 10. The source SHA-256 digest is `7A00026DFB2865919F121019E6A171E380A2FD9D2639251CA1ECDD26CEC10C54`.

**Conclusion.** Under the seed hypotheses of section 2, the assembly, normal form, integration and predensity arguments work for the simultaneous GCH construction. The most delicate case is a strict crossing in the proof of predensity. In the large-index case the lower measure has index $c=u(\xi_b)$, but the inserted lower object $y$ must satisfy $o_y=y(c)$. Requiring $o_y=c$ in this case would be wrong. Section 7 below gives a proof including arbitrary changes of domain, the lower test and an induction keeping the previously selected tree prefix fixed.

Three conventions matter throughout.

1. The projection of an object to an old domain is its **exact restriction**. Neither its normal datum nor its values on the retained rows change. One cannot drop extra old rows at will.
2. A domain enumeration for thinning an object set can be chosen for that block. If retained as a witness, it is transported along lower insertions. No fixed enumeration of a row set independent of its occurrence is needed.
3. Chronological insertion and the strict predecessor relation have different functions. Predensity uses a proved interchange at a crossing. The later value tables must accommodate every chronological history, including histories with no such interchange.

This report checks the order and tree component of the argument for a model in which each finite team obeys the fair-score bound. It does not assume a theorem about another version of Radin forcing. It is conditional on the extender system, and does not separately certify its large-cardinal derivation, the entire scale and preservation proof, or the subsequent game-theoretic transfer.

## 1. Parameters and the seed facts used

All cardinal comparisons are in the ground of the construction. For an inaccessible ceiling $\mu>a$ put
$$
 \tau_e(\mu)=\mu^{+e}\quad(2\le e<\omega),\qquad
 \Delta_\mu=\mu^{+\omega},\qquad
 Z_\mu=\Delta_\mu^{++},\qquad I_\mu=[\mu,Z_\mu).
$$
GCH at the relevant cardinals gives $Z_\mu=(2^{\Delta_\mu})^+$ and $Z_\mu^{< Z_\mu}=Z_\mu$. If $t<\mu$ is a smaller normal cardinal, $Z_t<\mu$. Only $Z_\mu$ and the individual $\tau_e(\mu)$ need to be regular here. In particular $\Delta_\mu$ has countable cofinality.

Use a ceiling datum of length $\ell\le\mu^+$ and a domain $d\subseteq I_\mu$ of size at most $\mu$ containing $\mu$. Objects on $d$ have a smaller normal datum $w(u)$ of inaccessible cardinal $t_u$, length $o_u<\min(\ell,t_u^+)$, and an increasing partial injection $u:d\to I_{t_u}$ of size at most $t_u$ taking $\mu$ to $t_u$. Write $\operatorname{dom}u$ for its actual domain. In formulas involving lengths or row maps, $u$ still carries its whole datum.

The argument uses the following consequences of the system at every positive-length ceiling.

* For $\xi<\ell$, the embedding $j_\xi$ has critical point $\mu$, with transitive target $M_\xi$ containing $H_{Z_\mu}$ and closed under $\mu$-sequences. At the seed $m_\xi(d)$ the normal datum is $w_\xi$, the prefix of length $\xi$ at $\mu$. The row map is $j_\xi(\alpha)\mapsto\alpha$ on $j_\xi''d$.
* The measure $E_\xi(d)$ tests whether $m_\xi(d)$ belongs to the image. These are $\mu$-complete ultrafilters and pull back correctly under restriction to smaller domains containing $\mu$. A set is full if it belongs to every one. The normal cardinal can be required to exceed any fixed bound below $\mu$, and the object can be required to cover any prescribed set of fewer than $\mu$ rows. The seed directly verifies both assertions.
* $M_\xi$ computes the earlier systems for $\zeta<\xi$ correctly, including their ordinal rows and seed evaluations on the ordinary tables. The uniform enumeration satisfies $j_\xi(h\upharpoonright\mu)(\mu)=h_\mu$, onto $H_{Z_\mu}$ already on $I_\mu$. The distinguished coordinate and finite ordinal supports provide representatives of individual elements of $M_\xi$.

The smallness assertions used at a seed deserve care. For fixed $t<\mu$, the number of ordinal rows below an earlier image of $Z_t$ is at most $Z_t$ in the ground. A row has a representative consisting of a finite support below $Z_t$ and a function from a set of size $t$ into $Z_t$. Each such ordinal is therefore below $Z_t^+<\mu$. A whole guide vector at this smaller ceiling, as well as the smaller datum itself, belongs to $V_\mu$. Large input row labels from $d$ need not belong to $V_\mu$. They are recovered using standard image rows.

There are at most $\mu$ objects on $d$, by inaccessibility and the bound of fewer than $\mu$ arguments for each map. For the sharper fiber bound choose a surjection $a_d:\mu\to d$ and require
$$
                    \operatorname{dom}u=a_d[t_u].
$$
Here $a_d[t_u]$ denotes the image of the ordinal $t_u$. At the seed this is $j_\xi(a_d)[\mu]=j_\xi''d$. There are then at most $Z_t^t=Z_t$ maps with a given datum of cardinal $t$. If $u$ is inserted, a suitable enumeration of the lower domain is $u\circ(a_d\upharpoonright t_u)$. In particular the images of predecessor domains of size level $t_v$ are exactly the first $t_v$ values of this enumeration. Alternatively one may impose a fiber bound only at the thinning steps where it is needed. Requiring a new arbitrary canonical enumeration after every pure insertion would introduce a further thinning and spoil the literal two-step identities.

## 2. Rectangles and the internal guide argument

An $\operatorname{ED}_\tau(L)$ condition is an array with row set $S\subseteq L$ and length $\gamma<\tau$, with $|S|<\tau$ and entries below the regular cardinal $\tau$. Extension preserves all old entries, enlarges the row set and length, and separates the old rows pairwise on each new column. Transitivity follows since the old rows remain among the intermediate rows. Unions of descending chains of length less than $\tau$ satisfy the separation requirement for every earlier member.

Restriction to fewer available rows, **retaining the length even if no row remains**, is a complete projection. Given a stronger restriction, on each new column choose distinct values for the omitted old rows outside the set of values already used on that column. The forbidden set and the number of needed choices are less than $\tau$. Keep the old columns as they were. This gives a lift, and any incompatible restrictions stay incompatible. The same facts hold for the full product $\mathcal D_\mu(L)$ over all the indicated exponents, and for additional index tags.

Here is a count for the Knaster assertion that does not use regularity of $\Delta=\Delta_\mu$. Even with $\mu^+$ tags a condition has at most $\Delta$ tagged rows and at most $\Delta$ array entries. Set $\chi=2^\Delta$, $\lambda=\chi^+$. For $\lambda$ sets of size at most $\Delta$ one may relabel their union inside $\lambda$. Enumerate the sets as $s_i$, $i<\lambda$. On a club of $\alpha<\lambda$, every $s_i$ for $i<\alpha$ is contained in $\alpha$, by closure under $i\mapsto\sup(s_i)+1$. On the stationary part of this club of cofinality $\Delta^+$, each $s_\alpha\cap\alpha$ is bounded below $\alpha$. Press down the bounds. There are at most $\chi^\Delta=\chi$ possible intersections with the resulting common bound. A subfamily of size $\lambda$ therefore has one root and pairwise disjoint remainders. For completeness, every club contains the supremum of a strictly increasing continuous sequence of its elements of length $\Delta^+$, of that cofinality. The pressing down step follows by taking a diagonal intersection of clubs avoiding the fibers if all fibers were nonstationary. That intersection is club by regularity of $\lambda$, and at any of its stationary-set points the regressive value gives a contradiction.

Match all tag lengths and all root entries, at most $2^\Delta$ patterns. The union of two matched arrays has the same lengths, hence has no new column at which separation from either old array needs checking. This gives $Z_\mu$-Knaster under GCH and works for the countable simultaneous product.

The internal predensity observation at lines 283–291 applies to **any internal set** $D_*\subseteq j_\xi(I_\mu)$, in particular the evaluated row domain $[D]_\xi$. It need not be the literal image of a ground row set. Let an internal maximal antichain on these rows, possibly on a cone and with earlier tags, be given. Inside $M_\xi$ it has at most $\Delta_\mu^+$ entries, whose combined supports have size at most $\Delta_\mu^+$. Include the cone condition's support. Enumerate these rows internally. An external condition extending the cone can be restricted to those rows and recorded by indices in this enumeration, its lengths and its entries. The code belongs to $H_{Z_\mu}$. Thus the restriction is internal. Internal maximality gives a compatible member, and the complete row projection lifts compatibility to the external condition. In the cone argument one first takes a common extension if merely given compatibility with its base.

An earlier vector $U\upharpoonright\xi$ is itself internal in $M_\xi$. Encode its at most $\Delta_\mu$ rows by the finite-support representatives in the earlier systems and record all array data. The combined code lies in $H_{Z_\mu}$ and $w_\xi$ provides the earlier extenders for decoding. This argument does not require the entire external coordinate $U_\xi$ to belong to $M_\xi$.

## 3. Assembly, prefixes and pure changes of boundary

A positive-length block has a domain $d$, a full set $A$ of candidates, and a permanent external vector
$$
                  U\in\prod_{\xi<\ell}
                       \mathcal D_\mu(j_\xi(I_\mu)).
$$
For a candidate $u$ there is an address $C(w(u))$ shared by all maps with the same datum, and
$$
 D_u=\operatorname{dom}C(w(u))\cup\operatorname{dom}u,\qquad
 g_u=C(w(u))\oplus u,\qquad
 R(u)\in\mathcal D_{t_u}(D_u).
$$
The operation $\oplus$ lets the map on the right overwrite the partial address. There is also a vector $V(u)$ at the smaller ceiling. Each $D_u$ has size at most $Z_{t_u}$. The bottom boundary, when present, consists of an address $g$ of size at most $Z_t$ at a fixed lower cardinal $t$, optionally with a rectangle $r$ on its rows. The special initial address has size at most $T$ and no rectangle. All candidates lie above the bottom and cover its address domain. At length zero retain just the boundary.

Write $[F]_\xi$ for evaluation at $m_\xi(d)$. The permanent coordinates must extend $[R]_\xi$, and the initial vectors $U\upharpoonright\xi$ must extend $[V]_\xi$. In addition $[V]_\xi$ must itself satisfy these comparisons with all earlier seed data. This last condition makes the projected lower block available before passing to the actual prefix with the stronger vector.

For $v,u$ in the same block the comparison is
$$
\begin{aligned}
 v\prec u\quad\Longleftrightarrow\quad&
 t_v<t_u,\quad o_v<o_u,\quad D_v\subseteq\operatorname{dom}u,\\
 &\forall\alpha\in\operatorname{dom}v\
       \bigl(u(\alpha)\ge o_u\ \Longrightarrow\ v(\alpha)>o_v\bigr).
\end{aligned}
$$
If $z\prec v\prec u$ then $D_z\subseteq\operatorname{dom}v\subseteq D_v\subseteq\operatorname{dom}u$. An antecedent using $u$ on a row of $z$ first gives $v(\alpha)>o_v$ and then $z(\alpha)>o_z$. This proves transitivity. Whenever $v\prec u$, denote by $v^u$ the object with the same datum and map $v\circ u^{-1}$ on $u[\operatorname{dom}v]$. Row labels in its address and rectangle are pushed forward by $u$ and $V(v)$ is unchanged. Two predecessors of $u$ satisfy the same comparison after this row change, since all row domains are carried injectively and the values of both maps on corresponding rows are unchanged.

Inserting $u$ leaves the upper vector and domain in place, replaces the boundary by $(g_u,R(u))$ and retains all higher normal cardinal candidates covering $D_u$. Below $u$ use domain $\operatorname{ran}u$, vector $V(u)$, boundary transported by $u$, and exactly the objects $v^u$ for $v\prec u$. At length zero there are no lower candidates. The shared-address rule is respected because a single $u$ transports the common address of each predecessor datum, and every contributing predecessor has that address in its covered set.

### The prefix calculation

Define $F_\xi$ by
$$
       o_v<\xi,\qquad
       \alpha\in\operatorname{dom}v,\ \alpha\ge\xi
                       \ \Longrightarrow\ v(\alpha)>o_v .
$$
This predicate is downward closed under $\prec$. If $u$ satisfies it and $v\prec u$, then on each tested row $u(\alpha)>o_u$, so the comparison gives $v(\alpha)>o_v$. For $\zeta<\xi$ the set $F_\xi$ is large for $E_\zeta(d)$. At $m_\zeta$ the order test is $\zeta<j_\zeta(\xi)$. For the row test $j_\zeta(\alpha)\ge j_\zeta(\xi)$ implies $\alpha\ge\xi>\zeta$, and the seed value on that row is $\alpha$.

At $m_\xi(d)$ the candidates of the lower image block, after row transport, are exactly $A\cap F_\xi$. To see surjectivity, a candidate below the seed has normal cardinal less than $\mu$, normal data in $V_\mu$, and a map of size less than $\mu$ on standard rows $j_\xi''d$. Replace each such row by its inverse image. The resulting ground map is small, so its elementwise image is its whole image. Membership in the candidate set is reflected by elementarity. Conversely the complete row support $D_v$ of each ground candidate has size less than $\mu$, so $j_\xi(D_v)=j_\xi''D_v$ is covered at the seed. The two order and row comparisons are precisely $F_\xi$. The same small-support calculation recovers addresses, rectangles and the old boundary, while the vector of each proper smaller candidate is fixed. The lower guide is $[V]_\xi$. Replacing it by $U\upharpoonright\xi$ gives the actual prefix $p^\xi$. At $\xi=0$ this just retains the old boundary.

### Why the recursive thinning works

Start with raw data satisfying the seed comparisons and a full set, possibly a prescribed full subset. Retain a candidate $u$ exactly if the proposed lower block built from the previously retained $v\prec u$ is valid. This is a recursion on $t_u$. Let $A_*$ be the result. Prove $A_*\in E_\xi(d)$ by induction on $\xi$. At $m_\xi$ the tested lower set is exactly $A_*\cap F_\xi$. For every $\zeta<\xi$ it is large by the preceding induction and the prefix calculation. Its seed comparisons hold since the earlier evaluations were unchanged on those large sets and $[V]_\xi$ satisfies the earlier inequalities. The earlier tests of its individual candidates are still valid. Indeed downward closure of $F_\xi$ leaves exactly the same predecessors for each such candidate, and two successive relabelings compose. These lower calculations agree in $M_\xi$ by the seed hypotheses and the row codes. Hence the seed passes its test, completing both inductions.

The distinction between arbitrary thinning and a change of boundary is useful. Arbitrarily restricting a full set can destroy lower fullness at a particular $u$. The preceding recursion repairs this while retaining fullness at every seed. A pure boundary substitution, with the restriction to candidates above the new bottom covering its rows, needs no such additional repair. At every surviving $u$ the change below it is exactly the transported change of boundary with the corresponding cutoff and coverage restriction. The boundary has size below $t_u$ because its bottom lies strictly below $t_u$. Hence these lower restrictions are full, and induction on the ceiling gives validity. In particular the upper part after a pure insertion is valid with exactly its specified candidates. This fact is needed for commutation without extra thinnings.

For the initial domain $\{\kappa\}$, the initial address at $\kappa$ and trivial arrays and guides, the raw tests hold at each seed. Assembly therefore gives an initial condition. All subsequent assertions apply on the cones of this order and on the indicated single-block variants.

## 4. Direct comparison, multiple insertions and transport

Write $p'\le^*p$ for direct extension and $p+u$ for insertion. Direct extension enlarges positive-length domains and strengthens the boundary and vector. Its candidates project to old candidates, their terms extend the old terms, and the normal address is shared. Ordinary extension is generated by direct extension and insertion. Exact restriction composes and the term comparisons are transitive.

### Pushing a direct change past an insertion

For $p'\le^*p$, $u'\in A^{p'}$, let $u=u'\upharpoonright d^p$. Then
$$
                         p'+u'\le^*p+u .
$$
On old rows the overwrite by $u'$ occurs exactly where $u$ already overwrote, since
$\operatorname{dom}u'\cap d^p=\operatorname{dom}u$. Thus the new marker address extends the old one. A higher candidate covering $D_{u'}$ projects to one covering $D_u$. For the lower part, $v'\prec u'$ implies $v\prec u$ on old projections, since $D_v\subseteq D_{v'}$ and all tested inequalities on old rows persist. More precisely
$$
 u'[\operatorname{dom}v']\cap\operatorname{ran}u
                     =u[\operatorname{dom}v].
$$
This follows from injectivity of $u'$ and exact restriction. The transported lower object therefore has exactly the right projection. The bottom boundary, ordinary addresses and arrays extend after transport, and the prospective vectors compare in their original coordinates. The argument only needs projection of a comparison that holds on the larger domain. A comparison need not persist on arbitrary enlarged candidate maps in the other direction.

### Interchange and normal form

Suppose $v\prec u$. Starting with $u$ and then inserting $v^u$ below it gives the same three blocks as inserting $v$ first and then $u$ above it. The top boundary is $(g_u,R(u))$ on both paths. The middle boundary is the transport by $u$ of $(g_v,R(v))$. The old bottom is transported by $v$ on both paths because $v^u\circ u=v$ on its required rows. For the middle candidates both paths give exactly
$$
 \{z^u:z\prec u,\quad t_z>t_v,\quad D_v\subseteq\operatorname{dom}z\}.
$$
For the bottom the candidates are exactly those below $v$, relabelled by $v$. Here transitivity and invariance of the comparison under the simultaneous row change give both inclusions. All ordinary terms undergo the same composite row change and the vectors at the new ceilings are $V(u)$ and $V(v)$ on both paths. Empty lower lengths simply remove the corresponding candidate lists.

Now take any finite derivation of an extension. Move direct steps to the end using the preceding comparison and transitivity, retaining the actual terminal condition. Sort adjacent inversions of the remaining insertions by their distinct normal cardinals. Insertions in independent blocks commute. If a lower insertion is made into the block just created by the higher one, it is by definition $v^u$ for some $v\prec u$. The interchange just proved removes this inversion without changing the result. Each swap reduces the number of inversions. Thus every extension is a direct strengthening of a chronological pure insertion sequence. The argument proves existence and needs no uniqueness assertion for a derivation. A cone below a fixed finite sequence of blocks is a product of the respective block cones, since all further moves are confined to a particular block or its subdivisions, and the corresponding finite derivations can be interleaved.

The reverse of an arbitrary chronological pair is not available. For example, at positive length choose $v$ from the order-zero candidates, an $E_0(d)$-large set. Then choose $u$ of order zero higher in the upper block using the same measure. Both points have order zero. They are chronologically legal, while the block below an insertion of $u$ alone has length zero and admits no further insertion. This also gives an explicit test against replacing all chronological histories by chains under $\prec$.

### The canonical injection on address rows

Consider a boundary with address retained. A direct step includes its domain into the new one. A pure insertion in its block takes old rows by the increasing map of the inserted point onto the transported boundary domain. To identify the composite from the endpoints of any extension, read the addresses at the intervening new markers in decreasing order of cardinal and apply them to the running row. For a chronological sequence $u_1,\ldots,u_n$, the old boundary rows are covered by $u_1$, and
$$
 D_{u_j}\subseteq\operatorname{dom}u_{j+1}
                     \subseteq D_{u_{j+1}} .
$$
The address at $u_j$ has been transported by the next marker, and on every required row it uses the overwrite from $u_j$. Thus descending through these addresses inverts the intermediate changes of input label and returns exactly the transported old row. Direct changes preserve all entries on this route. The normal form then identifies this reading with the actual row transport along any derivation. In particular the injections compose, although an address on all its unused rows need not be injective.

Forgetting the bottom rectangle while retaining its address is a projection. Follow a projected derivation, transporting the old rectangle at insertions and keeping its entries at direct enlargements. No upper candidate test depends on the omitted rectangle. The resulting full extension projects to the desired projected condition. For pure insertions the row transport is onto, giving an actual inverse on the final boundary domain. With intervening direct changes one first restricts a later rectangle to the transported original rows, retaining its lengths, and then pulls it back. Completeness from section 2 ensures that a common strengthening on the old rows can be lifted on the enlarged domain. This is the distinction needed for the projected tests and quotient comparisons.

## 5. Direct bounds and integration

For a descending direct chain of length $\gamma<\mu$ without a boundary, take the union domain and the intersection of the pullbacks of all old candidate sets. Require $t_u>\gamma$. At each surviving $u$ take the unions of its projected terms, and take the union of the permanent guides. The fixed-datum addresses are coherent because they are shared. The cardinal $t_u$ bounds the number of contributing terms, below every relevant rectangle closure cardinal. Evaluation at a seed commutes with these unions since $\gamma<\mu$. Apply assembly. With a full bottom boundary at $t$ this works for lengths below $t^{++}$ by the smallest rectangle factor. With only the address it works for lengths at most $Z_t$, and at the special initial address for lengths at most $T$. Enlarging an ordinary domain by at most $\mu$ rows uses pullback and assembly. Coverage of a newly specified set of fewer than $\mu$ rows is full.

For $\mu$ successive boundary-free direct stages, use only stages $\beta<t_u$ on a candidate and its terms, and all stages in the domain and permanent guides. At each seed the local cutoff is exactly $\mu$, so the contributing stages are the standard $\beta<\mu$. Every earlier restriction and term comparison therefore holds at the seed. This proves fullness and the guide tests for the diagonal bound. At ground objects it gives comparison to stage $\beta$ only above $t_u>\beta$. The simultaneous tests of section 6 of the manuscript use just such a comparison on the higher suffix after insertion.

### Simultaneous codes

At a seed every row of the evaluated $[D]_\xi$ is either in the evaluated domain of $C$ or a standard image row $j_\xi(\alpha)$ from the object. In the first case use its index in the evaluated enumeration of the address domain, of length at most $Z_\mu$. In the second use the ground label $\alpha$, with the instruction to take the inverse under the object map. A fixed tie rule suffices on the overlap. Record lengths and entries together with the row descriptions. Each rectangle has a code in $H_{Z_\mu}$, and the list of at most $\mu^+$ such codes still has hereditary size below $Z_\mu$. The actual earlier guide vectors have simultaneous codes by section 2 above.

Take a row $\beta\in I_\mu$ with $h_\mu(\beta)$ equal to the desired list, adding the row if needed. A row already in the domain can be used. Require its coverage. Reading entry $o_u$ of $h_{t_u}(u(\beta))$ gives the intended code at every seed. Decode relative to the indicated old domain if one was used for the encoding, and require all typing and pointwise comparison tests on a full set. This avoids applying the embedding to an arbitrary external coded function. For a single target in $M_\xi$ one can instead use its distinguished coordinate and its finite ordinal support, adding support rows in $I_\mu$ and using constants for the smaller ordinals. This latter representation need be correct only at $\xi$.

For the simultaneous integration assertion choose a common extension of each designated internal seed rectangle with its external coordinate. After making all these choices, represent the new rectangles and the actual new earlier guide vectors. At the seeds the vector comparisons with both the previous data and the newly selected rectangles hold. Require the indicated pointwise extensions and apply assembly. This gives a direct change in the ground order.

### One-index integration

Let $t_*\le^*p^\xi$ be the desired stronger prefix, and let $r_*$ be the internal boundary rectangle at the seed extending the old rectangle and compatible with $U_\xi$. Use the stronger bottom boundary of $t_*$, include its rows and domain and the representative supports, and install its permanent coordinates below $\xi$. Strengthen $U_\xi$ to extend $r_*$. For $\xi\ge\mu$ include and require the row $\xi$. Define
$$
  c(u)=\begin{cases}\xi&\xi<\mu,\\
                     u(\xi)&\mu\le\xi.
       \end{cases}
$$
At every seed $m_\zeta$ the comparison value is $\xi$. On $o_u<c(u)$ impose projection into the candidate set of $t_*$ and use its stronger ordinary rectangle. This has exactly the required largeness at all earlier measures. On equality use the specified representative of $r_*$. Above equality keep the old rectangle. Wherever a normal datum occurs in $t_*$ use its strengthened address on **all** maps of that datum on every side of the split. This extends the old common address, because a witness for its occurrence in $t_*$ projects to the old table. Enlarging the address only enlarges the ambient rectangle domain. Exact projection prevents a new overwrite on an old entry.

Now represent the new actual earlier guide vectors at every index as the prospective vectors. On the earlier side the seed comparisons include the stronger prefix's prospective vectors. Elsewhere they include the previous ones. Thus the pointwise comparisons can be imposed by thinning. At the actual prefix at $\xi$ every surviving candidate really is on the strict smaller side. For $\xi<\mu$ this is the prefix order test. For $\xi\ge\mu$ apply the prefix row test to the required row $\xi$ itself, giving $u(\xi)>o_u$. Hence the whole resulting prefix directly extends $t_*$. Its prospective vector at the seed is the installed vector. Together with the rectangle represented on equality this proves the required insertion comparisons at $m_\xi$, and so on an $E_\xi$-large set of actual insertions. For $\xi=0$ there are no earlier candidates or coordinates and only the stronger bottom boundary must be installed from the prefix.

## 6. Preparing the tests for all tree histories

A tree of height $k$ over a block $p$ is fat here if its paths are pure chronological insertions into the remaining top block, every leaf has length $k$, and at a nonterminal history $b$ the successor set $B_b$ belongs to some $E_{\xi_b}(d)$ with $\xi_b<\ell$. If several trees are present the notation for a node includes the identity of its tree. Height zero has just the empty branch. A direct change permits pulling a tree back by exact projection and intersection with the currently legal upper candidates, a full restriction. An induction on the levels verifies that the pulled back histories project to old ones and their branch conditions strengthen the old branch conditions. Fewer than $\mu$ colors can be homogenized by working back from the leaves, using the assigned ultrafilter at each node.

We prove the following form of predensity. For any family of fewer than $\mu$ such trees there is a single $q\le^*p$ such that, **for each tree and each $r\le q$**, some $s\le r$ extends the original $p$-condition of a leaf of that tree. One can make the selected leaf the initial list of pure insertions from $q$ in a derivation of $s$, before further insertions and direct changes. This statement uses predensity of each tree separately. It does not require one finite derivation to go through leaves of all members of an infinite family.

Take $\ell>0$ since height zero is immediate. There are at most $\mu$ histories across all the trees. Add to $d$ every index $\xi_b\ge\mu$ as a row, obtaining $d^+$. These are available rows since $\ell\le\mu^+<Z_\mu$. Pull back the candidate set and ordinary terms, and use $\pi$ for restriction to $d$. Call these provisional candidates $A_0$. Their addresses are pulled back using the old normal data. For a history $b$ define
$$
 c_b(u)=\begin{cases}
   \xi_b,&\xi_b<\mu,\\
   u(\xi_b),&\xi_b\ge\mu.
 \end{cases}
$$
For precision one may call $b$ eligible at $u$ whenever each earlier object in $b$ has normal data in $V_{t_u}$ and its row domain is contained in $\operatorname{dom}u$. The earlier values and normal cardinals are small automatically. The ordinal labels of rows are allowed to be large. The bound on a constant index $\xi_b$ is **a required conclusion of the test**, not a precondition for eligibility. This avoids any circular reading of “small parameters” in lines 635–639.

Require, for every eligible $b$, coverage of its designated row if $\xi_b\ge\mu$, or $\xi_b<t_u$ otherwise. Require also
$$
\begin{aligned}
 o_u=c_b(u) &\ \Longrightarrow\ \pi u\in B_b,\\
 o_u>c_b(u) &\ \Longrightarrow\
  T_{u,b}\in E^{w(u)}_{c_b(u)}(\operatorname{ran}u),\\
 T_{u,b}&=\{v^u:v\in A_0,\ v\prec u,\ \pi v\in B_b\}.
\end{aligned}
$$
The superscript denotes the lower system, whose ceiling is $t_u$. Its indicated measure exists in the strict case because $c_b(u)<o_u$.

Here is the full simultaneous verification, which does not intersect $\mu$ unrelated measure-one sets by completeness. Evaluate the whole test at $m_\zeta(d^+)$. There are fewer than $\mu$ trees, and an eligible finite history in the image has maps of size below $\mu$ on standard image rows and normal data in $V_\mu$. Recovering the earlier objects as in section 3 gives exactly an image of a ground history $b$. The designated row is covered at the seed or the constant bound holds, and the comparison value is $\xi_b$.

If $\zeta=\xi_b$, the old projection of the seed is $m_\zeta(d)$, so the equality test holds by membership of $B_b$ in its assigned ultrafilter. If $\zeta>\xi_b$, after inverse row change the strict test is the assertion in $M_\zeta$ that
$$
             A_0\cap F_\zeta\cap\pi^{-1}(B_b)
                         \in E_{\xi_b}(d^+).
$$
Indeed $v$ on the relabelled rows corresponds to $j_\zeta(v)$ under the test below the seed, and projection of this image to $j_\zeta(d)$ is $j_\zeta(\pi v)$. The coverage of its entire ordinary address follows from smallness of $D_v$. The assertion holds by prefix largeness, pullback of $B_b$ and agreement about the earlier system. There is no further test when $\zeta<\xi_b$.

This proves fullness. Apply any required fiber restriction and hereditary thinning to obtain $q$. At each surviving $u$ the strict test can still be used, since the actual lower candidate set there is full in all its lower measures. Intersect this full set with $T_{u,b}$. Every resulting point still has the required original projection. In a later direct strengthening of the lower block the pullback of this intersection stays large. This is the precise persistence needed at a strict crossing.

## 7. Crossing after arbitrary direct changes

Fix one tree and $r\le q$. We maintain a tree history $b$, a sequence $\bar b$ of pure chronological insertions from $q$ projecting onto $b$, and a condition
$$
                       s\le r,\qquad s\le q+\bar b .
$$
Initially $b$ is empty and $s=r$. Within the remaining top block of $q+\bar b$, put the corresponding component of $s$ in chronological normal form with its direct change last. Other components of $s$ can be kept unchanged whenever that top component is strengthened.

Write $v_1,\ldots,v_n$ for this pure chronological suffix of $q$-objects. Because $D_{v_j}\subseteq\operatorname{dom}v_{j+1}$ and $\operatorname{dom}v_j\subseteq D_{v_j}$, every later candidate covers the domains and addresses of the earlier candidates. The same applies to the selected history $\bar b$. Earlier normal data have rank below the next inaccessible. Therefore $b$ is eligible for every point of the suffix and all the comparison values are defined.

Look for the first suffix point $u$ with $o_u\ge c_b(u)$. If there is none, use the remaining actual top block of $s$ and its measure of index $\xi_b$ to append an equality point. The equality predicate on the projection to $d^+$ is large for that measure by the seed computation. The top candidate set is full and projection respects all old terms. Pull the new point through the final direct comparison. This extends $s$ and gives the same pure suffix followed by the projected equality point and then a direct change. Thus this case is reduced to an equality crossing.

### Moving an equality point

Let $x$ be an equality point immediately after the skipped points $v$ of this search. Then $\pi x\in B_b$. We show $v\prec x$ for every skipped $v$. The row coverage and increase of normal cardinal hold by chronology.

* If $\xi_b<\mu$, each skipped $v$ has $o_v<\xi_b=o_x$ and $\xi_b<t_v$. Every row value of $v$ is at least $t_v$ and therefore exceeds $o_v$.
* If $\xi_b\ge\mu$, then
  $$
         o_v<t_v^+<t_x\le x(\xi_b)=o_x.
  $$
  For $\alpha\in\operatorname{dom}v$ with $x(\alpha)\ge o_x$ the monotonicity and injectivity of $x$ imply $\alpha\ge\xi_b$. The skipped point covers the designated row and satisfies
  $$
             v(\alpha)\ge v(\xi_b)=c_b(v)>o_v.
  $$

This gives all clauses of $\prec$. Interchange $x$ leftwards one skipped point at a time using section 4. Skipped points move below $x$. They need not bear the predecessor relation to each other. Each adjacent interchange is an equality of conditions, so the subsequent derivation still applies. The new initial list is $\bar b$ followed by $x$. No previously selected tree point has been crossed.

### Resolving a strict crossing

Assume the first crossing $u$ is strict. Put $\nu=t_u$, $c=c_b(u)$ and $D=\operatorname{ran}u$. Then $c<o_u<\nu^+$ and the lower block immediately below $u$ has positive length. In the pure chronological sequence all subsequent higher insertions take place above $u$, so this particular lower block is unchanged by them. It has the bottom determined by the last preceding point, or the existing bottom if there was none. The actual block of $s$ on this interval is a direct extension, say with domain $D'\supseteq D$.

Use the measure $E^{w(u)}_c(D')$. Require its selected lower object $y$ to be legal in that actual block, to project into $T_{u,b}$, and to satisfy
$$
\begin{array}{ll}
 \xi_b<\mu: & o_y=c=\xi_b,\quad t_y>c,\\[2mm]
 \xi_b\ge\mu: & c=u(\xi_b)\in\operatorname{dom}y,\quad o_y=y(c).
\end{array}
$$
In the constant case $c<\nu$ by the eligibility test at $u$. Thus the lower embedding fixes $c$, its seed has order $c$, and the normal cardinal there is $\nu>c$. In the row case $c\ge\nu$ is a row in $D$. At the lower seed the row image of $c$ is sent back to $c$, exactly the order of that seed. This proves the asserted largeness even when $c$ is moved by the lower embedding. In fact a ground lower point always has $o_y<t_y^+<\nu\le c$ in this case, so imposing $o_y=c$ would give the empty set. The first two requirements are large by the actual lower fullness and by the projected strict test from section 6. Hence the intersection is nonempty.

Insert $y$ in the actual lower block. Push the direct changes past that insertion as in section 4. Its projection to $D$ has the form $x^u$ for a unique $x\prec u$ in the original upper list of candidates, with $\pi x\in B_b$. Uniqueness here is simply recovery by composing the lower map with $u$ and retaining its normal datum. The previous covered boundary below $u$ is transported by $u$, so the projected point covers $u[D_v]$ for each skipped $v$ and the required rows of the already selected history. Consequently $D_v\subseteq\operatorname{dom}x$. The normal cardinal of $x$ lies between the preceding bottom and $\nu$.

In the constant case $o_x=\xi_b$. In the row case projection has retained the row $c\in D$, whence
$$
                  o_x=o_y=y(c)=x(\xi_b).
$$
Thus $x$ is exactly an equality point with the desired old successor. The insertion below $u$ can be performed before the later higher insertions, by the product decomposition. Since $x\prec u$, the interchange of section 4 first places $x$ immediately before $u$. In this order $u$ is still legal, since $D_x\subseteq\operatorname{dom}u$. Now apply the preceding equality calculation to move $x$ before all the skipped points. The strict crossing point $u$ remains available in the upper block. This has produced a stronger $s$ with initial selected list $\bar b,x$.

### Completing the induction

Replace $b$ by $b,\pi x$ and $\bar b$ by $\bar b,x$. The new actual condition still extends $r$ and $q+\bar b$ for the enlarged list. Normalize only the remaining top component for the next search. The next assigned tree index may be smaller than an earlier one. No global increase of measure indices is required. After the finite height of the tree has been reached, the result extends $q+\bar b$ and hence the original branch condition $p+b$, by repeated direct comparison. This proves the stated predensity.

## 8. Consequences for the subsequent arguments

The following checks distinguish the different ways the order is used.

**Direct decisions.** At the first point of a normalized chronological encounter all the remaining insertions are above it. Hence the final lower component at that point is a direct lower choice. A negative projected test has to use that very choice. One cannot freely strengthen the fixed lower parameter of a negative test. In the manuscript the exclusion is taken simultaneously over all direct choices extending the actual prefix, which gives the required quantifier. On the upper side a final rectangle on extra rows restricts to the transported old rows, admitting a compatible old antichain entry and a lifted common extension as in section 4. A positive pure tree permits pulling a whole rectangle back onto the boundary of its base. Its row domain at a cut $\nu$ has size at most $Z_\nu$ and there are at most $Z_\nu^{\Delta_\nu}=Z_\nu<\mu$ possible rectangles for the homogenization.

**Chronological histories and the scales.** For a fixed candidate $u$ at $\nu=t_u$ any legally preceding chronological history has all its row domains inside $\operatorname{dom}u$. Its maps have size less than $\nu$, and their values and normal data lie below $\nu$. There are at most $\nu^{<\nu}=\nu$ such histories. They may include higher-order points than $u$. At $m_\xi$ they are exactly the images of ground chronological histories, since every preceding map uses standard image rows and has size less than $\mu$, and conversely the seed covers all rows of any fixed earlier ground history. The prefix comparison is made on the remaining top block **after** that history. This is why the scale test can be simultaneous over all these histories without moving $u$ past an arbitrary earlier point. The direct comparison in section 4 shows that later domain enlargements only project these histories back to the ones tested and strengthen their lower and rectangle data.

**Top regularity.** At lines 1169–1173 the deciding trees must be constructed successively along one descending direct chain. At each stage start below the preceding choices, taking direct bounds at limits and at the end by the address-only closure through $Z_t$. Pull all the trees back to the final direct bound. Independent choices below a single starting condition need not have a common direct extension.

The different use of histories in lines 1178–1205 is justified. There one explicitly restricts each tree to entries $v\prec u$. The height is finite, and the number of successor indices used across the fewer than $\kappa$ trees on the common domain is at most $\kappa$. Choose $0<\xi<\kappa^+$ above all these indices. At $m_\xi$ the restricted trees read as the old trees with the prefix predicate $F_\xi$ imposed on each node. Each successor set is still large for its assigned earlier measure by section 3. The recorded values are old ordinals below $\kappa$ because the histories are standard images. The lower guide at the seed admits the actual stronger prefix. Predensity in that prefix gives the requested witness inside $M_\xi$, and the test reflects to an actual $u$. Each retained branch can now move below $u$ by the verified adjacent interchanges. The block above $u$ is independent of the branch. This is sufficient to bound the recorded values simultaneously using the lower factor.

**Quotient and neighboring cuts.** The projected boundary domains in a generic system form a directed system of injections by section 4. Equality of labels at any later stage implies equality in each common stage where both labels have already arrived, by directedness and injectivity. Thus two rectangles whose assignments agree on their common rows in the limit agree after transport to any common projected extension. Matching lengths gives a ground union when the two original records and common extension are ground conditions. For neighboring markers a chronological derivation can be truncated at the second marker, ahead of all higher insertions and the final direct step. The truncation is weaker and so belongs to the same generic. If the two markers are consecutive, the block between them has length zero, since any positive length allows an insertion above the lower boundary. Its address and rectangle then factor on the dense set where every rectangle row has been included in the address.

These verifications use only the simultaneous GCH parameters. The key structural point for the negative game argument is that every intervening history is covered in the scale tests, while every interchange invoked for predensity or top regularity is separately justified. The order lemmas by themselves give no conclusion about the finite scores without the remaining cardinal arithmetic, scale and game arguments.

