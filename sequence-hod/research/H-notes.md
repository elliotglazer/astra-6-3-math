# Working derivations for the coded witness theorem

These notes give separate calculations for the construction in *Coded witnesses and extender records* through *Termination and inheritance*. The [ledger](H-ledger.md) gives locations in the argument and the publication used for countable iteration trees.

## Moving one witness

Work in a choice universe $U$ with unboundedly many Woodin cardinals or unboundedly many strong cardinals. Denote this class assertion by $J$. For each set of ordinals $q\subseteq\lambda$ and ordinal bound $\zeta$, the model sought has height all the ordinals or an inaccessible above $\lambda,\zeta$. It satisfies $\mathsf{ZFC}+J$, contains $q$ and is included in $\operatorname{HOD}^U(q)$.

Here is a useful way to select the data to carry. In $D=\operatorname{HOD}^U$ take a witness $t$ for a fixed bounded matrix

$$
                         \forall u\,\varphi(t,u).
$$

Choose a bijection from an ordinal $\rho$ to the transitive closure of $\{t\}$, with first value $t$. Order the pairs in $\rho^2$ by maximum coordinate and then lexicographically. Each pair has the same predecessor set as in the analogous ordering of all ordinal pairs. Coding the edges of membership by these indices thus gives a single $q\in D$. Keep the field $\rho$ separately, even for an empty edge set. Above the field and code bounds, a transitive choice model containing $q$ and lying inside $\operatorname{HOD}^U(q)$ lies inside $D$, reconstructs the same relation and computes its unique transitive collapse. Its copy of $t$ consequently satisfies the displayed assertion by bounded absoluteness.

The symmetric-system application uses precisely this transfer. In $U$ the sequence version $H^U$ is closed under countable lists of its elements. For each entry choose a definition in a rank, collecting formula numbers, rank indices, ordinal parameters and ordinal sequences. All the required choices can be made from sets by bounding the least suitable ranks of codes first. Interleave the codes. Reconstruction defines the list, and all its entries are already hereditary. This supplies dependent choice. Thus the result on symmetric systems over ordinary HOD applies with $K=H^U$. The bounded form of the system assertion supplies $t$. The transitive model containing $t$ satisfies $\mathsf{ZFC}+J+\Psi_\sigma$.

## Two scales at a position

Choose $v$ above the base, the requested height, $\omega_1+\omega$ and a measurable. In the strong case work in the first inaccessible rank above $v$ satisfying the same class assertion if one exists. Write $B$ for this background, taking $B=U$ otherwise and always in the Woodin case. At each possible position $\beta>v$ use the first two inaccessibles $\tau_0(\beta),\tau_1(\beta)$ strictly above it. Each is isolated, meaning that the inaccessibles below it are bounded there.

For a witness $F$ at critical point $c$ and inaccessible support $\tau$, put

$$
                  \gamma=i_F(c),\qquad a(F)=(\tau^+)^{M_F}.
$$

The rank $V_\gamma^{M_F}$ is the collapse of the terms with functions into $V_c$. To obtain these representatives take the membership test in the constant for $V_c$ and change the values on the complement of that test. The quotient can be computed from $V_{c+\omega}$ and $F$. Since $c$ is measurable and $\tau$ is inaccessible, the number of terms is at most $\tau\cdot 2^c=\tau$. The successor $a(F)$ lies below $\gamma$ by inaccessibility there. Thus

$$
                 \tau<a(F)<(\tau^+)^B .
$$

Countable lists of tests use countably many finite seeds bounded strictly below $\tau$. This explains why agreement below $\tau$ suffices to verify a witness found inside $M_F$ back in $B$. Every such witness of support $\tau$ has the same label in both calculations, strictly below $a(F)$.

To restrict to a smaller isolated support $\xi$, evaluate the restricted terms in the original target. The factor range contains every ordinal below $\xi$. By induction the factor fixes all of them. Surjections onto ranks below $\xi$ with domains below $\xi$ then give equality and pointwise fixation of these ranks. If the new critical image were $\xi$, its measurability in the new ultrapower would give unboundedly many inaccessibles below $\xi$, contrary to isolation in the common rank.

Mark $\beta$ when it has a witness at the first support with critical point $\beta$. At a marked position, all key candidates have the second support. Minimize $a(F)$ independently at each key and retain the entire family attaining the minimum. A step by a retained candidate leaves the first-support calculation intact. Every candidate at the second support afterward was already a candidate before that step, and the chosen key is then empty. This uses the same permission calculation from lower levels and the same finite tests defining the key. Each repetition strictly lowers the successor cardinal of the fixed second support. Distinct later marked positions exceed the used supports by measurability.

## A shared argument in two trees

At a position compare marker presence, then key activity, then every pair of retained answers from opposite sides on common arguments. With no discrepancy below $\beta$, induction in the common predicates gives literal equality of the levels through $L_\beta[q,A]$. In particular the occurrence of a failure in that level in the Woodin permission test is common. The key parameters in the scan range over common background objects. In the final unanimity assertion they may enter the hierarchy at any time.

The predecessor of exit $i$ is the first earlier $j$ with $c_i<p_j$, defaulting to $i$. For $j<i$, preservation of the rank at $j$ makes the two domains of small functions and all critical tests identical. This gives

$$
       V_{i_{j,i+1}(c_i)}^{M_{i+1}}=
          V_{i_{E_i}^{M_i}(c_i)}^{\operatorname{Ult}(M_i,E_i)}
$$

with equal subscripts. In particular the successor sees the same bounded calculation as the internal ultrapower of the exit. The distinction matters when the cutoff carried at the predecessor is below the present position. That cutoff exceeds $c_i$, so its image exceeds the new support anyway.

After a split take alternating first successors of the two branches. Their predecessors give, after discarding an initial term,

$$
                   c_n<c_{n+1}<p_n\le c_{n+2}.
$$

For a function $w:d\to d$ in both limits, $d=\sup_n p_n$, take representatives on the two branches. From the predecessor of a sufficiently late chosen edge the map to the limit omits $[c_n,p_n)$ on ordinals. For $\xi<c_n$, the value $w(\xi)$ belongs to the range of every such map from index $n$ onward by evaluation at the fixed argument. The omitted intervals cover $[c_n,d)$, giving $w[c_n]\subseteq c_n$ eventually.

In the strong case let $S$ be the cardinals with witnesses to every isolated target strictly between them and $d$. All these bounded checks are common. If $S$ is bounded, closure for the first failed target puts the failure for $c_n$ below $c_{n+1}$, where the edge can be restricted to supply the witness. If $S$ is unbounded, closure for the next member of $S$ makes $c_n$ an inaccessible limit of such cardinals. Its rank models the strong class assertion, excluded by the selection of $B$.

In the Woodin case a common quadruple $P,f,g,l$ passes at $d$. Use $\mu=c_{n+1}$, a marker by restriction of the next edge, and write $c=c_n$. Closure at $c,\mu$ puts $t=f(c)$ and $\eta=g(c)$ below $\mu$. Representatives on the chosen branch and fixation below $p_n$ after the edge give

$$
                 i_F(f\upharpoonright c)(c)=t,\qquad
                 i_F(P\cap c)\cap\eta=P\cap\eta.
$$

The common function taking $\xi$ to the first level below $d$ containing a failure at $\xi$, with zero default, is closed below $\mu$ for large $n$. Permission at $p_n$ makes every value on $[c,\mu)$ genuine. The witnesses therefore occur already in $L_\mu$. Restriction to $\tau_1(\mu)<p_n$ gives the required active key.

## Restarting the two trees

At a competition between realizable replies let $d$ be the supremum of positions. Stop if a cutoff is $d$. Otherwise erase any marker at $d$ in every proposed model. This is a current-node move of critical point $d$. Each model retains its own subsets and functions on $d$, since the target is internal and the old objects are restrictions of their images.

Induct on the maximum of the two cutoff images in the fixed true target. Suppose two competing replies on one side each have a first higher marked level containing a failure at $d$. Use these two markers as subsidiary cutoffs. Both cutoffs have images strictly below the same parent cutoff image because the realizations commute on the original root. Both new roots are unmarked at $d$, and all subsidiary critical points exceed $d$. At the subsidiary stop the smaller final cutoff level is common and contains a failure, which consequently belongs to both earlier replies. This contradicts passage for common quadruples.

Select a reply excluding such a higher marker. A first key move with critical point at most $d$ on the opposite side would show the same failure on the selected side by equality through the disputed marked level. Thus all future critical points on both sides exceed $d$. Restart both trees with the post-erasure models. At an accumulation of restarts the roots form a chain, and every cofinal branch passes through them. The commuting realizations define a realization on the chain limit.

## A branch of length $\omega_1^B$

Put $\Gamma=\omega_1^B$. Unbounded restarts directly supply the branches. In the remaining case use the last part following the restarts. Any two realizable source replies at a countable limit there coincide. Only the branches need be unique. The following calculations explain how to express this part of the comparison in one fixed small structure.

1. Name both roots and the two realizations into $V_\Omega^B$ in a higher inaccessible rank $V_\Theta^B$, with $\Omega<\Delta<\Theta$. Use a normal measure below $v$ to homogenize the formulas including Skolem terms. Collapse the hull on the first $\Gamma+1$ homogeneous points to $K$. If a term gives an ordinal below the first point of a final block, fixing its earlier arguments makes the value independent of the final block. Indeed regress on that first point, then use homogeneity on two separated blocks and compare overlaps to a later block. The collapsed sequence is continuous, countable below its last point, and ends at $\Gamma$. The earlier points form a club $C$ of $K$-inaccessibles.
2. For $y<\Gamma$ enumerate $y+1$ by finite partial functions on $\omega$ in $K$. A member of $C$ above $y+\omega$ bounds the size in $K$ of the family of dense sets. Thus in $B$ there is a $K$-generic $g$ through every condition. In $K[g]$ let $W=V_{\bar\Omega}^K$ and $W^*=V_{\bar\Delta}^{K[g]}$. Take a countable elementary substructure of $W^*$ containing $W$ as an element and both ground realization ranges pointwise. Under uncollapse $t:Y\to W^*$ the preimage $S$ of $W$ is a ground with $S[k]=V_\nu^Y$. Here $k,\nu$ are the preimages of $g,\bar\Omega$. Both source roots embed into $S$. The image of $q_*$ is handled as an individual element, regardless of the size of $\bar q$.
3. At an exit lift the copied ground extender $F$ through the small generic. For each critical subset $X=\bigcup_{r\in k}T_r$ given by a ground table, the lifted test at $a$ is positive precisely if some $r\in k$ has $T_r\in F_a$. The evaluation factor is onto the lifted target because a ground term of names can be evaluated pointwise at $k$ before applying the lifted embedding and the seed.
4. For an earlier predecessor $j$ identify the image of $S_j$ under the upper edge with the ground ultrapower by $F$. In a term taking values in $S_j$, the function itself belongs to $S_j[k]$ by regularity of the height. Tabulate in $S_j$ for each argument and condition the check value decided there, when defined. A choice of deciding conditions in $k$ is a low-rank function present also at the exit. Completeness gives one condition on a large set. Its ground row represents the whole term, even for high check values.
5. The map on mixed terms sends $[a,h]$ to $[\sigma_i(a),\sigma_j(h)]$. Equality on critical truth sets proves elementarity. In the small-term rank the two images of $h$ coincide. The copied collapse therefore agrees with $\sigma_i$ also at $\tau_i$ and $a(E_i)$, since both are strictly below the internal critical image. No continuity at the support is required. This carries repetitions and the exact strict predecessor test to the upper tree.
6. A realization $\rho$ of an upper branch over $t$ sends the carried ground to $W$. Restrict there and compose with the branch copy, then with the hull uncollapse back to $V_\Omega^B$. An alternative earlier upper response would supply an alternative realized source response. Thus the countable theorem applies inside $K[g]$. Recursing there and verifying by external induction gives every prefix through comparison stage $y$. The test for a history requires just positive realizations into $W$.

For a fixed side color $u<z<y$ by the existence of a predecessor of the current actual node strictly between $u,z$. Its index is the number $m(y)$ of moves before comparison stage $y$. The top forcing condition decides the true color because every condition has an external generic and all the positive histories agree. Hence the coloring is definable over $K$ from the named objects and homogeneous on $C$. On the club of limit closure points of the move-stage enumeration one has $m(y)=y$. Taking a limit point of $C$ in this club shows the homogeneous color is positive. Varying $u$ cofinally below $z$ now gives $z$ itself as a predecessor by branch closure. Intersect the clubs for both sides.

## Termination and the recovered rank

Collapse a countable elementary substructure containing both terminal branches, and write $u$ for its intersection with $\Gamma$. The two models at node $u$ are the collapses of the two terminal models inside this single hull. Both tail maps are restrictions of one uncollapse, send $u$ to $\Gamma$ and fix smaller ordinals. Their first edges have critical point $u$. A boundary erasure of that critical point could occur only at stage $u$, where competitions are either bounded earlier or accumulate with unique reply. Simultaneous first edges would give contradictory tests of the same image. For distinct stages the later edge restricts to recover a candidate already absent on its side. The low coordinates $h,x$ of the earlier key are in both models at $u$. The higher trace coordinate $y$ merely has to persist in the later exit. Fixation of the evaluated ordinals gives the prescribed equalities there.

Unanimity now supplies a single internal trace $G$ at every active key belonging to the hierarchy. For countable completeness, use the tree of finite simultaneous assignments. An internal ordinal ranking of this tree would contradict the external assignment for any retained witness. In the strong construction, choose a marker beyond the level containing the desired internal rank. The factor of the trace into the image hierarchy fixes the rank below the marker, so internal shortening works.

In the Woodin construction, absence of a failure at $d$ first gives regularity and unbounded internal inaccessibles below $d$. For a predicate $T$ enumerate $V_d$ by $e:d\to V_d$ in rank order. Let $\nu(t)$ be the endpoint enumerating $V_t$. Code membership on the indices, membership in $T$, and the graph of $\nu$ together in $P$. Use the first purported failing isolated target $t=f(c)$ and bound all tagged codes on arguments at most $\max(t,\nu(t))$ by $g(c)$. Passage gives an internal image with the same code below $g(c)$. The endpoint tag ensures that both initial ranges are transitive ranks of height $t$. Equality of the membership codes identifies their enumerations by collapse. The predicate tag then gives the required trace on the whole rank.

Finally, at a true Woodin $\delta>v$, consider the $d\in(v,\delta)$ without failures in $L_\delta$. If unbounded, cut at such a $\delta$ and use these internal Woodins. Otherwise in the full hierarchy choose a predicate-strong critical point above their bound for each quadruple at $\delta$. Stationarily many markers below $\delta$ are available by adding a next-club-member function to a predicate. A marker closed under the first-appearance function for failures supplies permission. Restrict the original predicate-strength witness to the second support there to obtain passage. Thus in this case all true Woodins above $v$ are Woodin in the full hierarchy.
