# Audit of the Radin system and insertion calculus

**Scope.** This report checks §§2–4 of *A proposed Radin construction for finite hat games*, dated 26 December 2026, file `fair_improve.tex`, SHA-256 `7A00026DFB2865919F121019E6A171E380A2FD9D2639251CA1ECDD26CEC10C54`. Line numbers refer to that source. I use the simultaneous version of §§1–10, with GCH before the small preparation, one $(\kappa+\omega+3)$-strong cardinal, and all finite exponents $e\ge 2$. The rank addition is ordinal.

**Conclusion.** The top system, its earlier ultrapower calculations, hereditary assembly, the insertion normal form, the stated direct bounds and both forms of integration work with these parameters. In particular the $\kappa^+$ indices at the top do not require a simultaneous intersection of $\kappa^+$ measure-one sets in a single measure. The constructions below explain how to avoid that intersection. The conclusion is local to the system and operations. It does not verify the later decision, preservation, scale or game arguments, or the alternative hypotheses of §§11–12.

Three conventions are important for the proof.

1. Projection to an older domain $d$ means **exact restriction** of a partial injection to $d$. Its new domain is the intersection with $d$.
2. For insertion at a seed the lower block initially carries the **evaluated prospective vector**. The actual prefix may carry a stronger vector. The integration argument explicitly makes them equal where equality is needed.
3. An arbitrary full restriction may require another hereditary thinning. A restriction solely to a new bottom cutoff and coverage of that bottom's rows preserves hereditary validity without that extra thinning.

## 1. The top datum from one embedding

### The rank calculation (lines 114–150)

Work after the small preparation and choose its cutoff $a$ as in §1. For an inaccessible $\mu>a$ put
$$
\tau_e(\mu)=\mu^{+e},\qquad \Delta_\mu=\mu^{+\omega},\qquad
Z_\mu=\Delta_\mu^{++},\qquad I_\mu=[\mu,Z_\mu).
$$
Where $\mu$ is fixed, write $\Delta,Z$ for $\Delta_\mu,Z_\mu$. Eventual GCH gives
$$
2^\Delta=\Delta^+,\qquad 2^{\Delta^+}=Z,\qquad Z^{<Z}=Z,\qquad |H_Z|=Z.
$$
For the third equality every exponent below $Z$ has cardinality at most $\Delta^+$. For the fourth, code each transitive closure of size below $Z$ by a pointed relation on an ordinal below $Z$. In particular $h_\mu:Z\to H_Z$ can enumerate $H_Z$ already on $I_\mu$. One can arrange $Z$ repetitions of every entry on $I_\mu$ if fresh coding rows are desired.

Here is a way to check the rank budget before using any extender. Put $\lambda=\kappa+\omega$. Tagged finite tuples from $V_\lambda$ can be coded in $V_\lambda$ since every fixed finite increase in a rank below $\lambda$ is still below $\lambda$. If a set $A$ has such a coding with disjoint tags, then $\mathcal P(A)$ has one. Code an ordered list of subsets using disjoint tagged copies of their elements and a reserved arity marker. Iterate this construction at the next two successors. Thus one subset of $V_{\lambda+2}$ can code an arbitrary subset of $V_{\lambda+2}$ as a domain, a relation on that domain, and a distinguished point. Mostowski collapse of a well-founded extensional such relation decodes the pointed set. The construction uses only the common ranks and the fixed tagging rule.

A forcing $\mathbb S\in V_\kappa$ of size below $\kappa$ lifts a strength witness through the same generic. The rank preservation here can be verified without adding another successor to the hypothesis. Start the name hierarchy at $\varnothing$, take sets of pairs of previous names with conditions at successors, and take unions at limits. Evaluation covers the corresponding ranks by the forcing theorem. Through $\kappa$, every individual name produced at an earlier stage has rank below $\kappa$, using regularity and the fixed rank of $\mathbb S$. At the next finitely many stages the ordinary coding of names costs finitely many ranks per stage. Hence at $\lambda$ the individual names are still in $V_\lambda$. From there, if the previous names have codes in $V_\alpha$, encode the set of pairs of their codes and conditions by a subset of $V_\alpha$. The successive decoders are absolute between the ground and the strength target on these common codes. This covers the three remaining successor steps through $\lambda+3$ in the lifted target.

After the small preparation $\kappa$ is inaccessible and GCH holds from $\kappa$ upward. The sizes of $V_\kappa,V_{\kappa+\omega},V_{\kappa+\omega+2}$ are respectively $\kappa,\Delta_\kappa,Z_\kappa$. The pointed-relation coding therefore gives a lifted embedding $J:V\to N$ with
$$
\operatorname{crit}(J)=\kappa,\qquad
H_{Z_\kappa^+}\subseteq N,\qquad J(\kappa)>Z_\kappa.
$$
Indeed the hereditary-size inclusion gives the correct cardinal calculations in $N$ through $Z_\kappa$, and $J(\kappa)$ is inaccessible there. Here and below $V$ denotes the prepared universe. The usual set-extender witness, or equivalently the restrictions of the strength embedding to the sets used in the construction, suffices for the recursion.

### Deriving the sequence (lines 152–208)

Write $Z=Z_\kappa$ in this paragraph. Choose the function $h$ on the smaller inaccessibles and set $h_\kappa=J(h)(\kappa)$. At step $\xi<\kappa^+$ let $w_\xi$ consist of $\kappa$ and the sequence already obtained. On each finite support $b\subset Z$ derive
$$
X\in (E_\xi)_b
\quad\Longleftrightarrow\quad
(w_\xi,b)\in J(X),
\qquad X\subseteq V_\kappa\times[\kappa]^{|b|}.
$$
The index set for an individual measure has size $\kappa$. There are $Z$ supports, and each measure has at most $2^\kappa$ members. Taking transitive closures and the list of preceding extenders still costs at most $Z$. Thus $w_\xi\in H_{Z^+}\subseteq N$ and $w_\xi\in V_{J(\kappa)}^N$. The seed for each measure is legitimate. Projection coherence and $\kappa$-completeness follow directly from the definition.

For clarity, countable completeness of the *family* can be checked before using closure of its ultrapower. Given a countable sequence $(b_n,X_n)$ of measure-one tests, the image under $J$ lists the supports $J(b_n)$ and predicates $J(X_n)$. The original sequence of finite supports belongs to $N$ by the hereditary-size bound. In $N$, match the increasing enumerations of $J(b_n)$ and $b_n$ position by position. The resulting assignment on the union is an increasing function taking $J(\alpha)$ to $\alpha$. It and the common argument $w_\xi$ realize all the image tests. Elementarity gives the required realization in $V$. This argument does not presuppose closure under arbitrary sequences of length $Z$.

The evaluation factor $k:M_\xi\to N$ of the extender ultrapower sends a representative $(f,b)$ to $J(f)(w_\xi,b)$. In particular it gives well-foundedness, and its range contains all ordinals below $Z$ by the singleton generators. Induction on those ordinals shows they are fixed. Since $Z=\kappa^{+\omega+2}$ is correctly defined from $\kappa$ in $N$, it too is in the range and is fixed. Consequently $j_\xi(\kappa)>Z$.

The factor fixes every set of **internal** hereditary size at most $Z$. To see it, enumerate the transitive closure in $M_\xi$ by at most $Z$ ordinals. The image enumeration has exactly the images of the old entries since its index ordinal and every index are fixed. Induction up the membership relation now gives pointwise equality. If a set of hereditary size at most $Z$ in $N$ is in the range of $k$, its preimage has this internal bound by elementarity. Apply this to the distinguished identity class mapping to $w_\xi$ and to $j_\xi(h)(\kappa)$ mapping to $h_\kappa$. Both are the actual intended values. In particular the range of the latter enumeration gives all of $H_Z$ in $M_\xi$, since $N$ computes that structure correctly. This also follows using the true power sets of all ordinals below $Z$ and pointed relations. The argument works for every $\xi<\kappa^+$ with the same $J$ and the same $h_\kappa$.

## 2. What a later seed model can compute

### Set ultrapowers and earlier representatives (lines 166–184 and 210–215)

Fix any admitted datum at ceiling $\mu$, of length $\ell\le\mu^+$. The comparison below applies even when the datum is a smaller one occurring at an inserted point.

* Countable completeness of the finite-support family rules out an infinite descending membership chain in the ultrapower. Take the countably many comparison tests on the unions of the adjacent supports, and realize them simultaneously. The evaluations in $V$ would give a descending membership chain there. Completeness fixes every ordinal below $\mu$ and the generator at $\mu$ lies below $j_\xi(\mu)$, giving the critical point.
* The collapse of the ultrapower with representatives landing in $H_Z$ gives $j_\xi(H_Z)=H_{j_\xi(Z)}^{M_\xi}$. An element of that transitive set has such a representative by changing values on a measure-zero set. The ordinal height of the collapse recovers $j_\xi(Z)$ even though the height need not belong to the collapse.
* If $H_Z\subseteq M_\xi$, both computations of $H_Z$ agree. Enumerations witnessing hereditary size below $Z$ for its members are themselves in $H_Z$. Conversely internal witnesses work externally. The models agree on the cardinals through $Z$, using the size witnesses for ordinals below $Z$ and the fact that $Z$ is a true cardinal.
* Every representative $V_\mu\times[\mu]^n\to H_Z$ belongs to $H_Z$, by regularity of $Z$ and $\mu<Z$. If $\zeta<\xi$, the entire earlier extender $E_\zeta$ is available in $M_\xi$ from the distinguished argument $w_\xi$. Thus $M_\xi$ and $V$ form the same set of representatives, support comparisons and collapses for the earlier **set** ultrapower. All countable lists of tests on finite supports used for its completeness are present. This gives the same $j_\zeta(Z)$, the same values of $j_\zeta$ on $H_Z$, and the same earlier seed tests on the ordinary data. The smaller enumeration function is also the right one, since $j_\xi(h\upharpoonright\mu)\upharpoonright\mu=h\upharpoonright\mu$ and its value at $\mu$ is prescribed.

These observations show why the datum can be tested by sets and why $M_\xi$ recognizes $w_\xi$ as an admitted datum. They do not give the full class map $j_\zeta$ inside $M_\xi$.

For a list $(x_i:i<\mu)$ of members of $M_\xi$, choose representatives $(f_i,b_i)$. The support list belongs to $H_Z$. Apply $j_\xi$ to the list of functions, restrict the result to the first $\mu$ indices, and evaluate those functions at the common distinguished argument and the **original** supports $b_i$. This recovers $(x_i:i<\mu)$ in $M_\xi$. This is the external $\mu$-sequence closure used at a single seed.

A consequence used below is $|j_\zeta(Z)|\le Z$ externally. There are at most $Z$ choices of support and at most $Z^\mu=Z$ ordinal-valued representatives into $Z$. In particular at any smaller inaccessible $t<\mu$, its corresponding ordinal heights are below $Z_t^+<\mu$. All ordinary outputs belonging to those smaller systems, including the prospective vectors at their tops, have rank below $\mu$ when the outer row labels have been removed.

### Object measures and coding rows (lines 217–256)

Let $d\subseteq I_\mu$ include $\mu$ and have size at most $\mu$. The seed $m_\xi(d)$ uses $w_\xi$ and the inverse of $j_\xi$ on $j_\xi[d]$. It is in $M_\xi$ by the sequence closure above. In that model its normal cardinal is $\mu$, its order is $\xi<\mu^+$, and its order is also below $j_\xi(\ell)$. The last inequality is immediate for $\ell<\mu$ and follows from $j_\xi(\mu)>Z$ otherwise. Thus it is a legal object. The seeds commute with exact restrictions of domains. A set is full when it is large for each of the resulting measures $E_\xi(d)$.

There are at most $\mu$ objects on $d$, by inaccessibility of $\mu$ and the small rank of all possible normal data. For a surjection $a_d:\mu\to d$, the equation $\operatorname{dom}u=a_d[t_u]$ holds at every seed, since $j_\xi(a_d)[\mu]=j_\xi[d]$. It gives at most $Z_t^t=Z_t$ maps over a given datum at $t$. This is an available thinning. If retained under a row change by $u$, the enumeration of $\operatorname{ran}u$ can be taken to be $u\circ(a_d\upharpoonright t_u)$. No unrelated fixed enumeration is required to commute with every row change.

A list of length at most $\mu^+$ of members of $H_Z$ lies in $H_Z$ by regularity of $Z$. Choose $\beta\in I_\mu$ encoding it under $h_\mu$. On a domain containing $\beta$ restrict to objects covering that row, and read entry $o_u$ of $h_{t_u}(u(\beta))$. At $m_\xi$ the reading is entry $\xi$ of exactly the given list. Off the successful decoding set one can use any default and then thin. Reusing $\beta$ when already in the domain is harmless, since the operation only reads that row. Alternatively the repetitions specified in §1 allow a fresh row disjoint from any given domain of size $\le\mu$.

## 3. Rectangles and internal compatibility

### Sizes and row projection (lines 260–291)

For a regular $\tau$, an eventually distinct rectangle has a row set of size $<\tau$, a length $<\tau$, and an array into $\tau$. Extension agrees where previously defined and separates the previously present rows at each new column. A descending chain of length $<\tau$ has a union condition. Every required cell appears at a sufficiently late stage, and every separation required by an earlier stage holds in that union.

Row restriction keeps the length, even if no supported rows remain. To lift an improvement on the restricted rows, take the union of the two row sets and the new length. At each new column fill the omitted old rows injectively, avoiding the values already imposed on the retained old rows. Fewer than $\tau$ values are involved. This proves complete row projection and allows compatibility to be checked on the union of the supports of two conditions. It also works coordinatewise in the full products.

At ceiling $\mu$ a condition on at most $\mu^+$ tags and all finite exponents uses at most $\Delta$ tagged rows. At exponent $e$ there are at most $\mu^{+(e-1)}$ rows per tag. There are at most $\Delta$ cells in total as well.

For clarity, let $\rho=2^\Delta$ and consider $Z=\rho^+$ supports of size at most $\Delta$. Relabel their union inside $Z$ and write $S_\alpha$ for the supports in that labelling. Take the club of closure points $\beta$ where $S_\alpha\subseteq\beta$ for all $\alpha<\beta$. At its members of cofinality $\Delta^+$ the intersection $S_\beta\cap\beta$ is bounded in $\beta$. Pressing down gives one bound on a stationary set. Since $\rho^\Delta=\rho$, there are at most $\rho$ possible intersections below this bound. A subfamily of size $Z$ has the same intersection, which by the closure-point choice is the pairwise root. There are also at most $2^\Delta$ possible length lists and root assignments. After matching them, pairs unite with no new columns. This proves the stated Knaster bound even though $\Delta$ has countable cofinality.

For the comparison with $M_\xi$, an internal maximal antichain on the indicated internal rows has size at most $\Delta^+$ there. Enumerate its union of tagged supports internally, including the support of any fixed cone base. This uses at most $\Delta^+$ indices. An external condition restricted to these rows can be coded by their indices, its length list and its entries. The code is in $H_Z$, so the restriction is in $M_\xi$. The same coding applies to a common extension on the supports of two internal conditions, showing absoluteness of compatibility. Internal maximality followed by the row projection now yields external predensity. On a cone the external test condition should first extend the cone base, or be replaced by a common extension if only compatibility was given. The argument works with selected exponents and the earlier tagged factors.

### Two distinct ways to represent rows (lines 293–300 and 523–547)

For the earlier components of a permanent vector $U$, a row below $j_\zeta(Z)$ has a code consisting of a finite support and a function into $Z$. The entire code is in $H_Z$. For $\zeta<\xi$ the decoder in $M_\xi$ uses $E_\zeta$ from $w_\xi$ and the common collapsed set ultrapower. A tagged vector has at most $\Delta$ supported rows and cells, so one list of these codes and its array data is again in $H_Z$. Consequently $U\upharpoonright\xi$ is internal to $M_\xi$, even if some actual row ordinals exceed $Z$. This proof does not require the **current** arbitrary external component $U_\xi$ to belong to $M_\xi$.

The seed rectangle on $[D]_\xi$ needs a different representation. Here
$$
D_u=\operatorname{dom} C(w(u))\cup\operatorname{dom}u,\qquad
[F]_\xi=j_\xi(F)(m_\xi(d)).
$$
Fix in the ground an enumeration for each address domain, of length at most $Z_{t(w)}$, with the empty enumeration allowed. At the seed, a supported row from the address domain can be recorded by an index below $Z$. Any supported row from the object domain is $j_\xi(\alpha)$ for $\alpha\in d$ and can be recorded by $\alpha$ itself. The decoder in the latter case uses the inverse of the object map on its range. Use a tag to distinguish the two choices. An internal rectangle on $[D]_\xi$ then requires only an $H_Z$ code, even if the address enumeration has length exactly $Z$. The enumeration itself stays fixed as part of the decoding procedure. A uniform list of codes for all the rectangles, together with codes for the earlier vectors, can therefore be read as in §2. On enlarging a domain, use the projection to the old domain for all old enumerations and inverse lookups.

Finally a single element of $M_\xi$ has some representative $(f,b)$. Include $b\cap I_\mu$ among the rows of the enlarged domain. Read support points below $\mu$ as constants and the remaining ones via the object map. Requiring the relevant rows covered and the normal cardinal above the small constants gives the right increasing support. At the specified seed this recovers $j_\xi(f)(w_\xi,b)$. A term constructed this way has its intended meaning at the specified index only. The simultaneous representation argument uses the preceding short codes instead.

## 4. Prefix identity and hereditary assembly

The following calculation is central to lines 302–364 and 386–445. Write $w(v)$ for the smaller normal datum, $t_v$ for its cardinal and $o_v$ for its order. An address $C(w)$ is shared by every object with that datum. The map $v$ overwrites the address on its own domain. The relation $v\prec u$ requires $t_v<t_u$, $o_v<o_u$, $D_v\subseteq\operatorname{dom}u$ and
$$
\alpha\in\operatorname{dom}v,\quad u(\alpha)\ge o_u
\quad\Longrightarrow\quad v(\alpha)>o_v .
$$
For $y\prec v\prec u$, coverage passes through $D_v$. On a row of $y$ the last implication first gives $v(\alpha)>o_v$ and then $y(\alpha)>o_y$. This proves transitivity. Within the predecessors of a given $u$, a simultaneous row change by $u$ also preserves and reflects this relation. The sets $D_v$ become $u[D_v]$, and the transported maps have their original output values.

### Exact form of a prefix

Let $P_\xi$ denote the test
$$
o_v<\xi,\qquad
(\forall\alpha\in\operatorname{dom}v)\ 
        [\,\alpha\ge\xi\ \Longrightarrow\ v(\alpha)>o_v\,].
$$
It is downward closed under $\prec$. Indeed a row of a predecessor is covered by its successor, so the successor's strict inequality at that row triggers the predecessor inequality. For every $\zeta<\xi$ the test is large in $E_\zeta(d)$. In that ultrapower the first comparison is $\zeta<j_\zeta(\xi)$. The second is tested at $j_\zeta(\alpha)$ with bound $j_\zeta(\xi)$ and output $\alpha$, giving $\alpha\ge\xi\Rightarrow\alpha>\zeta$.

Consider the lower part at $m_\xi(d)$ in the image of a block, before any further strengthening. Its domain after relabelling is $d$. Each candidate below this seed has normal cardinal below $\mu$, normal datum in $V_\mu$, and fewer than $\mu$ domain rows, all in $j_\xi[d]$. Pulling those labels back gives a ground object $v$. The old range and normal data are fixed and the domain is short, so its image is the entire candidate. Elementarity gives $v$ in the old object set. Its address has fewer than $\mu$ rows too, since $Z_{t_v}<\mu$. Every one of its rows is recovered, including those on which $v$ was undefined. Its rectangle rows move back in exactly the same way, and its prospective vector has rank below $\mu$ and stays fixed. Conversely every ground $v$ satisfying $P_\xi$ gives such a candidate. Coverage of the seed domain is automatic because $D_v$ is a small subset of $d$, and the two order tests are exactly $P_\xi$.

Therefore the lower block at the seed consists of the boundary, the ordinary data restricted by $P_\xi$, and the vector $[V]_\xi$. At $\xi=0$ it consists of the boundary alone. Replacing $[V]_\xi$ by $U\upharpoonright\xi$ strengthens this lower block directly, by the seed inequalities. The result is the draft's actual prefix $p^\xi$.

### The thinning recursion

Start with a full set $A$ and the seed inequalities before the hereditary test. Process candidates in increasing order of $t_u$. Retain $u$ just when its proposed lower block using the already retained $v\prec u$ is valid. The recursion is well founded because every predecessor has smaller normal cardinal. Let the resulting subset be $A'$.

To show $A'$ full, induct on $\xi<\ell$. At $m_\xi$ the lower candidates already retained in the image recursion correspond exactly to $A'\cap P_\xi$. This identification uses that membership of an image object in the retained set is equivalent to membership of the original object in $A'$. For each $\zeta<\xi$ the induction hypothesis makes $A'$ large there, and $P_\xi$ is also large there. Consequently the seed's proposed lower set is full **for the earlier system**. Each retained lower candidate has exactly the predecessors used in its own test, by downward closure of $P_\xi$ and invariance under the row change. Its hereditary test is therefore unchanged. The earlier seed rectangles and prospective evaluations agree with the original ones, as restriction has kept the corresponding seeds. The new top vector for this calculation is $[V]_\xi$, which by hypothesis already extends those earlier rectangles and vectors. Equality of the set calculations in §2 and the codes in §3 make these checks valid inside $M_\xi$. This proves retention of $m_\xi$ and closes the induction. At index zero there are no earlier measures or guides to test.

This argument also constructs a legitimate initial block by taking empty address terms, empty rectangles and empty guides above the prescribed initial boundary. No simultaneous intersection over the measure indices was used.

### Restrictions and changing the bottom

On restricting an assembled block to an arbitrary full subset, the seed inequalities persist. A particular object's projected lower set could cease to be full. Run the same recursion again. In contrast, when changing the boundary to an allowed one with row set $G$ and bottom $t$, impose only $t_u>t$ and $G\subseteq\operatorname{dom}u$. Below a surviving $u$, these restrictions become precisely the cutoff $t$ and coverage of $u[G]$. The number of transported rows is below $t_u$, since $Z_t<t_u$ for a normal bottom, with the corresponding small bound for the initial boundary. Both tests are full at that ceiling. Induction on the ceiling gives the hereditary assertion at each surviving point. The same argument applies when components of the boundary are omitted. Taking the new row set to be $D_u$ and the new bottom to be $t_u$ verifies the upper block of an insertion.

## 5. Normal form, transport and direct bounds

### Exact projections and allowed interchanges (lines 450–496)

Suppose a directly stronger block has a candidate $u'$ projecting to $u$ on $d$. Then
$$
\operatorname{dom}u'\cap d=\operatorname{dom}u .
$$
In particular an old address entry overwritten by $u'$ had already been overwritten by $u$, with the same value. The boundary above the new insertion extends the old one. For the lower block, $\operatorname{ran}u\subseteq\operatorname{ran}u'$, and no new row in $\operatorname{dom}u'\setminus d$ can be sent to an old range value by injectivity. Thus projection to the old range commutes with relabelling the candidates. All comparisons defining $\prec$ on old rows are inherited, all transported terms extend the old terms, and prospective vectors are compared without a row change. This proves that an insertion after a direct step is a direct strengthening of the projected earlier insertion.

For the interchange, suppose a point below a newly inserted $u$ corresponds to $v\prec u$. Inserting $v$ first leaves $u$ available above it by coverage of $D_v$ and the cutoff. The two orders give the following identical pieces.

| Piece | Description in the old coordinates |
| --- | --- |
| Above $u$ | The cutoff $t_u$ and coverage of $D_u$ subsume the requirements at $v$. The boundary is that of $u$. |
| Between $v$ and $u$ | Take predecessors of $u$ above $t_v$ covering $D_v$, transport by $u$, and use the transported address and rectangle of $v$. |
| Below $v$ | Take all predecessors of $v$, which are also predecessors of $u$. The composed relabelling acts by $v$ and the prospective vector is $V(v)$. |

The equality of the bottom transports follows from $(v\circ u^{-1})(u(\alpha))=v(\alpha)$ on the rows in question. Moving direct steps to the end and sorting the finitely many inversions is now legitimate. A reversed chronological pair arising from a lower insertion is precisely one of the permitted pairs. There is no interchange assertion for an arbitrary increasing pair of markers. On a fixed stem each surviving block can then be extended independently.

An old boundary label is transported by an injection at each insertion and by inclusion at each direct enlargement. Read the newly inserted higher markers in decreasing order from the final condition. At each relevant label the address has been overwritten by the covering injection, so this reading agrees with the composition of the actual transports. It depends only on the old and final conditions. Pure insertions give a bijection from the original boundary domain onto the resulting domain. These facts justify pulling a rectangle back after a pure insertion sequence and lifting an upper strengthening when the old rectangle was omitted. Adding that transported rectangle uses only rows already present in the address.

### Closure and the diagonal bound (lines 498–521)

For a chain of direct strengthenings of length $\gamma<\mu$ without a boundary, take the union domain $d$ and intersect the pullbacks of the old candidate sets, imposing $t_u>\gamma$. This is full by projection and the completeness at each index. Use term unions on the projected objects and take the union of the permanent vectors. For a fixed $w$ in the resulting set, each projected candidate has that same datum at every stage, so the address union is shared. The address size is bounded by $Z_{t(w)}$. The local rectangle and vector unions are legitimate since $\gamma<t_u$ and the least exponent is $2$. At a seed the image chain through $\gamma$ has exactly the original indices, and restriction of its seed to any older domain is the corresponding older seed. Hence the evaluated unions are the unions of the evaluations. This gives every seed inequality, followed by hereditary assembly.

The additional bounds at a bottom are as follows.

| Boundary at the bottom | Lengths of direct chains admitting the stated bound |
| --- | --- |
| None | $\gamma<\mu$ |
| Address and rectangle at $t$ | $\gamma<t^{++}$ |
| Address alone at $t$ | $\lvert\gamma\rvert\le Z_t$ and $\gamma<\mu$ |
| Initial small address | $\lvert\gamma\rvert\le T$ and $\gamma<\mu$ |

The full boundary bound comes from the least rectangle closure. The other two use the size of the union of compatible partial functions. A domain enlargement alone is implemented by pullback. Adding a boundary row requires the further full test of its coverage.

For a $\mu$-sequence of direct changes without a boundary, use the union domain and union permanent vector. At a candidate $u$ of cardinal $\nu$, require the projections only at stages $\beta<\nu$ and use their term unions. Take the union of the addresses for that same $w(u)$ over exactly these indices. Every object having this datum uses the same stages. The local unions have length $\nu$, which is below $\nu^{++}$ and within the address bound. At $m_\xi$ the tested initial segment of the image chain has length $\mu$ and consists of the standard stages. At each stage the corresponding domain projection gives its old seed, so fullness and the guide inequalities follow by direct evaluation. Assemble the result. For each fixed $\beta$ its comparison with stage $\beta$ is guaranteed at candidates of normal cardinal greater than $\beta$. This diagonal bound suffices after the indicated cutoffs. Direct closure at length $\mu$ would be a stronger assertion.

## 6. Both forms of integration

### Simultaneous integration (lines 549–568)

At every $\xi<\ell$, suppose an internal rectangle $r_\xi$ on the old $[D]_\xi$ has been chosen extending $[R]_\xi$ and compatible, on the enlarged row alphabet, with $U_\xi$. Choose an external common extension $\widehat U_\xi$ for each pair. This defines the new permanent vector. Use the two coding methods from §3 to form a single list with entries for
$$
r_\xi,\qquad \widehat U\upharpoonright\xi
\qquad (\xi<\ell).
$$
The list is of codes in $H_Z$ and has length at most $\mu^+<Z$. In particular the code for the second entry uses the earlier representative functions. One does not need to place the entire external vector into the current seed model.

Read the code on a row enlargement. On a full set the rectangle and prospective terms have the required local types and extend the old terms. To verify this, use the **same pointwise predicate** at each seed. At index $\xi$ its new values are $r_\xi$ and $\widehat U\upharpoonright\xi$. The latter extends the old evaluated prospective vector because $\widehat U$ extends $U$. Consequently the predicate defines one full set. Also the new prospective evaluation at every index already extends each earlier new seed rectangle and agrees on the corresponding earlier vectors. These are exactly the inequalities before assembly. Apply hereditary thinning. This construction installs every prescribed value and preserves the original comparisons.

### Integration at one index (lines 556–601)

Fix $\xi<\ell$. Let $t_*\le^*p^\xi$ be a directly stronger actual prefix and $r_*$ an internal extension of $[R]_\xi$ compatible with $U_\xi$. Use a representative for each choice at this index. The actual prefix is available in $M_\xi$. Its ordinary data are in $H_Z$, its ceiling datum is $w_\xi$, and its earlier tagged vector has the short representation of §3. The same argument works for an externally specified direct extension of that prefix, since its tagged rows are still earlier rows and its ordinary domain and tables have the same size bounds. In particular the internal and external direct comparisons here agree.

Install the bottom boundary of $t_*$. When $\xi>0$ let $d_*$ denote its domain. Enlarge the old domain to include $d_*$, the new boundary rows, both representative supports, the required coding coordinates, and the row $\xi$ when $\xi\ge\mu$. In the last case $\xi<\mu^+<Z$, so this is a legitimate row. Require its coverage. Put
$$
c(u)=
\begin{cases}
\xi,&\xi<\mu,\\
u(\xi),&\xi\ge\mu .
\end{cases}
$$
For a constant one can impose $t_u>\xi$. At **every** seed $m_\zeta$ the comparison value is $\xi$, using $j_\zeta(\xi)$ as the row in the second case. The three regions therefore behave as follows.

| Region at $u$ | Indices seeing the region | Rectangle and object requirements |
| --- | --- | --- |
| $o_u<c(u)$ | $\zeta<\xi$ | Require $u\upharpoonright d_*$ in the candidate set of $t_*$ and copy its rectangle. |
| $o_u=c(u)$ | $\zeta=\xi$ | Use the prescribed representative of $r_*$ and check its local extension on the old rows. |
| $o_u>c(u)$ | $\zeta>\xi$ | Keep the old rectangle. |

All objects are still required to project to candidates of the original block. The strict-side condition is large at all earlier seeds because the candidate set of $t_*$ is full in the prefix. The equality representative is tested only at its own index. At $\xi=0$ the first region is empty and the prefix supplies only its boundary.

Use the address from $t_*$ for **every occurrence** of a normal datum in its table, keeping the old address at other data. A datum in that table has a witness projecting into the old prefix. Its address therefore extends the old shared address, including for objects of the same datum lying on a different side of the comparison. This global choice keeps every old rectangle legal. The copied rectangles on the strict side use rows of the enlarged address and the projected object, as required.

Take $\widehat U\upharpoonright\xi$ equal to the permanent vector of $t_*$, take $\widehat U_\xi$ to be a common strengthening with $r_*$, and retain the later components. Use the simultaneous code for $\widehat U\upharpoonright\zeta$ at every $\zeta$. At $\zeta<\xi$ the new rectangle evaluation is exactly the corresponding seed value of $t_*$ by domain projection, and $\widehat U\upharpoonright\zeta$ extends its prospective evaluation. At other indices the new prospective value extends the old one. Thus we may require the pointwise extensions, including extension of the prospective terms of $t_*$ on the strict side, by one full thinning. The new seed inequalities follow for the same reason as in simultaneous integration. Assemble and call the result $q$.

The converse direction of the split is essential. **Every candidate of the new prefix at $\xi$ lies on the strict side.** For $\xi<\mu$ the prefix itself requires $o_u<\xi$. Otherwise the covered row $\xi$ in the prefix test requires $u(\xi)>o_u$. Hence every prefix candidate projects to $t_*$ and has all the required stronger ordinary terms. The actual prefix $q^\xi$ directly strengthens $t_*$. Its vector and the evaluated prospective vector now agree, so the lower block of the insertion at $m_\xi$ also directly strengthens $t_*$. At this seed the boundary rectangle extends $r_*$. Reflect the two comparisons with the specified representatives to obtain an $E_\xi$-large set of actual insertions. The conclusion at this stage is largeness for that **one** measure. Further direct thinning preserves the comparisons on surviving projections.

## 7. Interfaces with the later arguments

The checks give the following precise inputs to the rest of the simultaneous GCH construction.

* In the finite-tree argument a strict crossing may use an earlier measure as computed in the later model. The prefix test is large in that earlier measure. Sorting a predecessor past a point still requires the relation $\prec$.
* A positive direct test can use the single-index integration with a lower option extending the **actual** prefix. A simultaneous negative test uses the installed prospective equality at every seed. The direct comparison of surviving lower objects continues to hold after the hereditary thinning.
* In the high projection and scale arguments one may jointly use internal earlier vectors and a current external component. Predensity uses the enumeration of the internal antichain supports. A current external component by itself was never assumed internal. Unions within one seed of length at most $\mu$ use the proven sequence closure. The longer total construction takes its union externally and recodes earlier tagged vectors.
* The full top length $\kappa^+$ is allowed throughout the system and assembly argument. At a proper marker of cardinal $t$ the strict bound $o_u<t^+$ holds. Thus the later use of a proper-length scale at such a marker is compatible with this system. No proper-length bound at the original top has been inferred.

These are the consequences of the local checks. The separate arguments establishing predensity of the trees, direct decision, cofinality of the scales, top regularity and the game transfer still have their own proof obligations.
