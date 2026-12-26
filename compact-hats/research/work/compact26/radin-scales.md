# High projections, short names and the scales in the simultaneous Radin construction

**Audit scope.** This report concerns §7, lines 922–1159, of the 26 December 2026 draft *A proposed Radin construction for finite hat games*, file `fair_improve.tex`, SHA-256 `7A00026DFB2865919F121019E6A171E380A2FD9D2639251CA1ECDD26CEC10C54`. It uses the GCH version with all finite exponents $e\ge2$. References to the draft below are to that file. I checked the uses of §7 in §§8–10. I did not use the variant in §11 or the alternative input in §12.

**Verdict.** I find the three lemmas of §7 valid under the system, operations, finite-tree and decision results of §§2–6. The principal checks are the amalgamation inside a new quotient extension, the conversion of frozen quotient antichains into names on the lower product alone, and the simultaneous choice of bounds for all earlier histories. The last step requires the actual prefix of the block **after** the preceding history. This report establishes the implications from the indicated inputs. It does not independently establish the large-cardinal input, all of the preceding forcing lemmas or the separate combinatorial theorems on hat games.

## 1. Conventions and inputs

Fix a ceiling $\mu$. All cardinal labels in the orders refer to the ground of this forcing. Put
$$
 \tau_e=\mu^{+e},\qquad \Delta=\mu^{+\omega},\qquad
 Z=\Delta^{++},\qquad I=[\mu,Z).
$$
The analogous labels with another ceiling are computed there. The GCH hypothesis is needed only in the relevant high range. In particular $2^\Delta=\Delta^+$, $Z$ is regular, and $Z^\theta=Z$ for $0<\theta<Z$.

The proof uses the following features of the definitions.

* All insertions into the uppermost block retain its top permanent vector. Direct strengthening can strengthen its coordinates alone. A stronger prospective vector at a candidate is subject to the additional seed tests of lines 328–332.
* The lower part of a seed insertion is the prefix of lines 395–419 with the evaluated prospective vector. The actual prefix substitutes the possibly stronger vector $U\upharpoonright\xi$. Ordinary small terms are recovered under the inverse row change. Earlier guide rows have the representative codes of lines 293–300. A list of at most $\mu^+$ small codes can be represented simultaneously as in lines 246–256 and 523–539.
* A projection of an object to an older domain is the restriction with domain exactly the intersection. Ordinary extensions normalize to a chronological sequence of pure insertions followed by a direct change. The fixed blocks give independent cones. An address on an old boundary induces an injection of its row labels into those at every further extension. These injections compose, and a pure series of insertions induces a bijection onto the transported address domain.
* We use the simultaneous **value** tests of lines 871–920 with the lower choices ranging over all ordinary extensions of the indicated lower system. The one-block direct decision theorem, direct closure, and the simultaneous part of Integration are used as stated.

Throughout, a table predense below a condition may include entries weaker than, or incomparable with, that condition. One uses the downward closures of its entries restricted to the cone. We use stronger conditions smaller.

## 2. High projection and the quotient chain condition

### 2.1. The exact coordinates

Start with a finite product of fixed block cones whose last ceiling is $\mu$. Optionally include an independent rectangle factor $\mathcal D_\mu(L)$, or a cone in it. The map $\pi_e$ keeps exponents $f\ge e$ of the last permanent vector and the independent factor. It drops all earlier blocks and retains no boundary coordinate of a smaller ceiling. At length zero only the independent high coordinates can remain.

Every ordinary extension projects to a stronger high condition. For a given high strengthening, substitute just those coordinates, preserving the low coordinates, ordinary terms, object sets and earlier blocks. The old seed inequalities still hold by transitivity, and the hereditary lower tests use the unchanged prospective terms. This gives a direct lift with precisely the requested projection. Each retained component is $<\tau_f$-closed by taking unions, including the old-row separation requirement on new columns. Coordinatewise unions in the full product therefore give $<\tau_e$-closure, with no support restriction across the distinct tags beyond those in the definition.

### 2.2. Counting supports

The following are bounds for the delta-system selection. The target in each row is $(2^x)^+$.

| Selection | $x$ | Coordinates present in the support |
|---|---|---|
| Full product in the ground | $\Delta$ | Ordinary domain, all guide and independent rows |
| Quotient at $e=2$ | $\mu$ | Ordinary domain only |
| Quotient at $e>2$ | $\mu^{+(e-2)}$ | Ordinary domain, guide and independent rows for $2\le f<e$ |

The ordinary domain includes the boundary rows. At a zero-length block use its actual address domain for this purpose. Tag each kind of row separately, including exponent and guide index. At $e=3$ the largest allowed tag count is $\mu^+=x$. This is sufficient. At $e=2$ the tag count disappears altogether. In the full product the sum of the countably many finite successor row bounds is at most $\Delta$. No claim that this sum is strictly below $\Delta$ is needed.

In the high extension the closure preserves $x$, $(2^x)^V$, the successor of that cardinal, and the power set of $x$ in the quotient rows of the table. For the full product the selection is in the ground. First fix all blocks strictly below the last upper block, including any newly inserted lower stem. There are at most $\mu$ choices. This count uses the blocks in their transported coordinates. A label occurring in the stored lower data belongs to the lower alphabet, even if it was obtained by transporting an old large label. At each lower ceiling $t<\mu$ the cone has size at most $Z_t<\mu$, the lower normal data are in $V_\mu$, and the resulting finite lower records have at most $\mu$ possibilities.

Apply the generalized delta-system lemma at $(2^x)^+$ to the tagged sets of size at most $x$. Its arithmetic requirement follows from $\theta^x\le 2^x$ for $2\le\theta\le2^x$. The following data admit at most $2^x$ patterns on the resulting root.

1. Match the lengths of the boundary and unprojected components, including components with empty root support. Match membership and values of the boundary address and the boundary rectangle on common rows.
2. Match the unprojected arrays on the root with their tags. There are at most $x$ cells to specify in total for a fixed pattern of lengths. Their alphabet has size at most $x^+$, and $(x^+)^x=2^x$ in the cases used here.
3. For every ordinary root row and every possible normal datum $w\in V_\mu$, match the value of $C(w)$ there, using an absence symbol for a missing entry. There are at most $\mu$ possible data and the specified values are below $\mu$.

This last match is important because $C$ is shared by all objects with the same normal datum. One need not match the entire off-root address table, nor any of the object-dependent rectangle terms. Thin to a family of the same cardinality with these matches.

### 2.3. Amalgamation in a high generic extension

For the quotient choose any two members of the thinned family. Their high projections belong to one generic filter. Choose a common stronger high condition **in that filter**. In the full-product case all vector coordinates were treated by the root match. Unite the matched low coordinates, obtaining in either case a full permanent vector $U$ and, if present, an independent factor. Equal lengths and agreement on shared entries suffice for these unions. The two conditions and the chosen high condition are ground objects, so the following pair construction takes place in the ground even if the family was new.

Unite the boundary and the ordinary domain, and take the intersection of the pullbacks of the two full sets. On surviving normal data use the unions of the $C(w)$'s. At each seed $\xi$, the two old internal rectangles have internal supports. Restrict $U_\xi$, exponent by exponent, to the union of those supports, retaining its lengths. The result extends both rectangles. It is internal in $M_\xi$ for the following reason. Enumerate the support union internally, code the restriction by indices in that enumeration, lengths and array values, and use $H_Z\subseteq M_\xi$. The code has hereditary size $<Z$ even with all exponents together. This reasoning never requires the entire external $U_\xi$ to belong to its own seed model.

Every required row is in the union of the two seed address domains with the seed object domains. Thus the row coding of lines 523–539 represents the new rectangles simultaneously. When decoding an old support, use the corresponding old projection and its enumeration. Represent also the actual earlier vectors $U\upharpoonright\xi$. They extend the old prospective terms at the seeds and extend all the newly chosen earlier rectangles. Impose the pointwise comparisons on a full set and apply Assembly. The resulting direct strengthening has the specified high part. With no positive-length upper block the boundary and independent unions suffice directly.

This proves $Z$-Knaster for the full product and $\tau_e$-cc for the respective quotients, including new quotient families. The closure and chain condition preserve the indicated $\tau_e$ as regular cardinals. The full-product bound preserves $Z$. These conclusions do not require regularity of $\mu$ in the final extension.

## 3. Short names across a cut

Let $B$ be the indicated bound on length in lines 982–990. In particular, if the bottom is $b$ then $B=b^+$ for a full bottom, $B=Z_b$ for its address alone, and $B=T$ at the initial small address. Let $X$ be a fixed ground value set of cardinality smaller than the lowest fixed ceiling. Use sequences on a fixed ordinal $\eta\le B$. For variable ordinal lengths at most $B$ one may pad with a new symbol.

For a single block use the direct decision theorem coordinatewise, retaining a direct bound at limits and at the end. The length-zero case uses the boundary closure directly. For the inductive step write $t<\mu$ for the last two fixed ceilings, $P$ for the system through $t$, and $Q$ for the last block with its bottom rectangle omitted. Here $B<t$ and $|P|\le Z_t<\mu$. The final address domain on the $Q$ side is still to be determined.

### 3.1. Reducing to a fixed independent rectangle

For clarity, let $r_0$ be the starting rectangle at $t$. Each trial is below $r_0$ in $\mathcal D_t(I_\mu)$ and incompatible with earlier recorded rectangles for the same coordinate and the same $l\in P$. Include the chosen trial rows in the address and restrict the upper objects to cover it. For this one test, project the dense deciding problem to the upper system while allowing a stronger lower choice and a stronger transported trial rectangle. It is dense by reinsertion and projection.

Use a deciding tree in that upper system. On pure leaves, transport is onto the current address domain. Pull back the rectangle witnesses to the base of the tree, then homogenize the lower witness, the pulled-back rectangle and the decision together. The three sets of possibilities have size $<\mu$ since the lower product has size at most $Z_t$, the number of rectangles on at most $Z_t$ rows is at most $Z_t^{\Delta_t}=Z_t$, and $|X|<\mu$. The direct change making the leaves predense can enlarge the address again. Keep the earlier rectangle on its own support. Every further extension of the resulting condition can be refined along a leaf and the actual stronger rectangle transported there. Consequently the common lower choice $l'\le l$ and the improved rectangle $r'$ force the recorded decision upon reinsertion at the new upper base. At zero upper length use an ordinary decision in this product and retain the enlarged address.

The recorded rectangles for one trial search form an antichain, since improvement preserves incompatibility. The full rectangle order is $Z_t$-Knaster on arbitrary ambient rows. Thus no one search can reach $Z_t$ different recorded rectangles, and all searches together require at most $Z_t$ steps in cardinality. At a limit use the union bound on the address and the direct closure with the address alone. The final address domain $S$ contains every recorded row and has size at most $Z_t$.

For a fixed coordinate the resulting pairs are predense in
$$
              P\times(\mathcal D_t(S)\mathbin{\downarrow} r_0).
$$
Indeed against a proposed lower condition $l$ use the search for that very $l$ and its maximal rectangle antichain. Compatibility in the ambient row order is equivalent to compatibility on the final row domain by complete restriction. The recorded lower part strengthens $l$. Compatible pairs have identical values, because a common pair can be reinserted at the common final upper base.

Here and below the transfer of a decision has a useful stronger form. Suppose a lower condition and a rectangle force a statement about the recorded value. Given a further extension of the reinserted condition, restrict its current rectangle to the transported old rows and pull it back. This gives a stronger rectangle on the old domain. Apply predensity with the actual lower condition. A compatible recorded rectangle lifts back to the enlarged row domain by the complete row projection, and the lower parts also have a common refinement. The recorded value must satisfy the statement. This precludes a contrary decision, even after new points were inserted. This argument works equally for an equality and for a strict bound. It does not require the projection omitting the rectangle to be a product with one fixed row order throughout the cone.

### 3.2. Eliminating the independent coordinate from the name

Write $R=\mathcal D_t(S)\mathbin{\downarrow}r_0$ and project $P\times R$ by $(\pi_P,\mathrm{id}_R)$ at $e=2$. In the high extension with filter $(H_P,H_R)$ the quotient is equivalent to
$$
                 P/H_P=\{p\in P:\pi_P(p)\in H_P\}.
$$
The residual $R$-coordinate ranges over a fixed directed filter, so any two choices of it have a common strengthening there. In particular quotient decisions may be recorded using just $P$-conditions, even though the choice of those records may depend on both high generics.

By the quotient chain condition choose deciding antichains with at most $t^+$ entries each. There are at most $B<t$ coordinates. Encode the entire sequence of tables, including the lengths, the entries and their values, using a fixed ground enumeration. Since the high order is $<t^{++}$-closed, a strengthening $(h_P,h_R)$ decides a single ground code for the whole sequence. Lift $h_P$ by a direct change of the last permanent vector to $p_0\in P$.

The frozen tables are valid as $P$-tables on the cone of $p_0$.

* For $p\le p_0$ take a high generic through $(\pi_P(p),h_R)$. Quotient predensity gives a listed entry compatible with $p$ in the quotient. The witnessing condition belongs to the ground set $P$. Thus the compatibility already holds in $P$.
* If two distinct decisions at the same coordinate had a common $P$-strengthening $p\le p_0$, the same high generic would place $p$ below both entries in the quotient. Their values would have to agree.
* In every full generic through $(p_0,h_R)$ the induced quotient generic reads the original value from this table. Thus the $P$-name just constructed, with defaults off the cone if necessary, agrees there with the original product name.

The induction hypothesis now applies in $P$ alone to a sequence of the original length with the original small range. Its direct decision together with $h_R$ lifts by §3.1. This completes the induction. The subsequent no-new-sequence assertion uses an additional quantifier. The range must be smaller than every possible inserted ceiling, so that the decision argument can be restarted below an arbitrary extension. This is satisfied at the uses in §§8–9 of the draft.

## 4. Defining the rows in the scale

Suppose $0<\ell<\mu^+$. Write $C$ for the normal cardinals below this ceiling in the generic. Above every fixed stem, points can be inserted arbitrarily high because the cutoff test holds at every seed. For each $\alpha\in I$ choose a condition in the generic with that row covered throughout its highest block. This is a dense requirement. Call it the starting condition of the row.

Here is the consistency check for the reading. If a chronological insertion sequence has objects $u_1,\ldots,u_n$, every later object covers the preceding boundary domain. At the last new boundary the label $\alpha$ is sent to $u_n(\alpha)$ by overwrite. The preceding boundary has been transported by $u_n$, so on that particular label it gives exactly its previous value. Descending through the new addresses consequently gives $u_j(\alpha)$ at the $j$-th point. A direct change extends all boundary entries by inclusion. Inserting a new point between old points transports the lower address on its entire old domain and overwrites on precisely the covered labels needed for this calculation. Thus subsequent extensions preserve the value at a point already read. Normal form and directedness give a single function above the starting stem. Two choices of starting condition agree above the stem of a common strengthening. Only the used labels need injective transport.

For $\mu\le\alpha<\tau_e(\mu)$ use these readings with default zero on an irrelevant initial segment or outside $\tau_e(\nu)$. The seed equations imply that the two readings of any ordered pair of such rows are strictly ordered below $\tau_e(\nu)$ on a full set of future points. This can be imposed densely from any condition containing both starting requirements. Normal form gives eventual strict increase. The same argument with all rows and factors $Z_\nu$ gives a strictly eventually increasing family of length $Z_\mu$. These statements alone do not yet give cofinality at exponent $e$.

## 5. Cofinality, including simultaneous strengthening of the guides

The proof of lines 1093–1159 uses two different uniformity arguments. The first selects high strengthenings at a fixed seed. The second transfers the result for *all* earlier histories back to ordinary objects.

### 5.1. Which histories must be handled?

Start below any condition forcing $\dot f$ to be a product member. Run the simultaneous value tests of §6 on $\dot f(t_u)$ at each candidate insertion. Denote the resulting direct strengthening by $q$. The table is indexed by the candidate and the chronological history before it, with the relevant projections back to the starting condition. All earlier fixed blocks are part of the lower choices. The table ranges over arbitrary lower extensions in each case. It need only give a name on the indicated cone, with the reinsertion property of lines 914–920.

Fix $\xi<\ell$ and evaluate this table at $m=m_\xi(d^q)$ in $M_\xi$. In the image of $q$, a chronological history $c$ before $m$ has all its normal cardinals below $\mu$. Successive coverage of $D_v$ includes coverage of $\operatorname{dom}v$ and propagates to the next point. Thus every object in $c$ has its map on the standard image rows $j_\xi[d^q]$ covered by $m$. Its graph has size less than $\mu$, its values are below $\mu$ and its normal datum is in $V_\mu$. Relabelling the rows back gives a ground object whose image is exactly this object. Finiteness and elementarity give $c=j_\xi(b)$ for a legal chronological history $b$ of $q$.

Conversely, covering the final $D_v$ of any such nonempty $b$ is automatic at the seed. Its size is less than $\mu$ and so its image consists of standard image rows. The cutoff at $t_v$ also passes. The empty history is legal as well. Consequently this enumeration is exact and has at most $\mu$ members by the size of the object set. The test uses **all** chronological histories. An earlier point in this argument need not have order below $\xi$. The condition $v\prec u$ appears when testing a lower insertion after $u$, a different operation.

### 5.2. Lower system and independent test rectangle

For $b$ as above, let $L_{\xi,b}$ be the product of the fixed earlier blocks, the new lower blocks of $q+b$, and the prefix at $\xi$ of the **remaining upper block of $q+b$**. The last component carries its current bottom boundary and the actual earlier guide vector $U\upharpoonright\xi$. This specification includes the cutoff and coverage induced by $b$. At $\xi=0$ this prefix has only its boundary.

The seed calculation of lines 395–419, applied after $b$, gives this lower starting system first with $[V^q]_\xi$ in the prefix. The ordinary lower rows and terms are recovered by inverse relabelling. Inserting $b$ retains the top prospective terms on surviving candidates. The vector $U\upharpoonright\xi$ extends $[V^q]_\xi$ and can be substituted alone. The resulting lower condition is internal by the earlier guide codes, and is below the evaluated starting lower choice in the table by the direct comparison lemma. The other factor of the table is
$$
 R_\xi=\mathcal D_\mu([D^q]_\xi)\mathbin{\downarrow}[R^q]_\xi.
$$
Its rows and initial rectangle are independent of $b$. This is where it matters that the boundary at $m$ is formed from its own address and map, regardless of earlier insertions. Restrict the evaluated name to this product. Denote it by $\dot y_{\xi,b}$, with values below $\tau_e$.

This use of the table is internal by evaluation of the image of the original table and restriction to the actual cone. No code for the entire original name in $H_Z$ is required. The restriction may depend on $b$ in its low data. The two groups of high coordinates have the same labels for every $b$ at fixed $\xi$. They are the earlier guides indexed by $\zeta<\xi$ and the independent rectangle on $[D^q]_\xi$, at exponents $f\ge e$.

### 5.3. What the internal density statement supplies

Work in $M_\xi$ on the cone just described. Below any high pair $a$, the high forcing is $<\tau_e$-closed and the quotient is $\tau_e$-cc by §2. The computation of these parameters in the seed model agrees with the ground computation by the stated system hypotheses. In the high extension take a deciding maximal antichain in the quotient for the single value. If $v_i$ are its decisions, then
$$
                     \sup_i(v_i+1)<\tau_e.
$$
Regularity and the size of the antichain give this strict inequality. A high strengthening decides the ordinal on the left, say as $\beta_{\xi,b}$. The projection theorem now says that this stronger high pair with the original low data forces $\dot y_{\xi,b}<\beta_{\xi,b}$. Indeed every full generic through this pair induces a quotient generic to which the bound applies. This proves density in the high coordinates of the conditions giving a ground strict bound. In particular the bound works for **all** lower choices in that cone. A bound proved after just one particular strengthening of a low choice would be insufficient.

### 5.4. Compatibility with the external vector

Here is the joint predensity argument with the cones made explicit. Maintain an external vector $U^a$ extending the initial one. At stage $\xi$, also maintain an internal rectangle $r_\xi^a$ on $[D^q]_\xi$, initially $[R^q]_\xi$, extended by $U^a_\xi$. Keep the low parts of both fixed. The earlier external vector $U^a\upharpoonright\xi$ is recoded in $M_\xi$ from representatives. This holds even after it has been strengthened at previous stages. Use these current high parts as the base of the internal search for each successive history.

Inside $M_\xi$, choose a maximal antichain in the dense set of high pairs from §5.3 below this base. The high-only row products satisfy the same $Z$-Knaster estimate as the full rectangle product. Hence the antichain has at most $\Delta^+$ entries, using at most $\Delta^+$ tagged rows in total. Include the support of the base as well. Enumerate the rows internally. The external earlier components and the external component at $\xi$, restricted to these rows with lengths retained, have a joint code of hereditary size less than $Z$ by the enumeration. This code belongs to $M_\xi$. The resulting internal restriction is below the base. Thus an antichain entry is compatible with it inside $M_\xi$. Complete row projection lifts this compatibility back to the full external row sets. The earlier row alphabets agree in the two models. For the current component the independent row set $[D^q]_\xi$ is contained in the full external row set $j_\xi(I_\mu)$.

Use a common external extension in the high coordinates of these tags, leaving all other coordinates unchanged. Keep as the new $r_\xi$ the **internal** rectangle supplied by the chosen pair, with its fixed low part. The newly chosen external vector extends it. The earlier vector extends the earlier part of the pair as well. This procedure never needs $U^a_\xi$ itself to be internal. At the next history the new internal base is the actual strengthened earlier vector together with the retained internal rectangle. In particular every previous bound remains forced when restricted to the corresponding earlier history's cone. A later index may further strengthen the old external component at $\xi$, while preserving the already chosen internal rectangle there.

Within one index the construction can enumerate the histories in order type at most $\mu$. At limits the internal unions exist by $\mu$-sequence closure of $M_\xi$. The external unions are legitimate by coordinatewise closure. Over all indices, the order type of the recursion has cardinality at most $\mu$ for $\ell<\mu^+$ and is thus within every closure used here. The weaker bound $\mu^+$ in the manuscript suffices for external unions as well. No $\mu^+$-sequence closure of one seed model is used. At entry to a later seed the whole earlier vector is again available by the representative coding argument.

Write $U^*$ for the final vector and $r_\xi^*$ for each retained internal rectangle. For each $\xi$ put $\beta_\xi=\sup_b\beta_{\xi,b}<\tau_e$. The supremum over $\xi<\ell$ is still below $\tau_e$. The relevant inequalities hold for the actual earlier vectors of $U^*$ and the retained rectangles, by monotonicity on each cone.

### 5.5. Transfer back to all future markers

Apply simultaneous Integration to install the rectangles and the final actual earlier vectors. Represent the list of bounds by a uniform coding row, and denote its value at $u$ by $\widehat\beta(u)$. Choose
$$
            \mu\le\alpha<\tau_e,\qquad
            \alpha>\sup_{\xi<\ell}\beta_\xi.
$$
Include the row and require $\widehat\beta(u)<u(\alpha)<\tau_e(t_u)$. This is full by direct evaluation at each seed.

For the history requirement, take the single set of candidates in this strengthened block for which the following statement holds. For every eligible chronological history before the candidate, the resulting lower condition and the restriction of the candidate rectangle to the old test rows force the represented strict bound on the corresponding value table. This is a set predicate, for example by excluding compatibility with every table entry deciding a value at least the proposed bound.

To see fullness, evaluate at $m_\xi$ on the enlarged domain. Every history there is again the image of a ground history of the strengthened block. Its projection is among the histories processed at $\xi$. Direct comparison after that projection shows that all preceding blocks and the new prefix extend the tested lower system with its final actual guides. The rectangle projected to the old rows extends $r_\xi^*$. Hence the bound holds for each history. This proves membership in each seed measure by **one universal test**. It avoids any intersection argument for $\mu$ arbitrary measure-one sets in a merely $\mu$-complete measure. After hereditary thinning there are fewer eligible histories and the lower comparisons only strengthen, so the statement persists.

Finally, for an actual new marker normalize the extension in the original highest block to a chronological history followed by the candidate and then any later insertions and direct changes. The represented strict bound applies to this history. The reinsertion argument of §3.1 transfers it to the original name, giving
$$
                 \dot f(t_u)<\widehat\beta(u)<u(\alpha).
$$
Beyond the stem of a common strengthening with the chosen starting condition for the row, the last term is exactly the scale reading. This establishes eventual strict domination densely for each name. The argument gives the assertion for each ground integer $e\ge2$ in the same forcing extension. It does not require simultaneously bounding all names or all exponents at one condition.

## 6. Use in §§8–10

### 6.1. Projected upper forcing in the regularity argument

In lines 1212–1237 the upper block with bottom address at $t$ and no rectangle satisfies the last part of the short-sequence lemma for sequences of length $Z_t$ into $2$. This preserves the arithmetic needed for the rectangle selection. In particular well-order codes on subsets of $Z_t$ give the same $Z_t^+$, and the lower cardinal and power-set computations needed for the delta-system lemma are unchanged.

For the quotient, among $Z_t^+$ proposed conditions first match the lower factor of size at most $Z_t$. In the projected generic take the directed limit of the boundary row sets along the transport injections. They commute under further extensions. Each map into the limit is injective, and if two old labels coincide there, they agree at any common later stage in the filter. For the latter statement, pass to a further common stage with a witness for the equality and use injectivity. Thus the rectangles can be regarded as arrays on one label set. Match lengths and values on common rows there. At a common projected extension in the filter, transport both rectangles and take their union. This construction uses ground conditions and ground transport maps for a single pair. It supplies the claimed compatibility in the quotient.

For clarity, if the original condition forces a cofinal map from $\rho<t$, the quotient over *every* generic through its projection forces this on the projected cone. The union of the possible values from the deciding antichains in each such extension has size at most $Z_t$ and is cofinal. By the forcing theorem the single projected starting block thus forces the existence of a cofinal map from $Z_t$. This is the assertion to which the separate top lemma applies. The scale lemma is used only at the shorter normal ceilings.

### 6.2. Preservation across a neighboring cut

Let $\mu<\nu$ be consecutive markers in lines 1254–1347. For the upper system with full boundary at $\nu$ the short-sequence result applies to length $\nu^+$ with values in $Z_\nu$. Every subsequently inserted normal ceiling above $\nu$ is a ground inaccessible exceeding $Z_\nu$. In the resulting model the address order at $\mu$ is the whole indicated partial function order on its cone, since all its individual conditions have such ground codes. Its $<Z_\mu^+$-closure leaves no new sequences over the ground of length at most $Z_\mu$ into $Z_\nu$.

Consequently the pair of orders left at this point,
$$
               \mathbb P_{\le\mu}\times\mathcal D_\mu(I_\nu),
$$
can use the proof of §2. Here are the absoluteness checks.

1. The fixed lower factor admits a ground enumeration of length at most $Z_\mu$. A high vector in the projected lower order can likewise be represented by an index in a ground enumeration. An independent rectangle is coded by its tagged rows in $I_\nu$, lengths and symbols, using at most $\Delta_\mu$ entries up to cardinal coding. In the ground, $Z_\nu^{\Delta_\mu}=Z_\nu$. In particular every chain of high conditions of length below $\tau_e(\mu)$ can be coded by an old sequence of length at most $Z_\mu$ with entries in $Z_\nu$. The high closure proof still works.
2. Arithmetic through $Z_\mu$ used in the full selection is unchanged. For the quotient selection only the smaller cardinals and arithmetic from §2.2 are required after the high forcing. A candidate family may be new in either selection. The amalgamations need two ground members and, for a quotient, a ground high condition in the projected filter. No new measure-one intersection or guessed generic over a seed model is involved.

This verifies the uses of the full and quotient chain conditions and the preservation of $Z_\mu$ and the regular $\tau_e(\mu)$ here.

### 6.3. Evaluating old codes and keeping cofinality

For a function $\mu\to Z_\mu$ project at $e=2$. Each of the $\mu$ deciding antichains in the quotient has at most $\mu^+$ entries. As in §3.2 it suffices to list conditions of $\mathbb P_{\le\mu}$ and their values. The entire list has size at most $\mu^+$. Its code is old by high closure followed by the preceding short-sequence calculation. There are at most $(Z_\mu^{\mu^+})^V=Z_\mu$ possible ground codes. The particular code used may depend on the high generics.

In the actual full extension such a code is evaluated using the lower generic alone. For each coordinate inspect the entries whose lower condition belongs to that generic. The quotient forcing theorem guarantees a hit and agreement on the chosen code. A fixed default in all ill-formed cases gives a total evaluation rule for arbitrary codes. Thus all these functions are in the extension of the ground by the lower generic, and there are at most $Z_\mu$ of them there by counting the codes. Constant functions give the reverse bound.

At a limit marker $\mu$ the set $C\cap\mu$ is determined in the lower extension. Every product member in the final extension is coded by a function $\mu\to\mu$, extending by zero off the marker set, because all earlier factors are below $\mu$. It therefore belongs to the same lower extension. The old eventual comparisons are absolute on this fixed domain, so cofinality of the scales persists. The strictly increasing family with factors $Z_\lambda$ for $\lambda\in C\cap\mu$ likewise injects $Z_\mu$ into the functions $\mu\to\mu$. Since $\mu$ is an infinite cardinal in the final extension, these functions have cardinality $2^\mu$. This gives the other inequality in $2^\mu=Z_\mu$.

The generic independent rectangle supplies all row values at cofinally many lengths by density. Two rows already present have distinct values on every later column. Regularity of the preserved $\tau_e(\mu)$ bounds the onset of this separation over all pairs from any smaller set of rows, including sets first appearing in the final extension.

### 6.4. The parameters passed to the game argument

At a nonzero limit $t$ in lines 1360–1374 the continuous enumeration $i\mapsto\nu_i$ for $i<t$ is an order isomorphism onto $C\cap\nu_t$. It carries the bounded ideal to the bounded ideal, with no regularity assumption on $t$. The distinct regular scale lengths are the preserved ordinals $\tau_e(\nu_t)$, each strictly between $\nu_t$ and $Z_{\nu_t}=2^{\nu_t}$. Their definition as successors refers to the ground throughout. No identification with newly computed successor cardinals is necessary. This verifies the scale parameters supplied to the separate combinatorial argument. At the initial small address the short-sequence result also gives no new subsets of $T$.

## 7. Suggested clarifications to the proof

I found no change needed to the forcing or to the hypotheses of §7 for this case. The following short additions would make the scope of the arguments easier to check.

* At lines 949–955 explicitly match the lengths of all retained arrays, even those without root rows. At length zero use the address domain in place of the positive-length ordinary domain.
* At lines 1021–1027 specify the search for each actual lower condition and the restriction to transported old rows in any contrary extension. This explains both predensity on the final domain and the transfer under enlargement of that domain.
* At lines 1107–1138 explicitly state that the prefix carries the boundary after the history and that the base for every internal search is the current earlier vector together with the retained internal rectangle. Maximality is taken below that base. Earlier bounds hold on the full low cone.
* At lines 1149–1155 state the universal history test as incompatibility with all excessive-value entries on the projected old rows. This isolates the one fullness argument from any appeal to a long intersection.
* At lines 1320–1329 distinguish the choice of an old code, which may use both high generics, from its evaluation by the lower generic alone.
