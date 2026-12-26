# From a long Radin block to the negative hat theorem

## Scope and conclusion

This report checks §§8–10, lines 1161–1413, of *A proposed Radin construction for finite hat games* (26 December 2026). The SHA-256 digest of the source checked was

`7A00026DFB2865919F121019E6A171E380A2FD9D2639251CA1ECDD26CEC10C54`.

I use FA for *Where finite hat games first beat the fair score* and FH for *Finite hat games at every cardinal*. The references below are to their TeX line numbers. The two external game inputs to the continuation are FA, Lemma 5, and FH, lines 384–590.

**Verdict.** The conclusions of §§8–10 follow in the GCH version from the preceding forcing lemmas and the indicated elementary game results. I found no further obstruction in these three sections. The proof needs a descending recursion at lines 1169–1173. Independent choices of the direct extensions there would leave a gap. I give the recursion below, along with the quotient and coding details needed for the other steps.

This is a conditional verification of the last part of the argument. It does not establish the earlier construction of the extender system, the direct decision theorem or the scale lemma. It does not assess the changes beginning in §11.

Let $V$ be the ground of the Radin forcing, **after** the small preliminary forcing. It satisfies GCH above the chosen cutoff $a$. Superscripts on cardinals defining the parameters of a block refer to $V$. At an inaccessible $\mu>a$ the exponents are $2\le e\le s+1$ in the finite case and all finite $e\ge2$ in the simultaneous case. Write

$$
\tau_e(\mu)=\mu^{+e},\quad
\Delta_\mu=\mu^{+s}\ \text{or}\ \mu^{+\omega},\quad
Z_\mu=\Delta_\mu^{++},\quad I_\mu=[\mu,Z_\mu).
$$

In either case $2^{\Delta_\mu}=\Delta_\mu^+$ and $Z_\mu^{<Z_\mu}=Z_\mu$. The two facts needed about the countable product of rectangles are that a condition uses at most $\Delta_\mu$ tagged rows in total and that the minimum coordinate closure is $<\mu^{++}$. The first holds even when their sizes are cofinal in the singular $\Delta_\mu$. The same bound applies to the total number of array entries. All the cardinal arithmetic in this report uses these bounds, with no regularity assumption on $\Delta_\mu$.

## 1. The single block at the top

Fix a starting condition $p$ consisting of one block of length $\kappa^+$, with bottom address at $t$ and no bottom rectangle. Suppose $p$ forces that $\dot f$ maps $Z_t$ cofinally into $\kappa$. Here $Z_t<\kappa$ by ground inaccessibility.

**A necessary reading of lines 1169–1173.** Set $p_0=p$. At stage $\gamma<Z_t$ apply the dense open form of the direct decision theorem to $p_\gamma$ and the set of conditions deciding $\dot f(\gamma)$. Obtain $p_{\gamma+1}\le^*p_\gamma$ and a finite fat tree above $p_{\gamma+1}$ whose leaves decide that coordinate. No homogeneity of the ordinal labels is required. At each limit up through $Z_t$ take a direct lower bound by the address-only closure of lines 498–506. Put $q=p_{Z_t}$ and pull every tree back to $q$. A pulled-back leaf extends its old leaf by normal form and retains its old label. This recursion avoids any directedness assumption on arbitrary direct extensions.

There are at most $\kappa$ finite histories on the resulting domain, so at most $\kappa$ successor indices across all these trees. Fix $0<\xi<\kappa^+$ above them all. Restrict a tree at an object $u$ to histories all of whose entries $v$ satisfy $v\prec u$. The test on $u$ asks that every retained label be $<t_u$ and that a single direct strengthening of the lower block after inserting $u$ make each of the transported leaf families predense. The latter means every extension of that strengthening is compatible with a leaf of each family. One does not need the leaves themselves to lie below the strengthening.

Here is the calculation of the test at $m_\xi(d^q)$.

* The original bottom and the index set $Z_t$ of the trees are fixed by $j_\xi$. In the image, an object below this seed has normal datum in $V_\kappa$ and a map of size $<\kappa$ on standard image rows. It is the image of a ground object. This applies entry by entry to a finite history. Its recorded leaf ordinal is fixed. Consequently every retained label is below the seed cardinal $\kappa$.
* On undoing the row change the lower block is the prefix with vector $[V]_\xi$. It has the stronger actual prefix $q^\xi$ with vector $U\restriction\xi$, by lines 395–419 and the coding of earlier vectors. At each retained history $b$ the successor index $\zeta_b$ is below $\xi$. Its old large set is intersected with the prefix test. At the $\zeta_b$ seed the order inequality holds because $\zeta_b<\xi\le j_{\zeta_b}(\xi)$, and the row implication reduces to $\alpha\ge\xi\Rightarrow\alpha>\zeta_b$. Thus the intersection remains large in the earlier measure as computed in $M_\xi$. The chronological cutoff and coverage requirements for successors agree after the row change.
* All the resulting trees are fat over the actual prefix in $M_\xi$. The stronger permanent vector leaves the ordinary node choices intact. It only strengthens the inherited leaf conditions. The predensity lemma inside $M_\xi$ applies simultaneously to the $Z_t<\kappa$ trees. It gives the required witness.

The test uses the leaf labels and requires no computation of the forcing relation for the original name inside the seed model. Reflection gives an actual $u$ with this property. Strengthen the lower block of $q+u$ by the witness. Every retained branch can be followed by $u$ because $u$ covers each required domain. Every one of its entries can be interchanged past $u$ by the defining test $v\prec u$. Hence this longer branch factors as its transported lower leaf times the unchanged upper block. For each $\gamma$, every further condition is compatible with a branch forcing $\dot f(\gamma)<t_u$. The same condition therefore forces this inequality for every $\gamma<Z_t$, contradicting cofinality.

The length $\kappa^+$ is used to bound all successor indices strictly below the length. No assertion about the length of a generic sequence below a shorter block enters the argument.

## 2. Returning the rectangle and the lower factors

Suppose a full condition forces a cofinal map from some ordinal $\rho<\kappa$. Strengthen by inserting a point of cardinal $t>\rho$ above its last stem. The resulting cone splits into a lower product through $t$, of ground size at most $Z_t$, and the top block. Project to the top block with the bottom rectangle omitted, retaining its address. The projection has a single starting block of the type just considered.

Let $H$ be generic for that projection. The short-sequence lemma with $B=Z_t$ gives no new subsets of $Z_t$ in $V[H]$. In fact all the potential first inserted ceilings are ground inaccessibles above $t$ and hence above $Z_t$. Codes for well-orders on subsets of $Z_t$ give the same successor cardinal $Z_t^+$ in both models. The cardinals and arithmetic through $\Delta_t$ used for the rectangle estimate are unchanged as well.

**The row comparison in the quotient.** Form the direct limit of the boundary domains along $H$ using the composable injective transports of lines 485–496. Each domain maps injectively into this limit. For two conditions, an equality of their row labels in the limit holds already at *any* common projected extension in $H$. Indeed it holds at some common extension by the definition of the limit. Refine that condition and the proposed common extension together in $H$ and use injectivity back to the latter. This proves the assertion for all their row pairs at once. It requires no closure of $H$.

Given $Z_t^+$ quotient conditions, first retain $Z_t^+$ with equal lower factor. Place their tagged rectangles on the limit row set. The delta-system estimate of §3 applies there, since the row bound is $\Delta_t$ and the number of root patterns including lengths is at most $2^{\Delta_t}$. Choose a pair with matching lengths and equal assignments on common tagged rows. Transport the pair to any common projected extension in $H$. Their union there is a ground condition. Both transports use ground conditions and the union is finite. The union makes no new columns, so no new distinctness test on old rows is due. Reinserting it with the common lower factor gives a common quotient extension. This proves the $Z_t^+$ chain condition.

In $V[H]$ choose quotient antichains deciding the $\rho$ coordinates. Their combined set of possible values has size at most $|\rho|\cdot Z_t\le Z_t$. It is unbounded in $\kappa$, since a bound in $V[H]$ would also bound the forced map in the quotient. Thus the starting projected condition forces the existence of a cofinal map from $Z_t$ into $\kappa$. This contradicts Section 1, by the maximum principle. In particular the full forcing preserves the regularity and cardinality of $\kappa$.

## 3. Consecutive markers and the product on a cone

The marker cardinals form a club $C$ in $\kappa$. Unboundedness follows by insertion into the top block. For closedness, given $\beta<\kappa$, first arrange a marker above it. If $\beta$ is still absent, cut the candidates in the block straddling $\beta$ to those of cardinal $>\beta$. This is full at that block's ceiling, and normal form rules out any later insertion in the skipped interval. A zero-length block permits no insertions. Below a positive-order marker, inserting arbitrarily high points below its ceiling is dense. Thus the positive-order markers are exactly the accumulation points in $C$.

For two consecutive generic markers $\mu<\nu$ choose a condition in the filter containing both. Normalize it from the original starting block and truncate the chronological insertion sequence just after $\nu$, dropping the final direct changes if necessary. The truncation is weaker and belongs to the filter. It retains both markers and has no higher marker. The order of $\nu$ must be zero. The first marker of $C$ also has order zero.

Factor out the entire upper block with bottom $\nu$, including its rectangle, and call the resulting model $M$. The short-sequence lemma with $B=\nu^+$ gives no new sequences of length at most $\nu^+$ into $Z_\nu$. This time every possible first inserted ceiling is greater than $Z_\nu$. In particular $\nu$ remains inaccessible in $M$ and the relevant arithmetic below $\nu$ is unchanged. The argument does not require preserving arbitrary long sequences in $Z_\nu$.

Over $M$ the remaining forcing on the specified cones is densely equivalent to

$$
A\times P\times R
=\operatorname{Fn}_{<Z_\mu^+}(I_\nu,I_\mu)
 \times\mathbb P_{\le\mu}\times\mathcal D_\mu(I_\nu).
$$

Here $P$ is the ground lower cone through $\mu$, of size at most $Z_\mu$. The zero-order block at $\nu$ contains only the address and rectangle at $\mu$. A prescribed initial address value is included in the cone. In the displayed product one can enlarge the address to contain all rectangle rows, since there are at most $\Delta_\mu$ of them and its capacity is $Z_\mu$. This gives the original coupled order densely. The address and rectangle conditions in $M$ are ground conditions by short coding into $Z_\nu$. For the first marker only the initial address forcing $\operatorname{Fn}_{<T^+}(I_\nu,T)$ on a cone remains.

In $M$, $A$ is $<Z_\mu^+$-closed and $(2^{Z_\mu})^+$-Knaster. The latter follows by the delta-system estimate for domains of size at most $Z_\mu$. The other two factors together are $Z_\mu^+$-cc by the size of $P$ and the rectangle bound. Consequently the product is $(2^{Z_\mu})^+$-cc, with this threshold below $\nu$. At the first marker the analogous threshold is $(2^T)^+<\nu$. This preserves the regular cardinal $\nu$ in each case. Every limit marker is a cardinal in the full extension because it is a supremum of isolated markers, which are preserved cardinals. This last argument gives no regularity conclusion for limit markers.

## 4. Preservation, names and scales at a marker

Fix a marker $\mu$ and its next marker $\nu$. Such a $\nu$ always exists by unboundedness of $C$. In the factorization of Section 3 take the address factor $A$ next. Write $N=M[G_A]$. By closure over $M$ and the preceding short-sequence calculation, $N$ has no new sequences over $V$ of length at most $Z_\mu$ into the ordinal $Z_\nu$.

**Reusing the projection estimates.** Every individual condition of $P\times R$ and of the high projection can be indexed in $V$ by an ordinal below $Z_\nu$. The lower factor has a ground enumeration of length at most $Z_\mu$ even if its row objects have large transitive closures. The independent rectangle has an enumeration of length at most $Z_\nu$ by $Z_\nu^{\Delta_\mu}=Z_\nu$ in $V$. Thus all high chains shorter than any $\tau_e(\mu)$ in $N$ are old and have lower bounds. The arithmetic through $Z_\mu$ used to select delta systems agrees in $V$ and $N$. At exponent $e$ the high closure further preserves the arithmetic used below $\tau_e(\mu)$ in the quotient argument. The common-extension argument of lines 958–975 uses two ground conditions and one ground high condition, so it still works for newly selected pairs. This is why there is no need to rederive the extender system over $N$.

It follows from the full $Z_\mu$-Knaster estimate that $Z_\mu$ remains a cardinal. At each exponent, $<\tau_e(\mu)$-closure followed by the $\tau_e(\mu)$ chain condition keeps the ground $\tau_e(\mu)$ regular and a cardinal. This reasoning applies separately to all finite $e\ge2$ in the simultaneous case.

**The table calculation at $e=2$.** Let $G_P,G_R$ be the remaining product generics. The high projection at $2$ has the form $(\pi_P,\mathrm{id}_R)$. Write its generic as $(H_P,H_R)$. In $N[H_P,H_R]$ the quotient is equivalent to $P/H_P$, because the remaining $R$-coordinates belong to the directed filter $H_R$. For any final function $f:\mu\to Z_\mu$, choose quotient antichains deciding the individual values of a name for $f$. One may work below a condition forcing its type, using defaults elsewhere. The quotient is $\mu^{++}$-cc, so the combined tables use at most $\mu^+$ entries, with these bounds computed before the quotient.

Code an entry by its coordinate, a ground index for its $P$-condition, and its value. All are below $Z_\mu$. Include enough information to delimit the tables. High closure takes the resulting sequence of at most $\mu^+$ entries back to $N$, and the sequence bound for $N$ takes it back to $V$. In evaluating this code one only asks which listed $P$-conditions lie in $G_P$. There is a hit at each coordinate by quotient genericity, and two hits cannot give different values since $G_P$ is directed in the quotient. This proves

$$
({}^\mu Z_\mu)^{V[\text{full generic}]}
   \subseteq V[G_P].
$$

The code itself may be chosen using both high generics. Only its evaluation needs the lower generic alone. No claim of a single uniform family of quotient antichains across all possible generics is needed. The ground count of codes is at most $Z_\mu^{\mu^+}=Z_\mu$, so the constant functions give equality $Z_\mu^\mu=Z_\mu$ in the final model.

**Limit markers.** If $\mu$ is a limit marker, its order is positive and strictly below the ground $\mu^+$ by the object definition. The scale lemma applies to its block with the fixed earlier blocks in the lower cone. The restriction $C\cap\mu$ belongs to $V[G_P]$, since only the lower product adds points below the fixed marker. On each earlier marker $\lambda<\mu$ we have $Z_\lambda<\mu$ already in $V$. Hence a final product member on $C\cap\mu$ is coded by a function $\mu\to\mu$, extending by zero off this set. Such a function belongs to $V[G_P]$ by the table calculation. Eventual comparison is absolute for these functions. The scales in the lower extension therefore stay cofinal, including in the presence of the independent rectangle.

The same lemma gives a strictly eventually increasing family of length $Z_\mu$ in $\prod_{\lambda\in C\cap\mu} Z_\lambda$. It injects $Z_\mu$ into the set of functions from $\mu$ to itself. In the final extension $\mu$ is an infinite cardinal, whence

$$
Z_\mu\le\mu^\mu=2^\mu\le Z_\mu^\mu=Z_\mu.
$$

**The local maps.** In the generic for $R$ the dense requirements of adding a given row and extending to a given length give a total array on $I_\nu\times\tau_e(\mu)$ at each exponent. Once two rows are together in a condition they are distinct on every later column. For a final set of fewer than $\tau_e(\mu)$ rows the supremum of the thresholds for all its pairs is still below $\tau_e(\mu)$ by preserved regularity. This works even for sets of rows first appearing in the final extension. A ground bijection $Z_\nu\to I_\nu$ gives exactly the required maps on $Z_\nu$.

## 5. The cutoff and the singular-limit hypotheses

Every accumulation point $\eta$ of $C$, allowing $\kappa$, is a strong limit. For any smaller cardinal $\xi$ choose a marker $\lambda$ with $\xi\le\lambda<\eta$. Then $2^\xi\le 2^\lambda\le Z_\lambda<\eta$. The last inequality uses the ground inaccessibility of $\eta$ and the fixed ground definition of $Z_\lambda$. Let $\delta$ be the least regular accumulation point including $\kappa$ among the candidates. Section 2 ensures existence. It is uncountable and strongly inaccessible in the full extension. All earlier nonzero accumulation points are singular strong limits.

Enumerate $C\cap\delta$ increasingly and continuously as $(\nu_i)_{i<\delta}$. Regularity of $\delta$ gives this order type. With

$$
\kappa_i=\nu_{i+1},\qquad
\Theta_i=Z_{\nu_i},\qquad T_{i,e}=\tau_e(\nu_i),\qquad
\bar\kappa_0=\omega,\quad \bar\kappa_i=\nu_i\ (i>0),
$$

the hypotheses of FH, lines 393–423, take the following form at a nonzero limit $\alpha<\delta$.

1. For $0<t\le\alpha$, $\sup_{i<t}\kappa_i=\nu_t$. At a limit this follows by continuity, and at a successor the last term attains the supremum. At nonzero limits $\nu_t$ is a singular strong limit. Each $\bar\kappa_i<\Theta_i<\kappa_i$, and $\Theta_i^{\bar\kappa_i}=\Theta_i$ follows from Section 4, including at $i=0$ by $\omega\le\nu_0$. At nonzero limits $\Theta_t=2^{\bar\kappa_t}$.
2. The regular $T_{r,e}$ lie strictly between $\bar\kappa_r$ and $\Theta_r$. The local maps of Section 4 have domain $\Theta_{r+1}$ and range in $T_{r,e}$ with the required eventual injectivity.
3. At $\nu_\alpha$ the scale lemma supplies a scale for each seat of length $T_{\alpha,e}$. Its domain $C\cap\nu_\alpha$ is order-isomorphic to $\alpha$, so the two eventual orders agree. The lengths are preserved distinct regular cardinals in $(\bar\kappa_\alpha,\Theta_\alpha)$. The proof does not require $\alpha<\nu_\alpha$.
4. The families of size $<T_{i,e}$ for all seats occur at all successor indices, as proved next. Such indices are cofinal in every nonzero limit.

In the countable-exponent case, for any particular team of size $s$ use just $e=2,\ldots,s+1$. Only finitely many scale lengths enter the club intersections in FH. No countably infinite team is involved.

## 6. The game transfers and the rank model

Fix $s$ as in the finite theorem, or any finite $s\ge2$ in the simultaneous case. Write $\mathsf D_s(W)$ for the assertion that, at every positive finite guess length $k$, every nonempty finite list of full-visibility strategies has a common deal from $W$ with average score at most $s2^{-k}$. A family on $X$ consists of binary stacks indexed by $X$.

The entire forcing adds no subsets of $T$ by the short-sequence lemma applied at the original small address. The first possible ceiling is above $a>T$. Every finite strategy list on an enumerated family of size at most $T$ on $T$ can be recorded by a subset of $T$, using ground encodings of finite tuples. Thus each initial witness from FA, §§2–6, retains its property, including every one of the finitely sized team parameters considered separately in the simultaneous case.

The induction takes place in the **final** extension. We show there is a $\mathsf D_s$-family on $\Theta_i$ of size at most $\Theta_i$ for each $i<\delta$.

* At $i=0$, use the factorization at the first marker and FA, lines 319–330, with $X=T$ and trivial lower factor. A ground bijection identifies $I_{\nu_0}$ with $Z_{\nu_0}$. The cone fixes only the given initial partial address. The transfer bound $(2^T)^{+s}$ computed immediately before the address forcing is below the inaccessible $\nu_0$ there. The family in the final extension therefore has size $<\nu_0$.
* For the step $i\to i+1$ put $\mu=\nu_i$, $\nu=\nu_{i+1}$, $X=Z_\mu$. In $M$ the order $P\times R$ is $X^+$-cc. The address order is the full $\operatorname{Fn}_{<X^+}(I_\nu,I_\mu)$ on a cone. Ground bijections identify its domain with $Z_\nu$ and its value set with $X$. Since $\nu$ is inaccessible in $M$, $(2^X)^{+s}<\nu\le |I_\nu|$ there. FA, Lemma 5, applies on these cones to the inductive family, repeating entries to obtain an enumeration of length $X$. The resulting family on $Z_\nu$ has size below $\nu$, hence below every $T_{i+1,e}$.
* At a nonzero limit $\alpha$, the earlier successor steps supply the fourth hypothesis in Section 5. Apply FH, lines 384–590, for each $k$. The union of the countably many families still has size at most $\Theta_\alpha$. For a fixed $k$ restrict any proposed list on the union to the corresponding family. This proves $\mathsf D_s$ on the union.

The quantifier in FA, Lemma 5, is essential. An enumeration on $X$ available in the product extension descends to the $P\times R$ extension by the $X^+$ chain condition and the address closure. For one output, decide its value on successive incompatible lower conditions while strengthening the address. The lower chain condition ends this process after at most $X$ entries. Iterate over the $X$ symbols encoding the enumeration. A bad list on the descended family would remain bad in the product extension since every deal is a finite tuple of existing stacks. This gives the required downward absoluteness. The disjoint copies in the address argument can avoid the fixed cone domain of size at most $X$. Thus this application makes no assumption that the inductive family was present in $M$.

For every infinite $K<\delta$ choose $i$ with $K\le\Theta_i$. A strategy list on $K$ lifts to $\Theta_i$ by using just the initial $K$ positions of each visible stack. Restrict it to the witnessing family and truncate the resulting deal. The score is unchanged, so the requisite fairness holds at $K$. The same forcing extension works for every finite $s$ in the simultaneous case.

**Earlier intervals and the terminal upper bound.** All preliminary position sets have size at most $T$, and the witness families have table codes in $T$. The full forcing preserves these codes, every subset of the earlier position sets, and all cardinals through $T$ as witnessed by well-order codes. The elementary maxima strategies and lotteries persist, since no new stacks on their restricted positions appear. At a finite value $s$, FA, Lemma 2, gives a strict list improvement for $s+1$ seats at any $k\ge2$, since $s2^{-k}+1/2>(s+1)2^{-k}$. Its lower strategy uses a fixed bounded set of positions and hence works at every larger cardinal. Together with the preserved stronger witnesses on earlier intervals and the continued $\mathsf D_s$ bound, this gives the prescribed ordered range. The optional first breakpoint at the successor of the continuum is preserved as it lies within the prepared interval.

**Passage to rank.** In the final extension take $V_\delta$. Since $\delta$ is strongly inaccessible, this is a transitive model of ZFC. Each ordinal $K<\delta$ has the same cardinality status there, since a bijection witnessing a collapse would have rank below $\delta$. All stacks, deals, unrestricted strategies and finite strategy lists for an individual $K<\delta$ have rank below $\delta$, by finitely many power-set and tuple constructions over $K$. Consequently both the fairness assertions and the existence of the improvement lists are absolute. A single sequence of witnesses indexed by all of $\delta$ is unnecessary.

For the pattern $(\infty,3)$ at three guesses, the four-seat upper bound above the continuum is $3/8+1/2=7/8$. A deterministic score is integral, so no four-seat strategy guarantees even one success. The five-seat lower strategy guarantees one success there and the upper bound $3/8+1=11/8$ excludes two. Through the continuum full fairness gives upper bounds $4/8$ and $5/8$, respectively. These are the claimed losses and wins at every infinite length of the rank model. The conclusion concerns lengths **strictly below** $\delta$. It does not give a negative game at the external top $\kappa$ or at $\delta$ itself.
