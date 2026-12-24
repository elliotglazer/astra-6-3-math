# Assignment types, the quotient order and its guides

Work inside the transitive choice model $M$. We use [the profile and tableau conventions](ChB-notes.md) and the [extender system](ChA-notes.md). There is one preliminary profile on the columns $\nu<\zeta$, at critical point $\kappa$, used for all iterations associated with this countable $\zeta$. A mixed list of actual seed lengths $d_\nu\in\{\theta_*,\Theta\}$ enters the guide order. It does not enter the quotient forcing.

Throughout, T1–T8 mean ChB:T1–ChB:T8 and (B)–(E) mean ChB:B–ChB:E of the [paper](../manuscript/sequence-hod.pdf). We use the local input ChA:local. The [claim ledger](ChQ-ledger.md) records where each comparison is needed.

## Q1. Keeping the whole earlier part as a parameter

In a block at $\lambda$ use $J_\lambda=[\lambda,\lambda^+)$. An assignment in column $\nu$ is a function from a subset of $J_\lambda$ of size at most $\lambda$ into $[\lambda,\theta_\nu)$. Set $Z_\nu=H_{\Lambda_\nu^+}$, with $\Lambda_\nu$ retained from the profile even after restriction. Define
$$
\begin{split}
  c_0(a)&=\left(\operatorname{dom}a,\ 
   \{(z,X)\in Z_\nu\times\mathcal P(V_\lambda):
                     U_\nu(\langle a,z\rangle,X)\}\right),\\
  c_{m+1}(a)&=\left(c_m(a),\
      \{c_m(b): b\text{ is an assignment extending }a\}\right),\\
  c_\omega(a)&=\langle c_m(a):m<\omega\rangle.
\end{split}
$$
Write $a\sim_m b$ when $c_m(a)=c_m(b)$. In this notation the critical point, profile and column are held fixed. No infinite-depth extension property is asserted for $\sim_\omega$.

Three facts will be used.

1. At depth zero one can exchange the two assignments in any seed test whose other data belong together to $Z_\nu$. Precisely, suppose a seed is assembled by the same first-order instruction in the ultrapower from $a,z$ with $z\in Z_\nu$. The instruction and its arguments have the same interpretation on these parameters in $V_{j_\nu(\lambda)}$ of the ultrapower. For any $Y\subseteq V_\lambda$ the assertion that the assembled seed belongs to $j_\nu(Y)$ is a test in $c_0$. For $X$ use those input pairs in $V_\lambda$ for which the instruction in $V_\lambda$ succeeds and has output in $Y$. All instructions used below are ordered tuples, interval projections, restrictions to given domains, and copying entries. Every input, intermediate operation and output at the seed has hereditary size below $\theta_\nu$. Their computations are absolute. The earlier profiles, the array of all earlier live assignments, the literal entries, domains and enumerations together have hereditary size at most $\Lambda_\nu$. In particular they fit in one parameter even at a limit of columns. The sets of permitted records are tested as $Y$, not passed as additional parameters.
2. At depth $m+1$, every extension on either side has a matching extension at depth $m$ on the other. This follows from equality of the second coordinates. Domains of matching assignments agree. If one wants only to restrict or reindex a common subdomain, there is no loss of depth. For $m=0$ use the preceding test with the partial bijection of domains included in $z$. At the induction step take an extension of the restricted and reindexed side. Move its additional coordinates to fresh indices avoiding the entire old domain, which is possible since $\lambda<\lambda^+$. Undo the reindexing on the old coordinates and join these new entries to the full assignment. Match the extension at depth $m$. Restriction and reindexing at depth $m$ recover the required match. The argument works in both directions.
3. The codes through $\omega$ are small uniformly in the assignment. If $B_0=2^{2^{\Lambda_\nu}}$, then the number and hereditary sizes of the possible $c_0$ are at most $B_0$. Indeed $|Z_\nu|=2^{\Lambda_\nu}$ by coding pointed membership structures. The recursion $B_{m+1}=2^{B_m}$ bounds the corresponding quantities at the next step. The sequence of codes for one assignment has hereditary size at most $\sup_{m<\omega} B_m<\theta_\nu$, by the strong limit and cofinality assumptions. All comparisons for columns below $\eta$ therefore agree in the higher target at $\eta$. More explicitly the lower assignments, their sets of permitted extensions, the lower seed tests and the graphs of the lower code functions have hereditary size below $\theta_\eta$. The relevant power sets and the recursive computations are the same.

## Q2. Enlarging the alphabet of one column

For a top column use the same comparisons on assignments of any of the three widths $\theta_\nu,\theta_*,\Theta$, always with the one bound $\Lambda_\nu$ of this preliminary column. For the two larger widths take the corresponding seed test. The code of an assignment is the same in every one of these alphabets in which it is defined.

To see this, compute the codes in the large structure $H_\Theta$ with the common predicate $U$ and with the function $(\Lambda,a)\mapsto c_\omega^\Theta(a;\Lambda)$ in its language. By Q1 its values fit in $H_\Theta$. Take the elementary cuts of the support construction in this expanded language. Each $H_d$ contains exactly the assignments into its own alphabet among the assignments in $H_\Theta$, since $\operatorname{cf}d>\kappa$. Here the size restriction on the domain is essential. For the first code, the common seed table gives precisely the restriction of $U$ to the smaller structure. For the second coordinate in the successor code, any extension has a code of the preceding depth belonging to $H_d$, even if the assignment itself lies outside $H_d$. With this code and the prescribed old assignment as parameters, elementarity produces a realizing extension in $H_d$. Induction on the finite depths now gives the assertion. This proof requires no quantification over satisfaction predicates inside the cuts.

In particular, if $b$ is in one of the larger alphabets then $c_\omega(b)\in H_{\theta_\nu}$. Some preliminary $a$ has this same code, by elementarity. One can impose any countable list of additional requirements of the following form, provided $b$ meets them. A restriction to a specified subdomain must have a prescribed finite code. The list of domains, indices and codes fits in $H_{\theta_\nu}$, since their hereditary sizes have a common bound below $\theta_\nu$. The single code function in the language expresses the conjunction. All these arguments are computations in $M$.

## Q3. Equivalence of records

A budget is a function $n:\zeta\to\omega$ for which $\{\nu:n(\nu)<m\}$ is finite for every $m<\omega$. Such budgets exist since $\zeta$ is countable. Pointwise minimum of two budgets and pointwise truncated subtraction of one both give budgets.

In a record the largest assignment in a live column $\nu$ is the one in row $\nu+1$. Other assignments in that column are its restrictions. For two bare records of height $h$ require equality of the lower endpoint, height, ceiling, critical point, profile, all function entries of the Cohen part, all assignment domains and all their enumerations. At each live column $\nu<h$ require the largest assignments to be $\sim_{n(\nu)}$ equivalent. This includes domain and enumeration agreement on the shadows in rows above $h$. In column $h$ itself, when $h$ is below the ceiling, require literal equality of the assignments. Call this relation $\simeq_n$.

Two conditions are $\simeq_n$ if they have the same finite support, their principal records meet this comparison and at every sample position their sets of possible records have the same images modulo $\simeq_n$. Write $\simeq$ if some budget works. The clauses define equivalence relations, since one can take pointwise minimum for transitivity. The distinction between the current and earlier shadows reflects the insertion rule. In the current column the actual lower value becomes a literal. In an earlier column the resulting reference to a lower function uses just a transferred input position. The value on the lower assignment need not be fixed to determine this reference.

The following elementary features of the table operations will be useful.

* A change of ceiling respects the comparison on surviving live columns. All their largest assignments remain unless the columns disappear. A change of lower endpoint leaves the profile bounds on the surviving interval unchanged.
* For matching records $S\simeq_n S'$ and matching samples $v\simeq_n v'$ at $k$, the domain maps in (C) agree and $S/v\simeq_n S'/v'$. The enumerations give the same transferred inputs and the same choice between default, literal and reference. The literal in column $k$ agrees because the sample values there agree. In a column $\nu<k$ the reference has the same indices and argument. The domains above the height are retained only in surviving columns. This applies also when $S,S'$ are samples of greater height. The critical cutoffs use just the compared ordinals.
* The direct tests on the enlarged domains and on the transfer of inputs between two records involve the same enumerations on the two sides. Tests of extension of assignment **values** are additional. They hold as soon as the new largest assignments extend the old ones at each surviving live column, with the required inclusions of the row domains. In the open column of a sample its new assignment is taken literally from the matching refinement on the other side. The extension and associated literal-value tests then hold by equality in the open column at both stages.

These observations concern the individual table operations. Largeness of the sampled sets requires a separate argument.

## Q4. Substitution and saturation

In each block one may replace every live largest assignment by a $\sim_{n(\nu)}$-equivalent assignment, restricting to the required domains at the other rows. Enlarge each $A_h$ to its saturation under $\simeq_n$ among bare records. The result is a condition in the same $\simeq_n$-class.

To verify this, the domain tests of (B) are unchanged since they involve only domain and enumeration data. Critical points and rank bounds persist. Consider a new principal or sampled record $S'$ and one original matching record $S$. Fix $k$ below its height. In the ultrapower at $k$ change just the assignment in column $k$ of $S\uparrow k$ to the new one, with all its restrictions. The resulting record is still in
$$
                  j_k^S(A_k\cap V_{\lambda_S})
$$
by the first test of Q1. The only remaining differences from $S'\uparrow k$ are in earlier columns. Those comparisons hold in the target by the last test of Q1. Thus the new seed is equivalent in the target to the record just obtained, even in the sense requiring exact agreement in the open column. The target computes the saturation using the same $n$ since $j_k^S$ fixes the countable budget. The new seed is in the image of the enlarged family cut to the same rank. This proves (B) for all these records. Normalization depends only on the literal and reference entries of recorded functions and their domains, so substitution requires no change to them.

For a single insertion, if $s\simeq_n t$ and a position is inserted in $s$, choose a matching sample there in $t$. The results are $\simeq_n$-equivalent. Q3 checks the principal records. Lower samples are projected by deletion with the corresponding critical cutoff on the two sides. Higher samples with corresponding cutoffs transform in pairs by (C). These are the entire new families, so both directions of matching hold. Normalization on each side uses equal data. Induction proves the analogous assertion for finite lists of insertions.

## Q5. Lifting a direct refinement

Let $s'\le^*s\simeq_n t$ and suppose $n(\nu)>0$ for every nontip $\nu$. Put $m(\nu)=\max(n(\nu)-1,0)$. There is $t'\le^*t$ with $s'\simeq_m t'$.

For each block take the enlarged domains, enumerations and normalized $f$ entries from $s'$. In every live column extend the old largest assignment of $t$ to match the new one of $s'$ at depth $m(\nu)$ by Q1. This gives the new principal record $T'$, with old record $T$. Write $S',S$ for the other two principals. In the sample family at $h$ use all $w'$ admitting witnesses
$$
 u'\in A_h^{s'},\quad u\in A_h^s,\quad w\in A_h^t,\quad
 u\simeq_n w,\quad u'\simeq_m w',
$$
where $u'$ extends $u$ in the direct tests (D) relative to $S',S$ and $w'$ extends $w$ in the same tests relative to $T',T$. Use the earlier normalizations as in T7.

Every $u'$ has a match. Choose an old sample $u$ of $s$ witnessing the direct refinement and a match $w\simeq_n u$ sampled for $t$. In the live columns of $w$ the assignment extension argument applies separately, since these column indices are themselves nontips. Take the open column of $w'$ exactly from $u'$. The old open column of $w$ was identical to that of $u$, and the domains and enumerations on each side of the extension match, so (D) holds. Copy the $f$ data of $u'$. Upon earlier normalization $w'$ extends $w$ as required.

Check (B) for the resulting families. The domain tests for all pairs hold since the corresponding records on the $s'$ side have the same domains and enumerations. For largeness fix a quadruple $(u',u,w',w)$, either sampled or the four principal records in this order. Write $\mu$ for their common critical point and fix $k$ smaller than their height in the active interval. Use their common ultrapower $j$ at $k$. In the target consider
$$
     u'\uparrow k,\quad u\uparrow k,\quad w'\uparrow k,\quad w\uparrow k .
$$
Change the open column of the first two to the open column of the third and fourth respectively, including restrictions. The first two altered records belong to the images of their respective $k$th sample families cut to $V_\mu$, by (B) and the depth-zero exchange in Q1. The fourth belongs to its corresponding image by (B). Both required equivalences hold, since the lower comparisons are absolute and the new open columns agree. Extension on the altered columns holds because the third record extends the fourth. All other entry and normalization tests hold by restriction. Below $\mu$ the earlier tips used in the tests are fixed.

For detail on (D), in each common cell the map from $j(T)$ to $w\uparrow k$ has domain $j[\operatorname{dom}\pi_{T,w}]$ and takes $j(\xi)$ to $\pi_{T,w}(\xi)$. Indeed its contributing enumeration indices are exactly the original ones below $\mu$. This applies also to the principal quadruple, with the identity for $\pi_{T,T}$. The same description holds with primes. By (D) and
$$
 j[D^{T'}]\cap j(D^T)=j[D^T],
$$
restriction to the old domain gives the old partial map including its undefined cases. The identical calculation for $S',S$ is unaffected by the open column exchange. The condition defining the new sample family is thus witnessed in the target at $w'\uparrow k$, as required. This proves (B) at every height, completing the direct lifting argument.

## Q6. Projection

Let $P$ be the raw order and $Q$ the preorder on the $\simeq$-classes generated by raw strengthening. Put $\pi(s)=[s]$. We have
$$
        q\le [s]\quad\Longrightarrow\quad
           \exists s'\le s\quad [s']\le q.
$$

First suppose $t'\le t\simeq_n s$. Insert in $t'$ any still missing positions of budget zero. There are only finitely many, each can be inserted by largeness, and the result $t''$ is a direct refinement of a finite insertion from $t$ by T7. Match these insertions from $s$ by Q4. The zero positions are now tips. Apply Q5 to obtain $s'\le s$ equivalent to $t''$. This proves the one-step assertion. For a finite chain of raw moves and changes of representative, start with the endpoint witnessing $q$ and work backwards. At each equivalence move apply the one-step assertion to the refinement obtained so far. Raw moves concatenate. This proves the display.

Consequently every open dense family in $Q$ pulls back to an open dense family in $P$. For pure decisions apply the [raw pure decision result](ChF-notes.md) to the statement that the raw generic meets the inverse image of the conditions forcing the specified quotient sentence. If a raw condition decides either way, its projection gives the same decision. Indeed a quotient refinement forcing the contrary would lift to a raw refinement whose projection already forces the contrary. The definition of $Q$ and the projection proof involve no guide or choice of actual seed lengths.

### Reading a pending position

Define $\dot h_{\zeta,\gamma}(\xi)$ in $Q$ by the literal in the top row at that input in some condition of the generic, with default zero if no literal is recorded. This is well defined. A literal persists under raw strengthening by T5–T7, and survives a change of representative by Q3. Two different literals cannot have a common stronger condition.

Suppose $s$ has just the top tip and $\xi$ belongs to its assignment domain in row $\zeta$ at column $\gamma$. Then **every** quotient refinement with $\gamma$ a tip decides this value. Follow a finite path of raw moves and equivalences. Until a literal appears, either this assignment is pending, or its place is taken by a reference to a pending assignment at a selected lower tip of index greater than $\gamma$. Direct strengthening and equivalence preserve these alternatives because assignment domains persist, function domains are disjoint from them, and the reference indices agree. If an insertion cuts the pending block at $k\ge\gamma$, (C) gives a literal when the transferred input is undefined or $k=\gamma$. Otherwise it gives a reference to the new tip $k$, with input in its assignment domain by nesting. Normalization follows any such reference already recorded. An insertion not cutting the pending column leaves it pending. Thus when $\gamma$ itself is selected there is a literal, proving the assertion. The result holds with any larger critical point after applying the appropriate elementary map.

## Q7. The order of guides

Fix the actual lengths $d_\nu\in\{\theta_*,\Theta\}$ for $\nu<\zeta$. A pure condition has just the tip $\zeta$. Write $a_\nu^s$ for the largest assignment of its column $\nu$, including the empty assignment if appropriate. A guide is
$$
                 ([s],b),\qquad b=(b_\nu:\nu<\zeta),
$$
where $s$ is pure, each $b_\nu$ takes values in $[\kappa,d_\nu)$ on the domain of $a_\nu^s$ and $a_\nu^s\sim_{n(\nu)} b_\nu$ for one budget $n$. Use Q2 for these comparisons. The condition on the codes holds for every representative, by taking minima. The order is generated by extending $b$ coordinatewise while making a raw direct refinement between representatives. Representatives may be changed at any point without changing the guide.

There is a guide on every pure class, by using its preliminary values. Any two guides in a descending sequence have increasing domains, and every assignment already specified by $b$ persists. If $\xi$ is in the top row domain in column $\nu$ with $b_\nu(\xi)=\beta$, call $(\nu,\beta)$ established at $\xi$. This also persists.

Here are the two density assertions.

* Given a guide choose in each preliminary column an assignment with the entire sequence of codes of $b_\nu$, using Q2. Q4 at the current budget gives an equivalent representative with these assignments. Given any raw direct strengthening $s'$ of that representative, choose a budget $l$ and match the extended assignments by extensions of $b_\nu$ at depth $l(\nu)$. This uses Q1 at depth $l(\nu)+1$ in the **larger** alphabet of that guide, and Q2 to compute the code of the preliminary extension. Thus a guide with a representative in any prescribed direct dense family of pure conditions can be reached.
* To establish $(\nu,\beta)$ choose $\xi$ in $J_\kappa$ unused by any domain in the column. There are only countably many rows. Extend $b_\nu$ by $(\xi,\beta)$, using the representative of full matching depth above. Match this specified extension at depth $l(\nu)$ in the larger alphabet. To keep the new preliminary assignment in its own alphabet, observe that this finite-depth code belongs to $H_{\theta_\nu}$. Existence of an extension of the prescribed old preliminary assignment with this code reflects there, by the expanded structure of Q2. Include the new input in every row of that column with this same preliminary value. All other data can be directly extended by T7. This proves density of establishment at some input.

Changing an actual length from $\theta_*$ to $\Theta$ preserves all individual guides and all order comparisons between them. In fact the same paths and the same code comparisons still work. This statement does not require that a generic for one order be generic for another.

## Q8. Countable closure

Take a descending sequence of guides $([s_j],b^j)$ for $j<\omega$ with arbitrary representatives. The $f$ entries increase by inclusion since there are no earlier tips to normalize. Domains of all live assignments increase, and the corresponding unions are disjoint from the union function domains. Write $b^\infty_\nu=\bigcup_j b_\nu^j$. It is an allowed assignment because the union has size at most $\kappa$ and the allowed critical lengths have cofinality greater than $\kappa$ in $M$. Choose a preliminary $a^\infty_\nu$ of the same entire code by Q2. By restriction in Q1, its restrictions to the old largest domains agree at every finite depth with the corresponding $b_\nu^j$.

For each $j$ replace the principal assignments of $s_j$ by these restrictions with their row subdomains, and saturate the sample families at the budget witnessing the guide property for that representative. By Q4 this gives an equivalent $s_j^*$. Form a principal table on the unions using $a^\infty_\nu$, the union $f$ entries, and any bijections enumerating the new domains. It extends every principal table of $s_j^*$. At each column require a sampled record to satisfy the direct tests of T7 relative to **every** $s_j^*$, with a separate witness allowed for each $j$. Each single requirement is large at the new seed by T7. The intersection is large by countable completeness. Thin by T4 to get a genuine condition $s_\infty$. Thinning keeps all the witnesses required of surviving samples. Thus $s_\infty\le^*s_j^*$ for every $j$, and $([s_\infty],b^\infty)$ is the required lower bound.

The proof used only the displayed countable list, with all its values in the source model. If this model is closed under ambient countable lists, the same argument applies there to any such ambient descending sequence, by first collecting that sequence in the source. This also applies after an ambient forcing which adds no countable lists of source elements.
