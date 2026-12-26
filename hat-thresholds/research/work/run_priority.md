# Two guesses, finite bonuses, and hidden states

These are partial results. They do not establish the consistency of a run of two steps.

## A finite bonus lemma

Suppose each of \(n\) players sees all the other symbols in \([q]^n\), and guesses their own symbol. Write \(n/q=a+\delta\) with \(a\) integral and \(0<\delta<1\). For \(b\) a positive integer let \(E\subseteq[q]^n\) have density
\[
    p\le\min\{\exp(-qb),\delta/b\}.
\]
Then there is a deterministic strategy scoring at least \(a+b\mathbf1_E\) at every word. For two binary guesses one takes \(q=4\) and publicly specified pairs of positions. Different players may use different prescribed pairs, as long as everyone except the owner can compute the corresponding symbol.

Indeed each axis-parallel line supplies one point at a chosen word of that line. By Hall's theorem the desired allocation exists precisely when each \(A\subseteq[q]^n\) has at least \(a|A|+b|A\cap E|\) incident lines. For nonempty \(A\) put \(\alpha=|A|/q^n\). The line count divided by \(|A|\) is at least
\[
  \frac{\sum_i|\pi_{-i}A|}{|A|}
  \ \ge\ n |A|^{-1/n}
  \ =\ \frac nq\alpha^{-1/n}
  \ \ge\ \frac nq+\frac1q\log(1/\alpha)
\]
by Loomis–Whitney and the arithmetic-geometric mean inequality. For \(\alpha\le p\) this covers \(a+b\). For \(\alpha\ge p>0\) it covers \(a+bp/\alpha\), by concavity of \(\delta+(\log z)/q-bpz\) on \(1\le z=1/\alpha\le1/p\) and the two endpoint inequalities. The case \(p=0\) follows directly.

For example, \(q=4\) and the event that at least nine tenths of \(30b\) specified pairs have matching bits meet these bounds whenever \(\delta\ge1/4\). Its probability under uniform words is at most \(\exp(-2(2/5)^2 30b)=\exp(-9.6b)\). The slack condition is essential for any nonempty event. When \(q\mid n\), the uniform average is exactly \(a\), so a guarantee of \(a\) forces exactly \(a\) everywhere.

## A common fair row for all masks

Here is a way to use the finite mask reduction of *Consecutive thresholds in the hat game*, Sections 2 and 7, for small guess counts. The observation eliminates any dependence of the deletion color bound on the size of the final slot diagram.

Suppose a finite diagram has masks \(x_i\in X_i\) at each of \(d\) labels. A mask has a finite weighted set of slots. At each position \(k\) of a finite set of frozen positions the label has an exceptional set \(A_{i,k}\subset X_i\). At any one mask \(u\) the slot law on all bits \(k\) for which \(u\notin A_{i,k}\) is product fair. These are exactly the consequences of the split convention in the cited note. At a cell each player's announcement depends only on the other slots. Assume all positions ever requested have been frozen.

For each \(i\) sample an independent uniform binary vector \(R_i\) on all its frozen positions. At each mask \(u\) sample a slot according to its weight conditioned on its bits \(k\) with \(u\notin A_{i,k}\) being equal to \(R_i(k)\). Each conditioning event has the correct positive product probability. Use independent auxiliary randomness across labels and masks. Thus each individual slot has its old marginal, and the arrays of slots at the different labels are independent.

Define \(F_i\) to be the indicator obtained from the actual announcement by checking it on \(R_i\), even at its exceptional positions. It agrees with the actual score whenever all the requested exceptional sets omit \(x_i\). At every fixed tuple of masks its mean is \(1/4\), since \(R_i\) is independent of the other labels' slots. Most importantly, **after the rows and the whole array of slots have been sampled, \(F_i\) is a binary function of the visible masks alone**. Indeed even the checks on the two requested bits use the same row for every possible hidden mask. Thus we may include \(F_i\) itself as an extra deletion color, at cost a factor of two, regardless of the number of different positions the underlying announcement can name.

### Consequence for one state invisible to every tested label

Take one \(d\)-partite factor, \(d\ge2\), with a finite state set \(S\) and a finite set of request types \(Y\). Use the sparsity and deletion color distribution properties in Section 2 of the cited note. Here the only factor has \(M=\varnothing\), so the state is invisible to all labels. An exception is either empty, a singleton, or a line with a request type, where membership requires a successful request in the state of the line completion. Suppose that for every vector of ordered lists of at most two local request types per label there is a state, allowed for the full cells, on which *all* these requests fail. For example the state could forbid any two designated addresses per label. We allow other states too.

For sufficiently accurate color distribution and sufficiently large part size, no strategy with the diagram properties above can guarantee more than \(\lfloor d/4\rfloor\) on every allowed cell. In particular this conclusion uses no union bound on successful two-bit announcements.

To prove this, sample the common rows and slots and then fix the sample. The deletion color at \(i\) consists of \(F_i\) and the two local request types, with blanks for nonlocal entries. On views outside the diagram use any fixed two-bit announcement and no local requests, defining the artificial score by the same row rule. Such positions can be appended to the rows if needed. Let \(p(v)\) be the distribution of the complete color vector on uniform tuples of masks. At each state \(s\) let \(p_s'(v)\) be the corresponding distribution on uniform state-\(s\) edges after removing those where any foreign exceptional set contains the hidden mask, without renormalization. For each fixed visible line, foreign sets meet its completions at most \(2\sqrt{\ell}\) times in all, where \(\ell\) is the part size. So at most \(2d\ell^{d-1/2}\) edges are removed, whereas the number at each state is at least \(\ell^{d-1/3}/(2|S|)\). Consequently
\[
   \sum_v\min_{s\in S}p_s'(v)\ge 1-\varepsilon
\]
for any preassigned \(\varepsilon>0\), by the factor's uniform deletion color discrepancy and a sufficiently large \(\ell\). More precisely, the mass of vectors with \(\min_s p'_s(v)=0\) under \(p\) is at most \(\varepsilon\), by summing the discrepancy and deleted masses over states. All choices of the finite factor precede the diagram and the sample.

For a color vector occurring at every state after deletion, choose the allowed state defeating all the displayed local requests. On a realizing edge the actual scores agree with the artificial ones, so a guarantee of \(w\) implies \(\sum_iF_i\ge w\) for this color vector. Thus the artificial score on uniform tuples has expectation at least \((1-\varepsilon)w\) for each fixed sample. Averaging back over the sample gives \(d/4\ge(1-\varepsilon)w\), contradicting \(w>\lfloor d/4\rfloor\) for small enough \(\varepsilon\).

The same construction appends any fixed finite collection of artificial scores to the deletion color. In a factor with missing labels \(M\ne\varnothing\), it preserves scores only for the labels outside \(M\). The players in \(M\) can see the state. Selecting a state to suppress other players' requests may encode their private rows. A further argument would be needed to control this.

## Arithmetic obstruction for a restricted way of filling profiles

Suppose one tests \(d\) actor labels and \(h\) helpers on the smaller team of size \(d+h\). The upper strategy is for \(d+h+m\) seats, with one highest rank omitted, and during table amalgamation two additional pivots without credited scores. On a worst full profile with two independent pivot labels, there can be \(d-2\) ordinary actors and \(h+m-1\) helpers. If all ordinary requests can fail at once and no other information is exploited, the best fair baseline of the former is \((d-2)/4\). Suppose a common list of \(2^k\) indistinguishable helper sign words can be an entire \(k\)-subcube. The helper contribution on that subcube averages at most \(h+m-1-k/2\). To reach \(w+m-1\) requires
\[
      w\le d/4+h-k/2-1/2 .
\]
In contrast, testing all \(2^k\) orientations of \(k\) helpers on the smaller team, charging the remaining helpers a point each, and proving a fair bound for the actors would require \(w>d/4+h-k/2\). Thus this combination of estimates alone has a half-point gap even before rounding. The obstruction is conditional on the specified proof scheme.

## Near settlement for the priority order at the next parameter

Use the notation and proofs of Sections 1–4 of *Two guesses and an excess of three players*. Set \(s=4p-5>49\), \(h=s+1\), and \(n=4p-1=h+3\). Suppose a condition forces that \(n\) players guarantee \(p\) points. Consider one injection of the \(h\) actor labels into the \(n\) seats, the remaining three helpers wearing constant stacks in all eight orientations. One can also preassign a pair of complementary stacks at each helper from any fixed finite list of ground-model stacks, by including the corresponding antichains in the support choice.

Each actor's score function over the eight deals is the sum of eight two-bit cylinders and has fair mean 2. In the auxiliary order on faces of size at most \(s-1\) define settlement as for the two-cylinder score in the original proof. For every actor except the highest label the usual inequality holds with right-hand side \(8p-12=2h-4\), since each helper scores at most four times. For a settled actor take \(P=Q=f\). For an unsettled actor use the minimum of any two distinct possible functions, and take \(Q=8\). Their difference is a nonzero integer-valued polynomial of degree at most two on the fair cube. Fixing outside a highest-degree monomial leaves it nonzero on at least one quarter of the cube. Thus the minimum has mean at most \(2-1/8\). The tail ultrafilter and moving-coordinate argument of the original proof turns this into a test \(P\) of at most 32 bits in the smaller extension with mean at most \(2-1/8\).

Average the \(s\) inequalities over the omitted label. At a settled seat the test has mean 2. At an unsettled seat its mean is at most
\[
    \frac{(s-1)(2-1/8)+8}{s}=2-\frac{s-49}{8s}.
\]
This also bounds the highest actor's mean. Run one finite-grid pass deciding all the test tables, evaluation bits and settlement flags for every injection at once, with \(K\) masks per actor. The tests take values in \([0,8]\), so the expected number of unsettled seats at any injection is at most
\[
   \frac{8s}{s-49}\left(4+\frac{256h}{K}\right).
\]
The bound persists if further passes are made. In particular the expected fraction of unsettled actors is \(O(1/h)\) for \(K\ge h\), and the limiting bound on the count is \(32s/(s-49)\).

There is a simultaneous four-seat conclusion. Choose a uniform injection of the \(h\) actor labels, then forget a uniformly selected label \(\ell\), leaving an injection of \(T=H-\{\ell\}\) with four empty seats \(E\). Conditional on this reduced injection the forgotten seat is uniform in \(E\). For each \(Z\in E\) restore \(\ell\) there and give the other three empty seats their complementary pairs. Its settlement flag and table are read on the boundary over \(T\), independently of the forgotten actor's slot. By the bound above and double counting, the probability that any of the four is unsettled is at most
\[
    \frac{32s}{h(s-49)}\left(4+\frac{256h}{K}\right).
\]
Uniformity over the forgotten label as well as the physical seat matters, since the proof treats the largest label differently.

For a settled \(Z\), put \(C_Z=(f_Z(x_Z)+f_Z(1-x_Z))/16\) for its prescribed complementary pair, and for an unsettled seat put \(C_Z=1/2\). The full-face lift on \(T\) and averaging the sixteen deals give
\[
   \mathbb E\sum_{Z\in E}C_Z\ \ge\ p-s/4-32s/K=5/4-32s/K .
\]
Indeed the \(s\) other actors' averaged tests each use at most 32 bits and have mean \(1/4\). These tests can be decided in an additional pass for all reduced injections. In the full-face lift the settled tables are forced, and each unsettled slot is bounded by \(1/2\) by pairing its own orientations. The estimate thus shows a necessary excess of about \(1/4\) among four almost always settled tests. An upper bound on the aggregate at these prescribed pairs does not follow from the fair means. The original proof used exact equality at this step, whereas the present argument has four aggregate hits of slack across eight deals.

# Simultaneous selection across many overlapping profiles

This finite result extends the four-mode selector of work/run_coding_selector.tex. It is independent of the priority-order computations above.

## Hypotheses and result

Fix \(B>0\). Let \(d=4q+2\) be sufficiently large in terms of \(B\). There are \(d\) rows, each with finitely many coordinates taking values in a four-element set. The reference law is uniform product measure on all the coordinates. A family of \(M\le\exp(Bd\log d)\) profiles has the following properties.

1. Each profile \(P\) uses one coordinate in each row. Each coordinate is used by at most \(d^B\) profiles. Two distinct profiles have at most one coordinate in common.
2. At row \(i\), profile \(P\) has a direction \(v_{iP}\in V-\{0\}\), where \(V=\mathbb F_2^2\). Its coordinate takes the four values bijectively to the pairs \(e_i(P)\) containing one point in each coset of \(\{0,v_{iP}\}\). Under one profile each direction occurs at most \(0.38d\) times.
3. Each row outputs one of \(H,F\), or a request \(a=(P,s)\) with \(s\in e_i(P)\). The output is an arbitrary function of its own entire row. Under the reference law the expected number of \(F\)'s is at least three times the expected number of \(H\)'s.

For an endpoint \(a=(P,s)\) let \(C_a\) count rows with \(s\in e_i(P)\), let \(k_a\) count requests at \(a\), and let \(S_a=C_a-k_a\). Write \(H\) also for the number of rows outputting \(H\).

**Claim.** There is a choice of all rows with
\[
        C_a\ge q+0.04d\quad\text{for every }a,\qquad
        H+\sum_a(q-S_a)_+\le q .
\]
The rounding step tolerates \(o(d)\) missing rows per profile provided the fractional inequalities still hold and each fractional row can be obtained by modifying at most one coordinate of an independent uniform row.

## Fractional choices

Allow a law at each row obtained by applying a randomized operation to a uniform row, changing at most one coordinate. Such laws form a compact convex set. We seek, in expectation, the inequalities
\[
 C_a\ge0.30d,\quad H\le d/4,\qquad
 S_U-H\ge0.30d(|U|-1)\quad(U\ne\varnothing),
 \qquad S_U=\sum_{a\in U}S_a .
 \tag{1}
\]
The prefix argument is adapted from the four-mode selector. In particular \(S_U-H\ge C_U-d+F\) pointwise, since each row without \(F\) costs at most one.

Fix a first endpoint \(a=(P,s)\) and any ordering with this endpoint first. Write \(h,f\) for the reference expectations of \(H,F\).

If \(h\le d/8\), at each row condition the mode for \(P\) on containing \(s\), using its complementary pair whenever necessary. All other coordinates are unchanged. This costs a density factor of at most two, giving \(H\le d/4\) in expectation. We have \(C_a=d\). At any other endpoint of \(P\), at least \(0.62d\) rows have a direction allowing that endpoint in the same pair as \(s\), and they contribute probability \(1/2\). At another profile at most one coordinate is affected, so its expectation is at least \((d-1)/2\). Thus every prefix \(U\) has \(S_U-H\ge C_U-d\ge0.30d(|U|-1)\) in expectation.

Otherwise \(h\le d/4\) and \(f>3d/8\). Under the reference law the expected value of \(S_a-H\) is at least \(f-d/2>-d/8\). If negative, move enough mass, at most \(d/8\) summed across rows, from \(H\) outputs avoiding \(a\) to the same rows with the complementary mode at \(P\). There is enough mass since only such rows contribute negatively and every unit moved raises \(S_a-H\) by at least one. This move cannot raise \(H\) or lower \(F\). Each endpoint has expected coverage at least \(3d/8\). For a prefix of size \(j\ge2\), the first endpoint gains one and the other \(j-1\) lose at most one each per unit moved. Consequently
\[
   S_U-H\ \ge\ C_U-d+F
       \ \ge\ \left(j/2-1+3/8-(j-2)/8\right)d
       \ =\ 3(j-1)d/8
\]
in expectation.

For the minimax step restrict to the compact convex choices with the coverage bounds, and include the empty-set inequality with right side \(-d/4\). For any nonnegative weights \(\lambda_U\) summing to one, order the endpoints by decreasing \(p_a=\sum_{U\ni a}\lambda_U\). Write \(a_0\) for the first. The prefix choice and summation by differences yield
\[
 \sum_a p_a S_a-H
 \ \ge\ 0.30d\left(\sum_a p_a-p_{a_0}\right)
                     -(d/4)(1-p_{a_0}).
\]
This is at least the weighted right side of (1) including the empty set, since \(p_{a_0}\le1-\lambda_\varnothing\). Finite minimax proves (1). Equivalently one may separate the convex set of attainable vectors from the upper orthant. Coin flips in the one-coordinate operations may be private to their rows.

## Achieving coverage with approximately independent full rows

We first work under the original independent uniform law, without any one-coordinate operations. Fix an even integer \(k>2B+10\). We construct a new law such that

* every set of at most \(k\) **whole rows** has law within \(\delta_d=\exp(-(B+5)d\log d)\) in total variation of its independent uniform law,
* except with probability at most \(\delta_d\), all profiles have every coverage at least \(0.40d-O_B(\log d)\).

The large number of profiles prevents a direct union bound on individual coverage failures. A single pass of changes works because two profiles have at most one coordinate in common.

### A change at one profile

Set \(L=\lceil A\log d\rceil\) and \(K=k+L\), where \(A\) is a large enough constant depending on \(B\). Call a profile outcome bad when any of its four coverage counts is below \(0.40d\). Its uniform probability \(\rho\) is at most \(4\exp(-0.02d)\), by the binomial tail bound. The following construction also works for \(d-o(d)\) coordinates with \(\rho\le\exp(-0.01d)\) for large \(d\).

Identify each coordinate with \(\mathbb F_2^2\). Use all Walsh characters \(\chi_\alpha\) supported on at most \(K\) coordinates, including the constant. Their number \(D\le\sum_{j\le K}\binom dj3^j\) is \(\exp(O_B((\log d)^2))\). Write \(G\) for the good outcomes and
\[
   U_{\alpha\beta}=\mathbb E[\mathbf1_G\chi_\alpha\chi_\beta],
   \qquad z_\alpha=\mathbb E[\mathbf1_{G^c}\chi_\alpha].
\]
The maximum absolute row sum of \(I-U\) is at most \(D\rho<1/2\). Solve \(Uc=z\), obtaining \(\|c\|_\infty\le2\rho\). Then
\[
                 w=\mathbf1_G(1+\textstyle\sum_\alpha c_\alpha\chi_\alpha)
\]
is a probability density relative to the product uniform law, with all projections onto at most \(K\) coordinates unchanged. On \(G\) we have \(|w-1|\le2D\rho\le\exp(-0.005d)\).

Define a transition on this profile leaving its current tuple \(u\) unchanged with probability \(\min(1,w(u))\). Otherwise resample from density proportional to \((w-1)_+\). If \(w=1\) identically, do nothing. This sends uniform measure to density \(w\), and sends every input to a good outcome. Implement it so that on good inputs a change is possible only when a separate uniform coin lies in a fixed interval of probability \(\exp(-0.005d)\). Use independent randomness at the different profiles. Denote its expectation operator by \(K_P\).

### Controlling the neighbors

Two profiles are neighbors if they share a coordinate. The maximum degree is at most \(D_0=d^{B+1}\). Start with the uniform product array. For a particular \(P\), mark every \(Q\ne P\) for which the initial coverage at some endpoint, **counted after ignoring the coordinate shared with \(P\), if any**, is below \(0.43d\), or whose change coin is in its fixed rare interval. These marks use only data outside \(P\). We also use a version without a distinguished \(P\), marking every profile by the same rule with no ignored coordinate.

For any \(L\) distinct proposed marked profiles, remove from each the coordinates shared with any of the other \(L-1\) profiles, as well as the possible ignored coordinate. At most \(L\) coordinates per profile are removed. The remaining tests are on disjoint sets of variables and use independent coins. Actual marking implies the corresponding test still holds after removal, since coverage counts can only decrease. There are at least \(0.98d\) remaining coordinates for large \(d\), so the probability of each test is at most
\[
               4\exp(-2(0.06)^2d)+\exp(-0.005d)
                   \le \exp(-0.003d).
\]
In particular the probability that any profile has at least \(L\) marked neighbors is at most
\[
            \eta=M D_0^L\exp(-0.003dL).
\]
Choose \(A\) large enough that \((M+1)\eta\le\delta_d\), using the stated bound on \(M\). This works for large \(d\), since \(L\log D_0=O_B((\log d)^2)\).

### One pass and its marginals

Apply the transitions in any fixed order, once each. In the version without a distinguished profile, on the event of fewer than \(L\) marked neighbors everywhere, only marked profiles can change. Indeed, by induction an unmarked profile has lost at most \(L\) incidences per endpoint from previous changes, leaving at least \(0.43d-L\ge0.40d\), and its coin precludes a change. After a profile's own step its coverage is at least \(0.40d\), and subsequent changes reduce it by at most \(L\).

For any test \(f\in[0,1]\) on at most \(k\) whole rows, telescope the difference of expectations between the final law and the uniform product. The term for \(P\), in the specified order, is
\[
                 \mathbb E_0[(K_P-I)K_{>P}f],
\]
where \(K_{>P}\) applies the later transitions only, and \(\mathbb E_0\) uses the original product law. This is the expansion obtained by successively deleting the earliest remaining operator.

Fix the initial data outside \(P\) and the randomness of all other transitions. Except on a set of such data of probability at most \(\eta\), the marks defined with \(P\) ignored satisfy the neighbor bound. Run just the later transitions with **any** input on \(P\). The preceding induction works for every such input, since the ignored coordinate was never counted in the initial lower bound. Thus only marked later profiles can change. As a function of the tuple at \(P\), the final test now depends on at most \(k+L\) coordinates. The original test uses at most \(k\) there. Only the marked neighbors of \(P\) can read any other coordinate there, one apiece. All other later transitions either act as the identity or have no direct access to \(P\). Indirect dependence is through the same coordinates.

Consequently the conditional term is zero by the unchanged projections of \(w\). On the exceptional data its absolute value is at most one. The total difference is at most \(M\eta\le\delta_d\), as required. This argument applies to arbitrary indicator tests on whole rows, with no bound on the number of their coordinates.

## Rounding the fractional choices

Use the law just constructed and apply the private randomized one-coordinate operations giving (1). The resulting rows on every set of size at most \(k\) are still within \(\delta_d\) of their intended independent fractional laws. Write a bar for the sum of the intended individual expectations.

For any sum \(Z=\sum_i Z_i\) of row indicators, \(\mu=\bar Z\), we have
\[
   \mathbb E (Z-\mu)^k
   \ \le\ O_k\left(\sum_{j=1}^{k/2}\mu^j+d^k\delta_d\right).
   \tag{2}
\]
Indeed in the independent expansion any index occurring just once contributes zero. Each remaining distinct index costs at most a constant times its indicator mean. Each monomial differs from its independent counterpart by at most \(2\delta_d\).

Let \(N_P\) count rows changing a coordinate used by \(P\) in the private operation. Then \(\sum_P\bar N_P\le d^{B+1}\). Call a profile heavy when \(\bar N_P\ge0.01d\) or \(\bar k_a\ge0.01d\) for one of its endpoints. There are at most \(100d^B+100\) such profiles. By (2) and the union bound, the following simultaneous requirements hold with probability tending to one, writing \(\tau=0.001\).

1. \(|H-\bar H|\le\tau d\), and all heavy endpoint coverages differ from their means by at most \(\tau d\).
2. \(|k_a-\bar k_a|\le\tau d\) at **every** endpoint.
3. At each nonheavy profile \(N_P\le0.02d\).

For the second and third assertions sum (2) over the whole family before applying the tail bounds. Use \(\sum_a\bar k_a\le d\), \(\sum_P\bar N_P\le d^{B+1}\), and \(\mu^j\le d^{j-1}\mu\). The failure probabilities are \(O_{k,\tau}(d^{B-k/2}+M\delta_d)\). We may therefore also insist on the simultaneous original coverage bound. Every nonheavy endpoint has \(C_a\ge0.38d-L\) and \(S_a\ge0.369d-L\).

There is at most one endpoint \(a_*\) with \(\bar S_{a_*}-\bar H<0.02d\). Indeed for distinct \(a,b\) their two slacks sum to at least \(0.30d-\bar H\ge0.05d\). First, if \(H>q\), change \(H-q\) rows outputting \(H\) to any attainable non-\(H\) output. This is possible because the number of rows forced always to output \(H\) is at most \(\lfloor\bar H\rfloor\le q\). At most \(2\tau d\) changes suffice. Each such change weakly increases \(S_a-H\) for every singleton, since its old contribution is at most zero and its new contribution at least zero.

If the critical endpoint exists and \(S_{a_*}-H<0\), change rows to maximize their individual contribution to this quantity, preferring a non-\(H\) output on ties. No change need increase \(H\), since every non-\(H\) choice contributes at least zero and each \(H\) choice at most zero. The sum of the possible maxima is at least its fractional expectation, hence nonnegative. At most \(3\tau d\) changes suffice, by the original deviation bounds for a heavy endpoint. A nonheavy endpoint already has positive slack.

After these at most \(5\tau d\) changes, all coverages exceed \(q+0.04d\) for large \(d\). Every nonheavy endpoint still has \(S_a>q\). Each heavy endpoint has \(S_a\ge\bar S_a-7\tau d\), and \(H\le\bar H+\tau d\). Thus the noncritical singleton inequalities persist, and for any \(j\ge2\) heavy endpoints
\[
        S_U-H\ge [0.30(j-1)-0.007j-0.001]d\ge (j-1)q .
\]
The empty-set bound is \(H\le q\). Adding nonheavy endpoints cannot spoil these inequalities. Maximizing \(\sum_{a\in U}(q-S_a)\) over \(U\) gives precisely the asserted bound.

# Rounding arbitrary bounded-density laws

The preceding one-pass argument extends to arbitrary laws on each row with density bounded by a fixed \(D\) relative to the original uniform product. Keep the profile intersection, count and multiplicity bounds. Allow any number of missing rows in a profile. Specify a fixed number of \([0,1]\)-valued functions of each coordinate used by each profile, and sum over its rows. Also allow a fixed number of global sums of \([0,1]\)-valued functions of the whole individual rows, and counts in an arbitrarily large finite set of mutually exclusive output letters, one per row. Given \(\epsilon>0\), for all sufficiently large \(d\) there is a choice in the support of each row law with **every** such sum within \(\epsilon d\) of the sum of the individual expectations.

## A uniform noise estimate

For fixed \(0<\theta<1\), take uniform four-symbol \(X,Y\) with \(Y\) retaining \(X\) with probability \(\theta\), resampling independently otherwise. Some \(0<p<1\) depending only on \(\theta\) satisfies
\[
  \mathbb E f(X)g(Y)\ge(\mathbb E f^p)^{1/p}(\mathbb E g^p)^{1/p}
       \qquad(f,g\ge0).
\]
Normalize both means to one. At exponent zero, interpreted by geometric means, Jensen gives strict inequality except at the pair of constants, since every pair of symbols has positive probability. The positive-power means tend uniformly to their geometric means on this compact normalized set by monotone convergence of continuous functions to a continuous limit. Near the constants put \(f=1+u,g=1+v\) with \(u,v\) centered. Uniformly for \(0<p\le(1-\theta)/2\), expansion of the power, logarithm and exponential gives
\[
  (\mathbb E(1+u)^p)^{1/p}
   =1-\tfrac12(1-p)\mathbb E u^2+O(\|u\|_\infty\mathbb E u^2).
\]
The left side of the desired inequality is \(1+\theta\mathbb E uv\ge1-\theta(\mathbb E u^2+\mathbb E v^2)/2\). The strict coefficient margin proves the estimate near the constants, and compactness handles the complement.

This tensorizes by applying it first in the last coordinate, then using induction for the resulting two nonnegative functions of the remaining coordinates. Thus for every set \(A\) of uniform density at least \(\alpha>0\) in any finite power, the noise average \(T_\theta\mathbf1_A\) is bounded below by a positive \(\gamma\) except on a set of probability less than any given \(\epsilon_0>0\). Indeed an exceptional set of measure at least \(\epsilon_0\) would have integral of this average at least \((\alpha\epsilon_0)^{1/p}\).

## Random partial revelation

Fix \(0<\rho<1\). Reveal each coordinate of a uniform row independently with probability \(\rho\). A revelation extends to \(A\) exactly when the conditional mean of \(\mathbf1_A\) is positive. Given \(\alpha,\epsilon_0>0\), there are \(L_0,\eta_0>0\) independent of dimension such that the failure probability is at most \(\epsilon_0\) under the following conditions. The density of \(A\) is at least \(\alpha\), and for each coordinate the squared Walsh coefficients of \(\mathbf1_A\) involving that coordinate and at most \(L_0\) coordinates altogether sum to at most \(\eta_0\).

Indeed the conditional average has the original expansion with the three nonconstant characters at block \(j\) multiplied by its common retention indicator \(D_j\). Compare it to \(T_{\sqrt\rho}\mathbf1_A\), where the multiplier is instead \(\sqrt\rho\). The two independent-block models have identical first and second moments at each block. Terms involving more than \(L_0\) coordinates have total squared norm at most \(\rho^{L_0+1}\) in either model by orthogonality.

Use a smooth function of one variable with values in \([0,1]\), equal to one at and below zero and zero at and above \(\gamma\) from the noise estimate with parameter \(\sqrt\rho\) and error \(\epsilon_0/3\). The expectation changes by at most the Lipschitz constant times \(\rho^{(L_0+1)/2}\) on each truncation. Choose \(L_0\) so their sum is less than \(\epsilon_0/3\).

Replace the blocks one by one in the truncation. Taylor expansion to order two in the part involving the changed block makes those moments cancel. If \(I_j\) is the sum of squared truncated coefficients involving \(j\), the error is at most \(C I_j^{3/2}\), with \(C\) depending only on \(L_0,\rho\) and the smooth function. For the required moment bound divide the three random variables at each block by \(\sqrt\rho\), obtaining bounded centered orthonormal triples. A degree-\(l\) polynomial in products using at most one entry per block has fourth norm at most \(C_0^{l/2}\) times its second norm. Indeed write it as \(U+\sum_b X_bV_b\) in the last block. Conditional on the others the sum is centered with second moment \(s^2=\sum_bV_b^2\) and absolute value bounded by a fixed multiple of \(s\). Direct expansion gives conditional fourth moment of the polynomial at most \((U^2+C_0s^2)^2\), by \(2|U|s^3\le U^2s^2+s^4\). The triangle inequality in second norm and induction on block count give the claim, since the \(V_b\)'s have degree at most \(l-1\). This also bounds the third moment for Taylor's formula. Now \(\sum_jI_j\le L_0\), so choose \(C L_0\sqrt{\eta_0}<\epsilon_0/3\).

## Finding regular leaves

For a set \(A\) of density at least fixed \(\delta>0\), a bounded-depth tree reveals individual coordinates so that, except with probability \(\epsilon_0\) under the uniform law conditioned on \(A\), the remaining restricted set satisfies the preceding conditions. Choose \(\alpha<\delta\epsilon_0/2\). Stop at leaves of density below \(\alpha\) or satisfying the regularity test, otherwise reveal a violating coordinate. The potential of a restricted indicator is the sum of its squared Walsh coefficients, each multiplied by \(2^{-l}\) for support size \(l\). This lies in \([0,1]\). Under the unconditional uniform branch probabilities, revealing a coordinate raises the potential in expectation by the weighted contribution of coefficients involving it, by orthogonality on that symbol. Each proper split therefore raises it by at least \(2^{-L_0}\eta_0\). Stop also at a fixed depth so large the probability of reaching it is below \(\delta\epsilon_0/2\), using the bound \(2^{L_0}/\eta_0\) on the expected number of splits. Conditioning on \(A\) costs at most \(1/\delta\), and the total mass within \(A\) of low-density leaves is at most \(\alpha\).

At a successful leaf the conditional marginal at every remaining coordinate differs from uniform by \(O(\sqrt{\eta_0}/\alpha)\) by the three first-degree coefficients. This can be made arbitrarily small by decreasing \(\eta_0\).

## Completing the rounding proof

Choose a small fixed \(\xi>0\) with \(100\xi<\epsilon\). Group the output letters of intended total count below \(\xi d\) into a bounded number of bins of intended count at most \(2\xi d\), using consecutive bins reaching \(\xi d\) except possibly the last. Keep all other letters separate. It suffices to preserve the bin counts. At each row partition by this bin, by intervals of width \(\xi\) for the global functions, and by intervals of width \(\xi\) for the density of the row law, keeping density zero separate. There is a constant upper bound \(C\) on the number of parts. Replacing the law within each part by uniform measure with the same part mass changes total variation by at most \(\xi\), without leaving the original support.

At every part of original uniform density at least \(\delta=\xi/(CD)\), form the tree above with \(\epsilon_0=\xi\), \(\rho=1-\xi\) and marginal error at most \(\xi\). Choose the part and a leaf in each row independently according to the replaced law. Treat smaller parts and unsuccessful leaves as exceptional. Their probability at each row is at most \(2\xi\). For a successful choice fix the coordinates on its tree path and temporarily assign the remaining coordinates their ordinary uniform marginals. Treat exceptional rows as having all uniform marginals for this temporary comparison.

The expected temporary marginal of any coordinate differs from its intended one by at most \(4\xi\) in total variation, by the preceding bounds. Only a bounded number of coordinates per row can occur anywhere in the trees, since the number of parts and their depths are bounded. Thus at most \(O(d^{B+1})\) profiles use any such coordinate. For each of these profiles the temporary sum concentrates to within \(\xi d\) of its expectation by independence over rows and the bounded-variable tail bound. All other temporary sums are deterministic. By the union bound choose the parts and leaves so that all these conclusions hold simultaneously, the exceptional row count is at most \(3\xi d\), and all the global bins and global function sums computed at the lower ends of their intervals are within \(\xi d\) of their means.

Now use the sparse one-pass construction on the unfixed coordinates with alphabet consisting of an erasure symbol of probability \(\xi\) and the four values of probability \((1-\xi)/4\) each. In each profile bound all sums of the revealed function values (erased values counted as zero) and the erasure count, to within \(\xi d\) of their product expectations on the unfixed coordinates. Fixed values require no test. The one-pass proof applies as follows. Each exceptional tail has probability \(\exp(-\Omega_\xi(d))\) by the bounded-variable inequality, even for a profile of fewer than \(d\) variables since the tolerance is absolute. Replace the character basis by products from a bounded orthonormal basis on the fixed finite alphabet. Each product of degree at most \(K\) is bounded by \(C_\xi^K\), so the extra factor \(C_\xi^{2K}\) in the matrix and density errors leaves them exponentially small. Use tolerance \(\xi d/2\) at a transition and mark potential violations at \(\xi d/4\). Deleting \(O(\log d)\) coordinates in the star estimate changes a deviation from its own expectation by at most \(O(\log d)\), leaving an exponentially small tail. Enlarge the constant in \(L\) as necessary. The same telescoping argument preserves each complete single-row marginal up to vanishing total variation.

In expectation fewer than \(2\xi d\) additional rows fail to admit extension at their chosen regular leaves, by the partial revelation estimate and the single-row marginal bound. Thus there is an outcome satisfying all the profile tests and having at most \(4\xi d\) additional failures. Extend the successful rows within their chosen parts. Replace the at most \(7\xi d\) exceptional or failing rows by any elements of their original supports. In each profile there are at most \(2\xi d\) erased coordinates. The errors from temporary marginals, sampling the leaves, erasing, testing, completing and replacing sum to less than \(20\xi d\). The global functions have at most their interval widths and the errors of the selected parts and replacements, and every small letter is bounded by its whole bin. These errors are all less than \(\epsilon d\).

# A selector with missing rows and one recovery target

This stronger result uses the distinct directions suggested by the direct-forcing argument. Each target uses one binary choice in each active row. Write \(d=4q+2\) sufficiently large and
\(\eta=\gamma=10^{-4},\ \varepsilon=10^{-7}\).

There are \(d\) rows of finitely many binary coordinates with independent uniform reference law. The number of targets is between 1 and \(\exp(Bd\log d)\) for fixed \(B\). At each target \(a\), \(l_a\) rows are missing. Each other row covers it according to one literal of one binary coordinate. Each coordinate is used by at most \(d^B\) targets, and any two distinct targets use the same coordinate at at most one row. A row outputs \(H\), \(F\), or a request naming one target it covers. The output is any function of that row. Let \(k_a\) count requests naming \(a\). Define \(C_a\) as the number of covering active rows **plus \(l_a/2\)**. Put \(S_a=C_a-k_a\). This virtual convention applies throughout this section.

Let each target have an integer allowance \(b_a\ge\max(l_a/4-1/2,l_a/2-1)\). With reference probabilities \(h_i=\Pr_i(H)\), \(r_i=\Pr_i(\text{some request})\), \(r_{ia}=\Pr_i(\text{request }a)\), call row \(i\) critical if any \(r_{ia}>1/4+\eta\). Define
\[
       \tau=\sum_{i\text{ not critical}}\left(h_i-\frac{1-r_i}{4}\right).
\]
**Conclusion.** There is a choice of all rows and one target \(c\) satisfying, with \(T_c=q-b_c+l_c/2\) and \(T_a=q+\gamma d\) otherwise,
\[
    C_a\ge T_a\quad\text{for every }a,\qquad
    H+\sum_a(T_a-S_a)_+\le d/4+\tau .                 \tag{3}
\]
Thus the physical threshold at \(c\) is \(q-b_c\), and at every other target it is \(q+\gamma d-l_a/2\).

In the application, suppose every decision whether and where to request at any mode is made without access to an independent fair private row. Suppose every other outcome is the hit or miss of a two-bit test of that private row, with the test chosen without the private row. Then \(\mathbb E\tau=0\), by conditioning separately at each row. This independence needs to be checked in an actual mask reduction, since it concerns the whole response table as the mode varies.

## Symmetric laws on the critical rows

At a critical row choose one target \(z_i\) it requests with probability greater than \(1/4+\eta\). Conditional on its literal being true the request set occupies more than half the remaining cube. Flip every coordinate except the one used by \(z_i\). The request set intersects its image in a set of unconditional density at least \(2\eta\), by inclusion-exclusion in the half-cube. Use the uniform law on that intersection. The output is always a request of \(z_i\), the selected literal is always true and every other coordinate is individually unbiased. At all other rows keep the uniform law.

Use bars for the intended expectations. Let \(t\) be the number of critical rows, \(u=d-t\), \(K_a\) the sum of \(r_{ia}\) over noncritical rows, and \(K=\sum_aK_a\). Then
\[
     \bar H-\tau=(u-K)/4,\qquad 0\le K\le u,\qquad
                  K_a\le(1/4+\eta)u .
\]
At target \(a\) let \(n_a\) count active critical rows using the same coordinate for \(a\) and \(z_i\). Of these, let \(p_a\) have the literal of \(a\) true. Then
\[
 \bar C_a=\tfrac12(d-n_a)+p_a,\qquad
 \bar S_a\ge\tfrac12(d-n_a)-K_a,\qquad
 \sum_{a\in U}n_a\le t+\binom{|U|}{2}.                 \tag{4}
\]
Every critical request of \(a\) is counted in \(p_a\), and every repeated use of a chosen coordinate is charged to a pair of targets sharing it.

We have both singleton bounds
\[
 \bar S_a-\bar H+\tau\ \ge\ \max\{l_a/4,\,0.062(d-n_a)\}.     \tag{5}
\]
At a noncritical active row the left side gets \(1/2-r_{ia}-(1-r_i)/4\ge1/4-3r_{ia}/4>0.062\). At a critical active row with a different coordinate it gets \(1/2\), at a critical row on the same coordinate at least zero, and at every missing row at least \(1/4\).

## Rounding and choosing the target

The bounded-density lemma applies with density bound \(1/(2\eta)\) and a binary rather than four-symbol alphabet. Its proof uses the single nonconstant Walsh character in each binary coordinate. Choose rows within \(\varepsilon d\) of the expectations of every \(C_a,k_a,H\).

Put \(\mathcal D=\{a:\bar C_a<0.26d\}\). Its members have \(n_a>0.48d\) by (4), so at most two exist. If there is one, take it for \(c\). If two, choose either. Otherwise take a target of largest \(n_a\). If \(\mathcal D\) has two members every \(n_a<0.522d\), and \(t>0.958d\). In all cases \(n_a<0.522d\) for \(a\ne c\).

Before repairing coverage enforce
\[
                       H-\tau\le d/4,\qquad
                 S_c-H+\tau\ge l_c/4.                \tag{6}
\]
If the first inequality fails, replace rows paying \(H\) by non-\(H\) words wherever possible, until it holds. Enough replacements exist because the expected count meets the inequality. Each such change weakly increases every \(S_a-H\). If the second inequality fails, maximize individual contributions to \(S_c-H\), preferring non-\(H\) on ties, changing rows only when their contribution increases. This never increases \(H\), and the possible sum of maxima meets the bound by (5). Each effective change improves the desired quantity by at least one, since the virtual half units are fixed. At most \(5\varepsilon d\) replacements suffice altogether for large \(d\). Thus \(H,C_a,k_a\) still differ from the original expectations by at most \(6\varepsilon d\), and \(S_a\) by at most \(12\varepsilon d\).

## Repairing coverage

For a member \(a\) of \(\mathcal D\) there are more than \(0.48d\) critical rows originally forced to request \(z_i\) with the literal of \(a\) false on their chosen coordinate, since \(n_a-2p_a>0.48d\). Exclude the already replaced rows. A switch for \(a\) flips that one coordinate on one such row. For now count its new outcome pessimistically as \(H\), removing its old request. Changing a pessimistic hit to the actual output at the end can only improve every \(S_U-H\), including \(U=\varnothing\), because at most one additional request can appear. A switch raises \(C_a,S_a,H\) by one each, since the old request was not of \(a\). Across **all** the switches for \(a\), any other coverage decreases by at most one, and requests do not increase.

If \(\mathcal D\) is empty, make no switches. If it consists of \(c\) alone, make \(L=(T_c-C_c)_+\) switches for \(c\), computed using the preswitch counts. This is integral since the same half units occur in both terms. There are enough rows since \(T_c\le q+1\). Then \(S_c-H+\tau\ge l_c/4\ge T_c-d/4\) still. Also \(H-\tau\le d/4\) still, since if a switch is made the new \(H-\tau\) is at most
\[
            H_{\rm old}-\tau+T_c-S_{c,\rm old}\le d/4
\]
by (6). Any other singleton \(a\) has \(S_a-H+\tau>0.01d\). With no switches this follows from (5). With switches use
\[
  \bar S_a-\bar H+\tau
     \ge\tfrac12(d-t+n_c-1)-K_a-(u-K)/4
     \ge n_c/2-1 ,
\]
by \(n_a+n_c\le t+1\) and \(K_a\le(1/4+\eta)u\). Meanwhile \(L\le n_c/2-d/4+1+6\varepsilon d\) when positive, more than sufficient after the rounding errors and the possible unit lost at \(a\). Every target other than \(c\) retains coverage at least \(0.26d-6\varepsilon d-1>T_a\).

If \(\mathcal D\) has two members, switch at each in turn until its coverage reaches at least \(q+2\gamma d+1\), if needed. Use new rows each time, excluding the possible shared coordinate of these two targets. Each needs fewer than \(0.012d\) switches by \(n_a<0.522d\). Thus all coverage bounds hold. Here \(\bar H-\tau\le0.011d\), and \(\bar S_a\ge(1-0.522)d/2-(1/4+\eta)0.042d>0.22d\) for all \(a\). The null and singleton inequalities therefore have ample margins after the switches.

In all three cases we have established the empty and singleton instances of
\[
        S_U-H+\tau\ge \sum_{a\in U}T_a-d/4.            \tag{7}
\]

## Simultaneous requests at several targets

Write \(S_U=\sum_{a\in U}S_a\), \(K_U=\sum_{a\in U}K_a\), and \(j=|U|\). For \(2\le j\le31\), (4) gives
\[
 \bar S_U-\bar H+\tau\ge
 jd/2-\tfrac12\sum_{a\in U} n_a-u/4-\tfrac34 K_U,
 \qquad K_U\le u\min(1,j(1/4+\eta)).
\]
Using the last inequality of (4) gives at least
\[
 -\tfrac12\binom j2+
 \begin{cases}
  0.37485d+0.12515t & j=2,\\
  0.687275d+0.312725t & j=3,\\
  (j/2-1)d+t/2 & 4\le j\le31.
 \end{cases}
\]
Every displayed bound exceeds \((j-1)d/4+j\gamma d\) by more than \(0.11d\) for sufficiently large \(d\). Before switching the total error is at most \((12j+6)\varepsilon d\). When \(\mathcal D\) has two members, switching costs at most \(0.024d+2j\). When \(\mathcal D\) has just one member and \(c\in U\), switching costs at most \(j-1\), since the increases in \(H\) and \(S_c\) cancel. For \(c\notin U\) and \(L>0\), apply (4) to \(U\cup\{c\}\), improving the lower bound by \(n_c/2-j/2\). This covers \(L+j\) by the bound on \(L\) above. Thus (7) holds for these sets.

For \(j\ge32\), at most four targets can have \(n_a>d/4\), by (4) on any five. All the other targets have final coverage \(C_a\ge0.375d-6\varepsilon d-2>0.374d\). Since \(H+\sum_a k_a\le d\) and \(\tau\ge-d/4\), we obtain
\[
 S_U-H+\tau\ge (0.374(j-4)-1.25)d>
                  ((j-1)/4+j\gamma)d .
\]
These estimates finish (7). Returning each switched row to its actual output preserves all instances of (7), as observed above. Maximizing \(\sum_{a\in U}(T_a-S_a)\) over \(U\) now gives (3).

## One request with multiple compatible completions

A single request can instead name a literal, affecting all the targets using it at that row. A request affects no targets if the named address has no such completion. More generally it can affect any subset of the targets using that literal. Enlarge it for the estimates to affect every target using the literal. Count the request just once in \(r_i\), whereas \(r_{ia}\) charges it at every compatible \(a\). We claim the same result. The following changes give a proof.

* At a critical row use precisely the symmetric law above, with \(z_i\) any target whose request probability exceeds \(1/4+\eta\). The charged set of targets of that row is constant throughout this law. Apply the bounded-density rounding only to the critical rows, treating all other rows as empty. On the noncritical rows, whose law is uniform, use the one-pass construction directly, with the coverage tests centered at their individual means and tolerance \(\varepsilon d/3\), as in the bounded-density proof. Keep its projections on any \(k\) whole rows within \(\delta_d\) for a fixed even \(k>2B+6\). The moment estimate (2) applies to all request counts. We have \(\sum_a\bar k_a\le d^{B+1}\), so the same summation of (2) gives simultaneous errors at most \(\varepsilon d/3\) with probability tending to one. Include \(H\) as well. Taking the rounding tolerance on the critical rows to be \(\varepsilon d/3\) proves the required estimates for all the counts.
* Singletons and coverage require no other change. On returning from pessimistic \(H\) to actual outcomes on switched rows, the quantities \(S_a-H\) cannot decrease. Alternatively the switched rows can be granted for free in the sense that their cost has already been counted as a hit apiece.
* For any \(j\) distinct targets, all but at most \(\binom j2\) excess request counts are absent, since a pair can be charged together at only one row. Thus \(K_U\le\min(K+\binom j2,j(1/4+\eta)u)\). In the calculation for \(2\le j\le31\), use \(K\ge K_U-\binom j2\) and \(K_U\le u+\binom j2\). This costs at most \(\binom j2\). Returning to actual outcomes at switched rows costs at most another \(\binom j2\) on \(S_U-H\). These bounded costs fit the margins.
* For \(j\ge32\), partition \(U\) into pieces of sizes 16 to 31 by first forming pieces of size 16 and merging any remainder into the final piece. In each piece \(W\) of size \(v\) the actual sum \(S_W\) is at least \(0.374(v-4)d-d-\binom v2\) since at most four of all targets have \(n_a>d/4\). This exceeds \(\sum_{a\in W}T_a\) for large \(d\). Summing and using the empty-set inequality gives (7).

The same reasoning allows uncharged requests distinguished by extra address data. Their probabilities can be included in \(r_i\) so long as the output at a row is still a single hit, miss or request. All coverage tests may simultaneously include any fixed number of partial sums on each target, for example a fixed mesh of suffixes of a public order. Outside the \(n_a\) special active rows, their expectations are exactly half the respective numbers of rows.

## Margin and rigidity alternatives

Fix \(0<\lambda<10^{-3}\) and take \(\varepsilon\le\min(10^{-7},10^{-5}\lambda)\) in the proof. If \(n_c\le(1-\lambda)d\), increase \(T_c\) in (3) by \(\lfloor 0.01\lambda d\rfloor\). This is valid by the following modifications. Just before the switches, (5) gives
\[
            S_c-H+\tau\ge (0.062\lambda-18\varepsilon)d
                   > T_c-d/4+\lfloor0.01\lambda d\rfloor,
\]
using the original \(T_c\le q+1\). If the single weak target needs switches, include the increase in computing \(L\). The same computation keeps \(H-\tau\le d/4\). The upper bound on \(L\) when positive increases by at most \(0.01\lambda d\), fitting the other singleton and larger-set margins. If there are two weak targets, the repair to \(q+2\gamma d+1\) already suffices.

Otherwise \(n_c>(1-\lambda)d\). All other targets satisfy \(n_a<\lambda d+1\) by (4). In particular there is at most one weak target. For every \(a\ne c\) the physical coverage, also on any prescribed partial sum, differs from half its active count by at most \(2\lambda d\), since switching for \(c\) changes at most one of its coordinates. Provided switched rows are counted pessimistically as hits and their requests are not blocked, the number of blocked requests for each such \(a\) is at most \(2\lambda d\). Indeed each unmodified critical row on the coordinate of \(c\) can contribute only at a shared coordinate, and fewer than \(\lambda d\) other rows and \(5\varepsilon d\) pre-switch replacements remain.

With the compressed views and distinct syndrome directions of the direct-forcing construction, the last statement holds also for aggregate counts at any \((M,s)\ne(M_c,s_c)\). Each unmodified critical row using the coordinate of \(c\) and requesting an address compatible there sees the same missing set \(M_c\cup\{i\}\), where \(i\) is its hidden label. This leaves \(M=M_c\) for every such request, and the edge at its seat \(v\) leaves only \(s=s_c\) or \(s=s_c+h_v\). The latter occurs at most once per distinct syndrome since all the \(h_v\)'s differ. This argument assumes that every charged request on a fixed coordinate records the coordinate's view and its endpoint.

In the margin case, for all but a bounded number of targets the same partial coverage estimate holds. Indeed fewer than \(\lceil2/\lambda\rceil\) targets have \(n_a>\lambda d\), by (4) on that many, and switches for at most two weak targets alter every other sum by at most two units. These coverage estimates concern tests reading one coordinate per active row, as in the selector hypothesis. A separate argument is required for any extra tests reading many coordinates in a single response row.

## Auxiliary tests confined to a single row

Fix \(\zeta>0\). Suppose there are also auxiliary tests, each reading at most \(2d\) distinct coordinates, all in the **same** row, and summing their binary literals. Require every auxiliary sum to differ from half its length by at most \(\zeta d\). The count, multiplicity and pairwise intersection assumptions on targets are imposed separately on the auxiliary family as well. It is enough to have the intersection and multiplicity bounds on underlying auxiliary supports with a fixed number of sums on each, for instance restrictions to a fixed mesh of suffixes. No extra intersection assumption between the two families is needed.

The same selector, including the preceding extensions, works with these additional requirements if the reference law for \(h_i,r_i,r_{ia}\) is the following fixed distribution instead of pure product. This distribution is determined by the auxiliary tests alone, hence still independent of the player's actual fair private row.

### The reference distribution

Within each row start with uniform raw bits. Use the sparse one-pass proof on the auxiliary family alone with tolerance \(\zeta d/2\) and no requirement to preserve whole-row marginals. Here each variable is simply one coordinate, the tests have \(2d\) rather than \(d\) terms at most, and the bounded-variable estimate still gives an exponential tail. The sparse neighbor proof applies without a row structure. In particular the probability that any particular coordinate changes is at most \(\exp(-a d)\) for a constant \(a>0\), since it is incident to at most \(d^B\) tests each with exponentially rare marking probability, and the probability of a global failure of the neighbor bound can be taken at most \(\exp(-d\log d)\). If any test fails after the pass, use one fixed good configuration instead. A good configuration exists by the same bounds. This randomized cleanup maps every raw row to a clean row with simultaneous auxiliary errors at most \(\zeta d/2\), with exponentially small change probability per specified bit. Use private independent random seeds for these maps.

In the selector take all outputs, hits, requests and coverage on the clean bits. Noncritical rows use this reference distribution. At a critical row the event of requesting \(z_i\) with its raw literal true has probability at least \(1/4+\eta-\exp(-ad)\), since its clean literal is necessarily true. Intersect this event with its image under complementing every other raw bit, leaving the seed unchanged. This gives a law on raw bits and seed of density at most \(1/\eta\) for large \(d\), with the same symmetry on the other raw coordinates. In particular the chosen literal is true in both arrays. Every specified bit of the clean array differs from the raw one with probability at most \(\eta^{-1}\exp(-ad)\) in this law. Thus (4) holds up to an additive error \(o(1)\) in the two expectation formulas. In (5) the singleton inequalities remain exact. A missing row contributes as before, an active row using its critical coordinate has nonnegative contribution, and the strict margin above \(0.062\) absorbs the exponentially small errors elsewhere. All estimates using (4) tolerate \(o(1)\) errors. For example the abundance of switchable rows is still at least \(0.479d\) for a weak target.

### Preserving the main coverage through cleanup

We give details since small marginal errors alone would not justify simultaneous control of exponentially many tests. For a prescribed constant \(A_1\) we may keep any \(k=\lceil A_1\log d\rceil\) whole raw rows within \(\exp(-A_2d\log d)\) of their original product law in the one-pass lemma, for any fixed \(A_2\). Indeed increase the coefficient of \(\log d\) in \(L\) to make \((M+1)\eta\) in that proof at most this small. Its \(K=k+L\) still gives dimension \(\exp(O((\log d)^2))\). Apply this both to the uniform noncritical rows and to the erasure step of bounded-density rounding on the raw critical rows. At critical rows the density on raw bits is the marginal of the joint density over bits and seed. Use the conditional seed distribution given the selected raw bits in the final output.

In the bounded-density proof retain the stronger conclusion of the partial revelation argument. At a successful regular leaf, except with probability at most \(\xi\), the revealed word has conditional completion density at least a positive constant. To see this choose the smooth test there equal to one below \(\gamma/2\) and zero above \(\gamma\), with constants selected for this test. Treat low completion density as failure. Given a successful revelation use uniform completion in the leaf set, with fresh independent randomness in each row. For any particular raw word the conditional kernel from the original product erasure law, restricted to this success event, has output probability at most a constant times its original uniform probability. Indeed conditional sampling on a set of density at least \(\gamma/2\) costs at most \(2/\gamma\) relative to unrestricted uniform filling. Fixing the tree path costs at most two to the power of the bounded tree depth. On a successful leaf the selected part has row density bounded away from zero if the partition isolates very small positive densities. This last provision is obtained by treating all density values below \(\xi\) as exceptional, adding at most \(\xi\) to the exceptional probability. Consequently using the conditional seed kernel also costs only a constant factor relative to the original joint law, by bounded density of the critical joint law divided by its raw marginal. The constant can depend on the fixed tolerance. One can start with \(\xi\) smaller by any required constant factor.

Condition on the selected parts and tree leaves throughout. For any main target and any specified \(k\) of its active rows, the probability that all are successful and cleanup changes the target bit in each is at most
\[
            (C\exp(-ad))^k+\exp(-A_2d\log d).
\]
This follows by applying the preceding row kernels to the approximate projected product law. Noncritical rows need no revelation step. If the two families are rounded separately, apply the bound within each family, then use a union bound. Choose \(A_1,A_2\) large in terms of \(a,B\). The union bound over at most \(\exp(Bd\log d)\) targets and \(d^k\) row choices then tends to zero. Hence every main target loses at most \(2k\) incidences through cleanup on successful rows. Failed or exceptional rows have arbitrarily small total fraction by the original argument and may be completed by any choices in their supports. This proves the needed simultaneous rounding estimates by using a sufficiently small initial tolerance.

Finally the replacements enforcing (6) use rows already cleaned, and the switches may be made directly on the clean bits without repeating cleanup. A row participates in at most one switch, hence the error in each auxiliary test increases by at most one. For large \(d\) it remains below \(\zeta d\).

# Two other finite observations

## Simultaneous blocking with disjoint observer sets

Partition the observers into groups \(j\). Each has a finite private state domain \(D_j\) and a response \(f_j:D_j\longrightarrow Q_j\), for instance all its outgoing requests. An incoming response vector \(q_{-j}\) imposes a requirement on \(x_j\in D_j\). Suppose any \(L\) opponent response vectors can have their requirements met simultaneously by one state. Let \(0<\delta_j<1\) satisfy
\[
     \sum_j\delta_j<1,\qquad
     |Q_j|(1-\delta_j)^L<1 \quad\text{for every }j .
\]
Then there are states \(x_j\) satisfying every requirement imposed by the actual responses \(f_i(x_i)\).

To prove this, restrict each \(Q_j\) to the image of \(f_j\). In a simultaneous game on the responses, observer group \(j\) receives payoff one if some state with its chosen response meets the incoming requirements, zero otherwise. Against any distribution of opponents' responses, some pure response has expected payoff at least \(1-\delta_j\). Otherwise sample \(L\) independent opponents' vectors. A union bound shows that with positive probability no response works on every sample, contradicting the hypothesis. At a mixed Nash equilibrium the expected payoff of each group is therefore at least \(1-\delta_j\). Some pure response vector has all payoffs one. Pick the witnessing states separately, as allowed by the disjointness assumption.

This proof directly applies to states seen by a single label, collecting all such states at that label into one domain. It does not make the witnesses compatible on shared state variables when several labels see the same information.

## An exact charge for fixed requests and two omitted labels

Let \(d=4q+2\). On independent fair private rows each label takes one of two actions, chosen without its own row. Either it performs a two-bit test on its row, or it issues a fixed request naming a target \(a\). Each target omits precisely two labels, and neither can request it. Let \(H,F\) be the number of successful and failed tests, counting no requests in either. Write \(D_a=2-F-\#\{\text{requests other than }a\}\). Then
\[
      \mathbb E\max\{H,\ \max_a(q+D_a)\}\le d/4 .
\]
Choose a maximizing index, with a null index if \(H\) is chosen. Denote the event of a nonnull index by \(A\). On any line varying row \(i\), if its action is a test then
\[
  \mathbb E_i[(1/4-H_i)\mathbf1_{A^c}+F_i\mathbf1_A]
        =\tfrac34\Pr_i(A),
\]
since \(F_i=1-H_i\) there. This covers three quarters of the probability that the chosen index omits \(i\). On a request line, \(\tfrac14\mathbf1_{A^c}+\mathbf1_A\mathbf1_{\text{mismatch}}\) covers the full probability of this omission. Summing the charges yields at least \(\tfrac32\Pr(A)\). This is exactly what is needed since \(q+2=d/4+3/2\). The estimate would not follow by first replacing \(D_a\) by its positive part.

# A simultaneous discrepancy law with observer marginals

This lemma allows arbitrary overlaps in the sets of labels observing a mode. Let the starting variables be finitely many independent fair bits. A family \(\mathcal P\) of at most \(\exp(Bd\log d)\) supports contains at most \(2d\) bits apiece. Each bit occurs at most \(d^B\) times and two different supports share at most one bit. At each support require a bounded number of sums of literals, on arbitrary subsets of the support, to lie within \(\zeta d\) of half their lengths. Here \(B,\zeta>0\) are fixed. Fix \(b\) and \(A>0\) as well.

For all sufficiently large \(d\) there are nonnegative density functions \(w_P\) depending on the bits of \(P\), each of mean one under the uniform law. For any subfamily \(\mathcal H\) let \(\mu_{\mathcal H}\) have density proportional to \(\prod_{P\in\mathcal H}w_P\). All these laws exist and satisfy every included test. Moreover whenever a set of coordinates \(R\) meets each support either in at most \(b\) bits or in the whole support, the marginal on \(R\) under \(\mu_{\mathcal P}\) has total variation distance at most
\[
       \exp(-Ad\log d)
\]
from the marginal under \(\mu_{\{P:P\subseteq R\}}\). This holds simultaneously for every such \(R\), without any bound on their number. Each \(w_P\) vanishes on the bad outcomes at \(P\) and is within \(\exp(-a d)\) of one on the good outcomes, for a constant \(a>0\) depending only on \(\zeta\) and the bound on tests per support. Its projections onto any \(K=\lceil L\log d\rceil\) bits are exactly uniform, where \(L\) may be any sufficiently large fixed constant in terms of the parameters.

## Construction and local bounds

Take the Walsh matrix construction of the one-pass argument, replacing \(d\) by at most \(2d\) as the support size. The bounded-variable inequality gives bad probability \(\exp(-\Omega_\zeta(d))\) even for a short sum since the tolerance is absolute. The matrix dimension is \(\exp(O_L((\log d)^2))\). Thus the preceding assertions for the individual \(w_P\)'s follow. Supports of size at most \(K\) have no bad outcomes for large \(d\) and can use \(w_P=1\).

Here is the elementary local lemma estimate needed below. Enlarge the independent raw bits by a separate uniform random number at each support. With \(\epsilon=\exp(-ad)\), accept a support when its number is at most \(w_P/(1+\epsilon)\). Each failure event has probability at most \(\epsilon\) and depends on bits at only that support and its own number. Its neighborhood has size at most \(D=2d^{B+1}\). Conditional on acceptance of any other subfamily its failure probability is at most \(2\epsilon\). Indeed induct on the size of the conditioning family, omitting neighboring conditions in the numerator, which leaves independence. The denominator for restoring them is at least \((1-2\epsilon)^D\ge1/2\) by induction and the multiplication rule. This also proves positivity of every conditioning event. Thus \(\mu_{\mathcal H}\) is precisely the bit law conditional on the corresponding acceptances. In particular an event on the bits of \(s\) supports has conditional probability at most
\[
                (1-2\epsilon)^{-s(D+1)}
\]
times its original probability, which is at most twice the original probability for \(s=O(\log d)\).

## Inserting a partially visible support

Let \(P\notin\mathcal H\) satisfy \(|P\cap R|\le b\). Under \(\mu_{\mathcal H}\), condition on all raw bits outside \(P\). Each neighboring weight depends on at most one remaining bit. Call a neighbor exceptional if either value of that bit makes one of its tests bad. This is an event on the exterior bits alone.

Put \(s=\lfloor K/4\rfloor\). The probability that at least \(s\) neighbors are exceptional is at most
\[
                    2D^s\exp(-a_1ds)
\]
for some \(a_1>0\). For fixed \(s\) neighbors, delete from each all coordinates shared with the others and with \(P\), at most \(s\) bits. If a support is exceptional, a test on its remaining coordinates must deviate by at least \(\zeta d-s\) from its new mean. These reduced tests are independent across the \(s\) neighbors. Apply the bounded-variable inequality and then the preceding conditional probability estimate. The displayed bound includes the union over choices of neighbors.

Outside this unlikely event absorb all exceptional factors into the conditional product measure on their at most \(s\) affected bits. Its normalizer is positive on almost every exterior configuration under consideration. All other bits of \(P\) remain uniform for this intermediate measure. The remaining neighboring factors are of the form \(1+v_Q\) with \(|v_Q|\le\epsilon\), each involving only one bit. Their product has intermediate mean at least \((1-\epsilon)^D\ge1/2\).

For any \(0\le f\le1\) depending on \(R\), expand
\[
       (w_P-1) f\prod_{Q\text{ nonexceptional neighbor}}(1+v_Q)
\]
in the intermediate expectation. Every term using at most \(s\) of the \(v_Q\)'s is zero, because the intermediate density, the test \(f\), and these factors together depend on at most \(2s+b\le K\) coordinates inside \(P\). This uses the unchanged projections of \(w_P\). The tail in absolute value is at most \(\sum_{j>s}(D\epsilon)^j\), since \(|w_P-1|\le1\). Returning to the actual conditional law costs at most a factor two. On the exceptional exterior configurations use the trivial bound one. Consequently
\[
    \left|\mathbb E_{\mu_{\mathcal H}} (w_P-1)f\right|
           \le 2D^s e^{-a_1 d s}+4(D\epsilon)^{s+1}.
\]
The same bound applies with \(f=1\). Dividing by the mean of \(w_P\), the change of the marginal on \(R\) when \(P\) is inserted is at most four times the right side. Starting with all fully visible factors, insert all remaining factors successively. Choosing \(L\) sufficiently large makes the total error at most \(\exp(-Ad\log d)\), as claimed.

# The selector with half cost per grant

The following is a different conclusion, conditional on a stronger scoring rule for the lower game. Granted requests are charged half a hit and denied requests zero. It handles modes visible to many players, including arbitrary missing sets, without requiring response functions on disjoint observer groups.

## Data

Take \(d\) players and the bit modes and supports of the simultaneous discrepancy lemma. Each bit has a set of players who see it. At each support \(P\), fix a common observer set \(M_P\). The support has a set of active players \(I_P\) disjoint from \(M_P\), one literal \(X_{P,i}\) per active player \(i\), seen by precisely \(M_P\cup\{i\}\). Other bits of that support, if any, are seen by precisely \(M_P\). Thus for any \(J\) the bits seen by at least one member of \(J\) contain all of \(P\) if \(J\) meets \(M_P\), and at most \(|J|\) bits of \(P\) otherwise.

Let \(n_P=|I_P|\), \(C_P=\sum_{i\in I_P}X_{P,i}\), and let \(t_P\) be an integer requirement. Disregard supports with nonpositive requirement in the pricing below. For all the others suppose
\[
            n_P\ge0.4d,\qquad t_P\le n_P/4 .
\]
For \(d=4q+2\), \(t_P=q-b_P\), \(n_P=d-l_P\), both conditions follow for sufficiently large \(d\) from \(b_P\ge\max(l_P/4-1/2,l_P/2-1)\).

A player may issue one request using only its visible bits and arbitrary external data independent of the entire mode array. A request names a true literal and affects any subset of supports containing that literal at that player. In particular a pair of players' requests jointly affect at most one support. Let \(k_P\) count requests affecting \(P\), \(N\) the number of requesting players. An ungranted request removes one point from nominal coverage at every affected support. A granted request removes none. The grants themselves are chosen after the requests.

**Claim.** There is a fixed mode law independent of requests and external data, supported on configurations satisfying all coverage discrepancies \(|C_P-n_P/2|\le10^{-30}d\), for which one can arrange
\[
    C_P-k_P+\#\{\text{granted requests affecting }P\}\ge t_P
                      \quad\text{for all }P,
     \qquad
    \mathbb E\#\{\text{grants}\}
               \le \tfrac12\mathbb E N+o(1).
\]
The error is uniform in all the response functions. The same law allows any fixed bounded number of additional discrepancy tests at each support with the same tolerance.

For example, suppose player \(i\)'s decision to request or issue a regular test is independent of its own private fair row, with that row independent of all modes, and each regular test has conditional success probability \(1/4\). If a request scores at most \(1/2\) on a grant and zero otherwise in the same averaged calculation, the total expected score is at most \(d/4+o(1)\).

## A deterministic bound on the number of grants

Write \((x)_r=x(x-1)\cdots(x-r+1)\) with \(r=20\). For a support with positive requirement define
\[
        g_P(C)=\frac{n_P/4-C/2}{(C)_r}
\]
when \(C\ge r\), and zero otherwise. In the stipulated discrepancy range \(C_P\ge0.19d,\ C_P-t_P\ge0.09d\) and \(|g_P(C_P)|\le10^{-12}d^{1-r}\), for large \(d\). Indeed \((C_P)_r\ge(0.18d)^r\). We claim there is a grant selection of size at most
\[
                N/2+\sum_{P:t_P>0}(k_P)_r g_P(C_P).      \tag{8}
\]

The cost at \(P\) by itself is \(u_P=(k_P-C_P+t_P)_+\). At most eleven supports have \(u_P>0\), since every such support has \(k_P>0.09d\) and any twelve have at most \(d+\binom{12}2\) requests counted with multiplicity. Put \(\mathcal W=\{P:u_P\ge12\}\). For \(P\in\mathcal W\),
\[
      u_P\le k_P/2+(k_P)_r g_P(C_P).
\]
Indeed with \(C=C_P,\ k=k_P,\ n=n_P\) the difference of the right side and \(k-C+n/4\) is
\[
        \frac{C-k}{2}
          -(1-(k)_r/(C)_r)(n/4-C/2).
\]
Here \(1-(k)_r/(C)_r\le r(C-k)/(C-r+1)\) by the union bound on the \(r\) factors, so the difference is nonnegative.

First grant every request affecting two or more members of \(\mathcal W\). At each member these cost at most ten toward its requirement by the pairwise intersection bound. Then add grants individually to reach every \(u_P\) in this family. If \(x\) requests affect no member of \(\mathcal W\), the number spent is at most
\[
     (N-x)/2+\sum_{P\in\mathcal W}(k_P)_r g_P(C_P),
\]
because each excess multiplicity across members saved one full grant. Any other support meets the \(\mathcal W\) requests on at most eleven players. Its ordered \(r\)-tuples of distinct requesting players thus all contain at least one of the \(x\) others. Across all these supports no ordered tuple occurs twice. Their correction terms have total absolute value at most \(10^{-12}rx\), by choosing the position of that other player. A remaining positive \(u_P<12\) implies \(x>0.09d-11\). If any such support exists the sum of their costs, at most \(121\), fits within \(x/2-10^{-12}rx\). If none exists this allowance is nonnegative. This proves (8).

## Averaging the correction terms

Use the simultaneous discrepancy law with \(b=r+1\), tolerance \(10^{-30}d\), and \(A>B+2\). Fix all external data. For an ordered tuple \(J\) of \(r\) distinct players write \(E_{J,P}\) for the event that all of them request \(P\). These events are disjoint in \(P\) for fixed \(J\). They are determined by the set \(V_J\) of bits seen by any player in \(J\).

Consider only \(J\subseteq I_P\) and large \(d\). The set \(R=V_J\cup P\) meets any support \(Q\ne P\) wholly or in at most \(r+1\) bits. Among the supports contained in \(R\), besides \(P\), only those already contained in \(V_J\) can have nonconstant weight, since a support of length at most \(r+1\) has no bad outcomes. The marginal lemma therefore replaces the law on \(R\), within \(\delta=\exp(-Ad\log d)\) in total variation, by the weight product on \(V_J\) and \(w_P\). In the latter law the conditional density on \(P\setminus V_J\) given \(V_J\) is exactly \(w_P\). Its normalizer is one by the preserved \(r\)-bit projection. This density changes the product law by at most \(\exp(-ad)\) in total variation, uniformly in the \(r\) visible values, since it is at most \(1+\exp(-ad)\).

On \(E_{J,P}\) all the visible literals of \(P\) equal one. Under the conditional product law on the other bits its count is \(r+Y\) with \(Y\sim\mathrm{Bin}(n_P-r,1/2)\). If \(Z\sim\mathrm{Bin}(n_P,1/2)\), then
\[
 \mathbb E g_P(r+Y)
    = \frac{2^r}{(n_P)_r}\mathbb E [(Z)_r g_P(Z)]
    = \frac{2^r}{(n_P)_r}
           \mathbb E[(n_P/4-Z/2)\mathbf1_{\{Z\ge r\}}]
    \le0 .
\]
The last inequality follows by removing nonnegative terms from a mean-zero expression. Since \(|g_P|\le d\) everywhere, in the original law this implies
\[
 \mathbb E[\mathbf1_{E_{J,P}}g_P(C_P)]
      \le 2d e^{-ad}\Pr(E_{J,P})+4d\delta .
\]
Sum over \(P\) and \(J\). The first terms have sum at most \(2d^{r+1}e^{-ad}\) by disjointness, and the second terms have sum at most \(4d^{r+1}\exp(Bd\log d)\delta\). This is \(o(1)\). The indicators sum over \(J\) to \((k_P)_r\), proving the claim by (8).

This calculation assumes that granting a request repairs every profile it affects at once. It does not assert the availability of a parity coupling that would justify the half-hit and zero-hit scoring hypotheses, or of a way to disclose grants without changing requesting players' response functions.

# A linear variance inequality for bounded functions with few readers per variable

Developed jointly with the author of work/run_coding_moment.tex. The stopping argument grew out of the third-moment argument there. This proof uses a square-function bound and a random exposure of readers for the cross terms.

Let the independent variables be finite with any product law \(\mu\). Suppose \(F=\sum_{i=1}^d f_i\), with \(|f_i|\le1\), and each variable read by at most \(k\) summands. Then
\[
          \operatorname{Var}_\mu F
             \le C_k\big(\mathbb E_\mu F-\min F\big).       \tag{9}
\]
The minimum may be taken on the support. Constants below are independent of the numbers of variables and functions, the alphabet sizes and the individual input probabilities.

## Exponential moments of the square function

Use a larger class. Each variable \(X_t\) has a reader set \(R_t\subseteq[d]\) of size at most \(k\). Write \(X[A]\) for the variables with \(A\subseteq R_t\). Take
\[
             H=\sum_{\varnothing\ne B\subseteq[d]} f_B(X[B]),
                 \qquad |f_B|\le1 .
\]
Fix any ordering of the variables and use its Doob differences \(\Delta_t\). Write \(S(H)=\sum_t(\Delta_tH)^2\). We claim
\[
        \mathbb E_\mu\exp(c_k S(H))
               \le\exp(C_k\operatorname{Var}_\mu H).      \tag{10}
\]
Positive constants depending only on \(k\) may change below. A fixed scaling of the bounds on the \(f_B\)'s changes only these constants.

Choose orthonormal product bases including the constant at each variable. The common reader set of a nonconstant basis element is the intersection of the \(R_t\)'s on its support. A nonzero coefficient in \(H\) has nonempty common reader set. Decompose
\[
       H-\mathbb E H=\sum_{A\ne\varnothing}H_A
\]
according to this exact set. These terms are orthogonal, are functions of \(X[A]\), and have variance at most \(4^k\) each since only terms with \(B\subseteq A\) can contribute. Let \(P_DG=\mathbb E[G\mid X[D]]\). Then
\[
  H_A=\sum_{D\supseteq A}(-1)^{|D|-|A|}
       P_D\left(\sum_{\varnothing\ne B\subseteq A}(f_B-\mathbb E f_B)\right).
                                                               \tag{11}
\]
The alternating sum retains exactly the indicated basis elements. This is a bounded term at \(D=A\) plus a sum at strict supersets \(D\), each summand bounded by \(2^{k+1}\). The latter sum belongs, up to scaling, to the general class with parameter \(k-|A|\), by replacing each \(R_t\) on \(X[A]\) by \(R_t\setminus A\).

We prove (10) by induction from \(k=0\). First we show
\[
         \mathbb E e^{c_k S(H_A)}-1
                         \le C_k\operatorname{Var} H_A.     \tag{12}
\]
Write \(Z=H_A\). Every difference of \(Z\) is bounded by \(B_k\), since each variable affects at most \(2^k\) terms in (11). Revealing one variable increases the conditional standard deviation by at most \(B_k\) after enlarging this constant. Indeed the old and new terminal laws couple by keeping all future variables and replacing just the one variable, which changes the terminal value by at most \(B_k\).

Stop the first time the accumulated square function exceeds one or the conditional standard deviation exceeds \(2^k+1\). The probability of stopping is at most \(2\operatorname{Var} Z\), by the mean of the square function and the maximal inequality on the nonnegative martingale of conditional expectations of \(Z^2\). At stopping both the accumulated square function and the conditional variance are bounded by constants. In the remaining product space (11) still represents the terminal variable by a bounded term and a sum in the smaller class. The latter sum has bounded conditional variance by the triangle inequality for standard deviations.

Any uniformly bounded terminal variable has a uniformly bounded exponential moment of its square function at some positive exponent. On every remaining product space the expected additional square function is at most the square of the uniform bound. Stop whenever another twice this amount has accumulated. Each new crossing has conditional probability at most \(1/2\), and each overshoot is at most four times that squared bound. This gives a geometric tail. Combining this with the induction hypothesis, \(S(U+V)\le2S(U)+2S(V)\), and Cauchy--Schwarz, gives a uniform bound on the conditional exponential moment at stopping. On no stop the exponential excess above one is at most a constant times the square function. Taking expectations proves (12).

Recall that for nonnegative functions \(g_j\) reading independent variables with at most \(p\) readers per variable,
\[
           \mathbb E\prod_j g_j \le
                    \prod_j(\mathbb E g_j^p)^{1/p}.
\]
Apply Hölder in the last variable to the at most \(p\) factors containing it, filling with constants, and continue through the other variables. With \(p=2^k\), each variable is read by at most \(p\) functions \(H_A\). Also \(S(H)\le p\sum_A S(H_A)\) pointwise, since each difference uses only groups \(A\subseteq R_t\). Apply the product inequality and (12) with a small enough exponent, and sum the variances by orthogonality. This proves (10).

## Some entropy consequences

Let \(\nu\) be another law on the product, absolutely continuous with respect to \(\mu\), and write \(h=D(\nu\Vert\mu)\). From now on use \(H=F\), let \(v_A=\operatorname{Var}H_A\), \(v=\sum_Av_A\) and \(p=2^k\). Write \(U_A=(\Delta_t H_A)_t\), so \(\|U_A\|^2=S(H_A)\) and \(\mathbb E_\mu\|U_A\|^2=v_A\).

Suppose nonnegative quantities \(Z_A\) on \(X[A]\) satisfy
\[
                 \mathbb E_\mu(e^{a Z_A}-1)\le B v_A        \tag{13}
\]
for fixed \(a,B>0\). For every \(\epsilon>0\),
\[
     \left|\mathbb E_\nu\sum_A Z_A-\mathbb E_\mu\sum_A Z_A\right|
                  \le\epsilon v+C_{a,B,p,\epsilon}h.        \tag{14}
\]
Indeed for \(0<s<a/2\), expansion gives
\(\mathbb E_\mu e^{\pm s Z_A}\le1\pm s\mathbb E_\mu Z_A+O_{a,B}(s^2)v_A\), using \(x^2 e^{a x/2}\le C_a(e^{a x}-1)\) on the positive axis. Apply the preceding product inequality to the exponential at parameter \(s/p\) and then use
\(\mathbb E_\nu Y\le h+\log\mathbb E_\mu e^Y\), which follows by Jensen. Taking \(s\) small proves (14). In particular
\[
 (1-\epsilon)v-C_\epsilon h
           \le\mathbb E_\nu\sum_A\|U_A\|^2
           \le(1+\epsilon)v+C_\epsilon h .                 \tag{15}
\]

For a set \(S\) of readers let \(\mathcal B_S\) be generated by all variables read by at least one member of \(S\). For a local variable on \(X[A]\), conditioning under \(\mu\) on \(\mathcal B_S\) retains locality. Thus (13) is preserved under any averaging of such conditional expectations by Jensen. Also
\[
 \sum_A\mathbb E_\nu
  D\big(\nu(X[A]\mid\mathcal B_S)\Vert\mu(X[A]\mid\mathcal B_S)\big)
                    \le p h.                              \tag{16}
\]
To see this, condition first on the exposed variables. Order the remaining independent coordinates of the reference law. In the relative entropy chain rule on any subset, each coordinate contributes at most its term in the full chain rule, by convexity under averaging omitted preceding variables. Sum using multiplicity at most \(p\), and average the initial conditioning.

Here is a vector form of (16). Suppose \(W_A\) is a vector on \(X[A]\) and (13) holds for \(\|W_A\|^2\). Then
\[
 \sum_A\mathbb E_\nu
    \|\mathbb E_\nu[W_A\mid\mathcal B_S]
            -\mathbb E_\mu[W_A\mid\mathcal B_S]\|^2
           \le\epsilon v+C_{a,B,p,\epsilon} h              \tag{17}
\]
for any \(\epsilon>0\). Truncate each vector to zero above a fixed norm \(T\). For the truncated part the difference of means has norm at most \(2T\) times total variation of the respective conditional laws. Its square therefore sums to at most \(2T^2ph\) by Pinsker's inequality and (16). In this use Pinsker follows by projecting onto a set realizing total variation and using that binary relative entropy as a function of its first parameter has second derivative at least four and vanishes to second order when the two probabilities agree. For the remainder let \(Z_A=\|W_A\|^2\mathbf1_{\{\|W_A\|>T\}}\). Both \(Z_A\) and \(\mathbb E_\mu[Z_A\mid\mathcal B_S]\) satisfy (13), with means \(o_T(1)v_A\). Conditional Jensen and (14) finish (17) by choosing \(T\) large and using a sufficiently small tolerance in (14).

## Cross terms by random exposure

Order the groups by increasing size, breaking ties arbitrarily. For each ordered pair \(A<B\) choose \(b=b(A,B)\in B\setminus A\). It suffices to prove
\[
 \left|\mathbb E_\nu
   \sum_t\sum_{A<B,\ A,B\subseteq R_t} (U_A)_t (U_B)_t\right|
              \le\epsilon v+C_{k,\epsilon}h.               \tag{18}
\]

Choose a random \(S\) by including each reader independently with probability \(1/2\). Write \(P_S^*G=\mathbb E_\mu[G\mid\mathcal B_S]\) and \(L_b=\mathbb E_S[P_S^*\mid b\in S]\). These operators are diagonal on the product basis. Every basis element in \((U_A)_t\) has common reader set exactly \(A\), since Doob differences just retain elements having last coordinate \(t\). For \(b\notin A\) at least one of its coordinates is invisible to \(b\). Conditional on \(b\in S\) that coordinate remains unexposed with probability at least \(2^{-k}\). Thus all the corresponding eigenvalues of \(L_b\) are at most \(1-2^{-k}\).

For fixed \(A\), index vectors by \((t,B)\) with \(A<B,\ A,B\subseteq R_t\). Write
\[
  (Y_A)_{t,B}=(U_B)_t,\qquad
  (W_A)_{t,B}=\sum_{\ell=0}^{N-1}L_b^\ell(U_A)_t,\qquad
  (Z_A)_{t,B}=L_b^N(U_A)_t.
\]
Here \(N\) is a fixed positive integer selected below. Both \(W_A,Z_A\) are local to \(X[A]\), and
\[
       \sum_A\|Y_A\|^2\le p\sum_A\|U_A\|^2,\qquad
       \mathbb E_\mu\|Z_A\|^2\le p(1-2^{-k})^{2N}v_A .
\]
The squared norms of \(W_A,Z_A\) satisfy (13) with constants depending only on \(k,N\). Indeed let \(L=\mathbb E_S P_S^*\). For \(G\ge0\) one has \(L_b^\ell G\le2^\ell L^\ell G\), by positivity and the same inequality for one application. Jensen therefore gives
\[
      \sum_{t,B}|L_b^\ell(U_A)_t|^2
                 \le p\,2^\ell L^\ell\|U_A\|^2 .
\]
Use Cauchy--Schwarz on the finite sum over \(\ell\) and Jensen on the averaging operators, followed by (12). This proves the asserted bounds even though \(b\) can vary with the vector entry.

By (14), (15) and Cauchy--Schwarz, the contribution of \(\mathbb E_\nu\sum_A\langle Z_A,Y_A\rangle\) can be made at most \(\epsilon v/2+C_{k,\epsilon}h\), taking \(N\) sufficiently large. The remaining first factors on the left of (18) are entries of
\[
             (I-L_b)(W_A)_{t,B}
        = 2\mathbb E_S[\mathbf1_{\{b\in S\}}(I-P_S^*)(W_A)_{t,B}] .
\]
For fixed \(S\) the entries of \(Y_A\) with \(b\in S\) are \(\mathcal B_S\)-measurable, since \(b\in B\). Taking the conditional expectation under \(\nu\) reduces each corresponding first factor to the difference of means in (17). Cauchy--Schwarz, (17), and the bound on \(\sum_A\|Y_A\|^2\) from (15) give \(\epsilon v/2+C_{k,\epsilon}h\) for the remaining contribution, using a sufficiently small tolerance in (17). Here and above one may bound products of square roots by weighted arithmetic means. This proves (18).

## Tilting the martingale

Expanding \(S(F)\) into the diagonal and cross terms, (15) and (18) imply for all \(\nu\)
\[
             \mathbb E_\nu S(F)\ge v/2-C_k h .
\]
Now write \(D_t=\Delta_t F\), so \(|D_t|\le 2k\). Choose fixed \(0<\eta\le1/(4k)\). At every step specify the conditional law of \(X_t\) under \(\nu\) to have density \(1-\eta D_t\) relative to the original independent marginal, at the actual history. This is a probability law by the defining zero conditional mean. Write
\[
           W=\sum_t\mathbb E_\mu[D_t^2\mid X_1,\ldots,X_{t-1}].
\]
Then \(\mathbb E_\mu F-\mathbb E_\nu F=\eta\mathbb E_\nu W\), and
\(\mathbb E_\nu S(F)\le(1+2k\eta)\mathbb E_\nu W\). The chain rule for relative entropy and \(\log x\le x-1\) give \(h\le\eta^2\mathbb E_\nu W\). Hence
\[
 v/2\le(1+2k\eta+C_k\eta^2)\mathbb E_\nu W
      \le \frac{1+2k\eta+C_k\eta^2}{\eta}
                           (\mathbb E_\mu F-\min F),
\]
which is (9).

## A lower bound with a random error

The same proof gives, for any \(Q\) and constant \(g\) with \(F+Q\ge g\),
\[
      \operatorname{Var}_\mu F\le C_k
            \left(\mathbb E_\mu F-g+\log\mathbb E_\mu e^Q\right).       \tag{19}
\]
Indeed \(\mathbb E_\nu Q\le h+\log\mathbb E_\mu e^Q\). In the last step above use
\((\eta-\eta^2)\mathbb E_\nu W\le\mathbb E_\mu F-g+\log\mathbb E_\mu e^Q\) instead.

For an application, take independent resource variables \(x_M\) read by the members of voter sets \(M\) of size at most \(k\). Each actor \(i\) observing exactly the variables \(x_M\) with \(i\in M\) may request a color of one resource \(M\) with \(i\notin M\). Its request collides according to a condition on its chosen color and \(x_M\). Assume each fixed color at a resource has collision probability at most \(C/d\), and at most \(L\) collisions can occur at one resource. Let \(Q\) be the number of colliding actors.

For every fixed \(\theta>0\) we have
\[
    \log\mathbb E e^{\theta Q}
       \le C\big(e^{\theta 2^{k+1} L}-1\big)/L .
\]
Independently color the actors red or blue with probability one half each. Count in \(Z\) just collisions by red actors requesting entirely blue sets. Conditional on all data except the coloring, each collision is retained with probability at least \(2^{-k-1}\). For a fixed coloring reveal all resources with at least one red voter. All red requests are now fixed, and the retained counts are independent over entirely blue resources, bounded by \(L\) and having total mean at most \(C\). Apply convexity of the exponential on \([0,L]\) and the elementary product estimate \(1+x\le e^x\). Jensen on the coloring finishes the bound. This argument also works conditional on unrelated external data held fixed in the definition of all the request functions, provided the resources retain their independent reference laws.

# Hidden eligibility gates for sparse supplemental grants

The next reduction avoids simultaneous response cycles altogether. It uses tournament eligibility as in *Consecutive thresholds in the hat game*, with a further random restriction shared between resources.

Let \(I=[d]\) have a tournament. Resource \(M\subset I\), \(|M|\le k\), is seen by exactly its members. Write
\[
          V_M=\{i\in I\setminus M:i\to j\text{ for every }j\in M\}.
\]
For fixed \(k\), a tournament can be chosen with all \(|V_M|\ge 2^{-k-2}d\), by the binomial tail bound and a union bound over polynomially many sets. Take independent \(\eta_i\in\{0,1\}\) with mean \(p>0\), where \(p\) is a small fixed constant. Call \(i\) open if \(\eta_i=1\).

At each resource generate its baseline data as a function of \((\eta_i)_{i\in V_M}\) and a private seed \(U_M\), the seeds being independent of one another and of the gates. External data independent of these random variables are allowed throughout. A player \(i\), seeing the baseline data of the resources containing it, makes at most one request to an \(M\) with \(i\in V_M\). Its external information may include the other players' private fair rows. A collision for a fixed request depends on just its resource data and the request. Assume that for every fixed gate realization the conditional probability over the local seed of a collision is at most
\[
                       \frac{C\eta_i}{p d}.               \tag{20}
\]
The bound may apply on the event of sufficiently large candidate pools, with collisions defined to be absent on a local pool failure. Here \(C\) does not depend on \(p,d\).

For example one may partition the open members of each eligible pool into blocks of size at most \(L\) and draw two independent uniform choices of block. A given request can collide only if the requester is open and its block is selected at least once. If each candidate pool has at least \(\delta d\) underlying eligible players, it has at least \(p\delta d/2\) open members except with probability \(\exp(-\Omega_\delta(pd))\). This works simultaneously for polynomially many fixed pools. Here \(C=4L/\delta\) suffices. Another example takes two independent random samples of \(L\) open candidates and counts a collision if either includes the requester.

The baseline view at \(i\) is independent of its own gate **and of every gate \(\eta_j\) with \(i\to j\)**, jointly. Indeed every baseline resource in this view has \(i\) as a member, so any gate used in generating it belongs to a label pointing to \(i\). This remains true even if all gates used by that resource are revealed. It would fail if its hidden choice of whether to be edited were itself revealed at this stage.

Write \(T_i\) for the baseline target, possibly null, and \(Q\) for the number of colliding actors. Let \(Q_0\) count collisions at targets containing at least one open member. Since \(U_M\) is independent of the information choosing \(T_i=M\) even given all gates,
\[
 \begin{split}
   \mathbb E Q &\le\frac{C}{pd}
       \sum_i\sum_{M:i\in V_M}\mathbb E[\eta_i\mathbf1_{\{T_i=M\}}]
         \le C,\\
   \mathbb E Q_0 &\le\frac{C}{pd}
       \sum_i\sum_{M:i\in V_M}
       \mathbb E[\eta_i\mathbf1_{\{T_i=M\}}\mathbf1_{\{\exists j\in M:\eta_j=1\}}]
         \le Ckp .
 \end{split}
\]
For the second line, given \(T_i=M\), the gates of \(\{i\}\cup M\) still have their original independent law.

Now keep the baseline choices unchanged on every resource containing an open observer. Edit only resources all of whose members are closed. Never give supplemental eligibility to a closed player. Then every player who could collide has **exactly its original view**, since all resources visible to an open player remain unchanged. A closed player may change its requests arbitrarily but cannot collide. Thus the discarded fixed-resource cost is at most \(Ckp\) in expectation. All demands to editable resources are known before any editing takes place. This is exact and does not require a bound on the number of potential responses or on the number of states observed by one player.

To apply a theorem about centered two-bit tests on independent rows, one can first condition on the gates, the external menu tables, and the fixed-resource seeds, independently of the rows. The editable states are then the only decision variables. The original open players generate all potential collision demands as functions of the rows and the conditioned data. A closed player's centered test may still depend on all editable states in its view. Hiding the resulting information is a separate question, now with demands specified before the choices. In particular this argument does not assume that adaptive changes are independent of private rows.

Choose \(p\) after \(C,k\), then \(d\) sufficiently large. A local deterministic fallback at undersized pools avoids revealing any global conditioning. If the probability of any fallback is \(o(1/d)\), even a cost of \(d\) there has vanishing expectation. The same estimates with an extra constant factor apply to a fixed bounded number of requests per player.

A further application is to fair activation of individual supplement candidates. Suppose two independent baseline menus are proposed at each resource. If at most \(\rho pd\) eligible players request a given resource and each can hit a specified menu with probability at most \(C/(pd)\), then with all their requests fixed a donor can choose a menu avoiding them unless both proposals are hit. The conditional probability of both is at most \(C\rho\) times the sum of the individual hit probabilities for the first proposal. On a fixed grid of \(s^k\) possible observer rows the same union bound costs at most \(C\rho s^k\) times the sum over the grid, provided the load condition holds at all grid points used. This illustrates the low-load restriction. The gate argument by itself places no such restriction on a resource with many applicants.


# Signed corrections when a helper cannot see its own contacts

This is a finite lemma for the large matching case. The notation \(d\) denotes the large size parameter. The arrays need no probability assumptions. Later the data will be chosen by the two-step concentration lemma in work/run_forcing.md.

## Deletion calculation

A block consists of at most \(C d\) fixed positions, some empty in the terminology below, some carrying distinct labels, and some inert. A non-inert position \(v\) also carries a set of contacts \(C_v\) among a different universe of labels. Write \(F,S\) for the empty and occupied non-inert positions, \(n=|F|\), and \(i_v\) for the distinct label at \(v\in S\). Each distinct label has a bit \(\xi_i\). Write \(S_b\) for the positions with bit \(b\) and \(I_b\) for the corresponding labels. The contact sets may intersect arbitrarily. Data held fixed in this calculation can include contacts from inert positions.

Write \(X\) for the data and \(U=\bigcup_{v\in F\cup S}C_v\), \(V=\{i_v:v\in S\}\). Let \(D(X)\) be a scalar depending only on \(U,V\) and the fixed data. In particular it does not use which positions carry the individual contacts or distinct labels. Fix \(b\in\{0,1\}\). Suppose for all contact and distinct-label deletions used below,
\[
  |D(X)|\le M,\qquad
  \left|\sum_{i\in I_b}D(U,V\setminus\{i\})\right|\le W .
  \tag{21}
\]
The second bound may hold with the summation extended over up to \(c\) additional labels in fixed data, with the natural interpretation of deleting one such label. This replaces \(W\) in (21) by \(W+cM\).

Write \(X^v\) for the state moving \(v\in S_b\) to \(F\), erasing \(i_v\) and keeping the contacts, and \(E_vX\) for erasing all contacts at \(v\). The symbol \(E_v\) also acts on functions by substitution. We seek a helper response function \(H\) with
\[
 (TH)(X)=
 \frac1n\sum_{v\in F}H(E_vX)+
 \frac1{n+1}\sum_{v\in S_b}H(E_vX^v)
 \simeq D(X).                                                     \tag{22}
\]
The denominators in each term are computable by the actor at \(v\) on inserting itself as an empty position with no contacts.

Assume \(n\ge\delta d\) and \(|U|\le\kappa d\), with \(\kappa\) sufficiently small relative to \(\delta\). Put
\[
 (LG)(X)=
 \frac1n\sum_{v\in F}(I-E_v)G(X)+
 \frac1{n+1}\sum_{v\in S_b}(I-E_v)G(X^v),\qquad
 H=\sum_{j=0}^{t-1}L^jD.
 \tag{23}
\]
For \(1\le t=o(d)\), there exists a fixed \(0<\rho<1/2\) such that for \(d\) large,
\[
 |H|\le 2M,\qquad
 |TH-D|\le \rho^t M+O_{\delta,C}\left((W+M)/d\right).
 \tag{24}
\]
In particular \(t=O(\log\log d)\) suffices to make the first error at most one for any specified polylogarithmic upper bound on \(M\).


Here is the proof. In an ordered expansion of \(L^jD\), a position originally in \(S_b\) loses its distinct label on the first occurrence and counts in \(F\) thereafter. All contact-deletion differences commute and do not affect the coefficients. An ordered tuple \(a=(v_1,\ldots,v_j)\) has coefficient at most \(n^{-j}\), multiplying a mixed difference
\[
       \prod_{v\in A}(I-E_v)D(X^A),\quad A=\{v_1,\ldots,v_j\},
\]
where \(X^A\) erases the distinct labels of \(A\cap S_b\) without touching contacts. The product has one factor at each distinct position because \(I-E_v\) is idempotent. The differences vanish unless \(A\) is a union of full nonempty sets of carriers of contact labels. Indeed, if \(v\in A\) lies in no such set contained in \(A\), each contact of \(v\) has a carrier outside \(A\) and deleting the contacts at \(v\) makes no difference after any deletions inside \(A\). When the condition holds, at most \(j\) carrier sets suffice in the union, by taking one witnessing set per position.

With \(a_0=|U|\), the number of potentially nonzero ordered tuples is at most
\[
              j^j\sum_{\ell=0}^j {a_0\choose\ell}
                 \le (C_1\max(a_0,j))^j .                          \tag{25}
\]
Here \(C_1\) is an absolute constant. For \(j\le a_0\) the usual binomial bound follows by substituting \(j/a_0\) into the binomial theorem, and for \(j>a_0\) use \(2^{a_0}\). A mixed difference has absolute value at most \(2^jM\). Consequently \(|L^jD|\le\rho^j M\) for \(j\le t\), on choosing \(\kappa\) small enough that \(2C_1\max(\kappa d,t)/(\delta d)<\rho\). This proves the first assertion of (24).

Since \(TH=(I-L)H+(n+1)^{-1}\sum_{v\in S_b}H(X^v)\), it remains to estimate the latter sum. In the expansion at \(X^v\), the eligible domain \(F\cup S_b\) and the potential supports counted by (25) are unchanged. Fix a tuple \(a\) with support \(A\). For \(v\in S_b\setminus A\) the coefficient is independent of \(v\). In each of the at most \(2^j\) terms of the mixed difference, summing over these \(v\)'s is precisely (21) at the state where the labels of \(A\cap S_b\) have been removed and the relevant contact deletions have been made. At the at most \(j\) remaining \(v\)'s use the pointwise bound. Thus
\[
   \left|\sum_{v\in S_b}(L^jD)(X^v)\right|
              \le \rho^j(W+jM).
\]
Summing the geometric series proves (24). This use of the sum bound in (21) avoids any multiplication of the number of simultaneous probabilistic events by the number of ordered deletion sequences.


## Application to a block of helpers

Use a fixed number of public blocks in a graph of tags of size at most two. Discard greedily the actors adding two uncovered labels and write \(W_0\) for all labels thus covered. The other actors are survivors. Their residual tags are empty or singleton. Deleting any survivor preserves the whole greedy list and \(W_0\). Fix a block \(J\). Among its survivors, let \(S\) consist of all globally unique residual occurrences, and \(F\) all other survivors. At \(v\in S\) use the residual label \(i_v\). At every survivor use \(C_v\) equal to the part of its tag in \(W_0\). The labels belonging to some \(C_v\) are repeated in the original graph, since they also occur on a discarded actor. For the small-repeat regime assume that their number is at most \(\kappa d\). Keep fixed the support of the residual labels at positions of \(F\), the contacts of discarded positions, the discard list with its tags, and the complete data outside \(J\).

For a fixed \(b\), let \(D_b\) be the needed signed correction for the pair of possible successful parities at completion bit \(b\), defined on the projection consisting of these fixed data, the set of residual labels in \(J\), and the set of contacts in \(J\). This signed correction can be a centered first-layer error from the ordinary selections. Assume (21) holds with \(M=O((\log d)^{7/2})\) and \(W=O(d\sqrt{\log d})\) for the sum over all residual labels of bit \(b\) in \(J\). Write \(c\) for the number of distinct residual labels repeated globally. At most \(c\) additional labels occur in the latter sum. The deletion computations in (23) never change the discarded list. They only erase tags or parts of tags on survivors. In applying (21) the fixed projections may be consistently reindexed if the names of isolated discarded pairs are immaterial.

A survivor \(v\) evaluates \(H_b/n\) at its observed data with itself inserted as an empty tag. For a true \(S\) actor of bit \(b\), this is exactly the corresponding term at \(E_vX^v\) in (22), with denominator \(n+1\). For a true \(F\) actor this is exactly the term at \(E_vX\), except possibly when removing a repeated residual occurrence loses its label in \(J\) or makes another occurrence globally unique. Such exceptions number at most \(3c\) in the block. Higher multiplicities create no further problem. The calculation uses no assignment of the repeated residual labels to the individual \(F\) actors, once those actors and the support of their residual labels have been determined. The exceptional terms cost \(O_\delta(cM/d)\) by the uniform bound in (24). Thus the total true signed correction differs from \(D_b\) by
\[
                     O_\delta(1+\sqrt{\log d}+cM/d).                \tag{26}
\]

A lower cutoff on \(n\) is harmless if \(D_b\) vanishes whenever the computed lower estimate \(n'_J=\#\{\text{survivors in }J\}-\#\{\text{residual labels in }J\}\) is below \(2\delta d\). Indeed \(n'_J\le n\), and each step in (23) raises \(n'_J\) by at most one. If \(n<\delta d\), all relevant \(D_b\)'s vanish, including after inserting a single extra empty tag. In the rule use zero for the signed correction when the apparent \(n\) is below \(\delta d/2\), and otherwise use (23). Near either cutoff this agrees with the preceding argument for large \(d\), using \(\delta/2\) in the smallness requirement on \(\kappa\).


## Realizing the signed corrections by legal guesses

Use the same common pair of positions at each full profile for each completion bit \(b\), with center \(W_0\). A survivor fills all visible bits using the actual values and all missing bits with its single chosen \(b\). At a true \(F\) actor the pair can be used for either \(b\), and at a true \(S\) actor it can be used for \(b=\xi_{i_v}\). Ineligible cases need not score. At a requested \(b\), predicting the total raw parity \(t\) at this pair gives a correct two-bit guess when eligible and the actual successful parity at \(b\) equals \(t\).

One can choose the original \(b,t\) by applying the common-column lemma of work/first_low_roles.md separately within each block. In calculating roles **only**, treat residual labels that occur in another block as blanks and remove them from the local label universe. All actors in the block know this set. The number \(h\) of missing labels in each such calculation equals the global number missing. The two successful parities are still those of the full-profile boxes. At fixed successful parities the original scores in \(J\), ignoring ordinary overrides, therefore total at least \(n/2+|S|/4-O(1+\sqrt h)\). The choice of \(b,t\) outside \(J\) uses \(J\)'s labels only through their supports and the common greedy list. This permits those choices to be tested in constructing the centered \(D_b\).

Take \(r=C_2M/d<1\) for a sufficiently large constant. On each observed line without an ordinary override retain its original action with probability \(1-r\). Assign additional probability
\[
            r/4+(-1)^t H_b(X_{\rm obs})/n_{\rm obs}
\]
to each \((b,t)\), with the cutoff just described. These four additional probabilities are nonnegative by (24) and sum to \(r\). The signed increments add \(D_0(-1)^{t_0^*}+D_1(-1)^{t_1^*}\) up to twice (26), where \(t_b^*\) is the successful parity at \(b\). The unsigned uniform terms contribute \(r/2\) on \(F\) and \(r/4\) on \(S\). Accordingly the expected score on survivors differs by \(O(1+\sqrt{\log d}+cM/d+rK)\) from the sum of the following three quantities, when at most \(K\) survivor lines take ordinary overrides.

* Take \(1-r\) times the original score on every survivor before overrides, plus \(r(n/2+|S|/4)\).
* Subtract the original individual scores on the overridden lines and add their actual ordinary scores.
* Add the signed correction displayed above.

The error \(O(rK)\) comes from skipping all changes at the ordinary lines. This formulation needs only a lower bound on the original score if the deterministic mean debit of the overrides has already been accounted for.

Finally take the choices independently over seat and full finite observed tag-and-bit profile, after the ordinary schedules have been fixed. For a fixed full profile and fixed successful parities the score has independent summands bounded by one, each changed with probability at most \(r\), hence total variance \(O(M)\). Bernstein's bound gives simultaneous deviation \(O(\sqrt{M\log d}+\log d)=o((\log d)^3)\) by the symmetric local lemma. Indeed one line can be extended in only \(d^{O(1)}\) ways to a full tag-and-bit profile, since its missing tag has size at most two. The events range only over these discrete role and bit data and the four pairs of successful parities. No line needs to encode the actual stack names. The construction is conditional on the availability of projected corrections satisfying (21), and does not itself establish sufficiency of the deterministic mean debits.


## Donor availability from observed cardinalities

Suppose all tags have size at most two, \(b_*\) actors were discarded by the greedy matching, and \(e\) distinct labels occur at least twice, before deletion of that matching. Suppose \(b_*\ge\beta d\), \(e\le 2\kappa d\), and the number \(N\) of seats is at least the number of distinct labels present. Use \(G\) fixed public blocks of sizes at most \(\beta d/8\). If \(k_J\) is the number of labels present in \(J\) and \(a_J\) counts two-label tags both of whose labels occur just once within \(J\), define
\[
                 g_J=|J|-k_J+a_J.
\]
Then \(g_J\le n'_J\) as defined above. In fact if \(b_J\) actors of \(J\) are discarded, the covered labels present in \(J\) include their \(2b_J\) distinct labels. Every actor counted by \(a_J\) but not discarded has at least one label covered, distinct from those \(2b_J\) labels and from the labels at all other such actors. Hence the total number of covered labels present in \(J\) is at least \(b_J+a_J\), as needed.

Also
\[
                 \sum_J g_J\ge b_*-Ge.
\]
Indeed the total of the \(k_J\)'s exceeds the total label count by at most \((G-1)e\). At most \(e\) discarded actors fail to carry two globally private labels, since each such actor contains a repeated label and the discarded pairs are disjoint. Take \(\kappa\) small compared to \(\beta/G\), and choose \(\delta\) small compared to \(\beta/G\). For any given block \(A\), the sum over \(J\ne A\) of \(w_J=(g_J-4\delta d)_+\) is then \(\Omega_\beta(d)\). A single insertion or deletion of a two-label tag perturbs the vector of \(g\)'s in total absolute difference at most five, since only the two touched labels and the removed or inserted actor can change the counts.


Within \(A\), divide the public ranks into consecutive intervals of lengths proportional to \(w_J\), \(J\ne A\), rounding the cumulative endpoints down. Use the interval of \(v\) as its assigned channel \(J\). The true assignments are changed at only \(O_{\beta,G}(1)\) positions if each actor separately estimates all \(g\)'s with a bounded total error. Indeed all moving endpoints are within a bounded distance of their true positions. No lower bound on the count of actors of a particular type in an individual interval is asserted. This is suitable when the reserve corrections are spread over all private pairs outside \(J\), independently of the interval assignment.

The primitive random flags must not use \(g\) as part of their key. One can include all \(d^{O(G)}\) possible vectors \(g\) as tests. In a signed test \(D\) each incorrect channel assignment then costs a bounded amount, so \(D\) varies by \(O_{\beta,G}(1)\) under bounded perturbations of \(g\). Use the actor's observed vector as a fixed parameter throughout (23). Its resulting \(H\) differs by \(O_{\beta,G}(1)\) from that at the common true parameter, by the same mixed-difference estimate applied to the difference of the two \(D\)'s. Thus the final signed sums change by \(O_{\beta,G}(1)\). No claim about the individual random flags at two different projected supports is needed.

## A variant of the high parity rule using bounded lists

In the sorting rule of work/first_low_roles.md take an even integer \(R\ge2\). Sort the singletons first as there, then the first \(R\) occurrences of each repeated label grouped by label in public order within that label, then all remaining seats in public order. The choice \(t_v=(v+I_{-v})\bmod 2\) gives the same high bound. For a group of more than \(R\) occurrences, removing any of its first \(R\) members brings its old \((R+1)\)-st member into the group, moving across exactly the same number of seats independently of which member was removed. Hence the \(t_v\)'s for these first \(R\) members alternate and balance exactly. The doubleton argument is unchanged. All other \(F\) ranks alternate after erasing the balanced even groups.


# Switching to a local strategy when many labels repeat

Here all actors have tags of size at most two. The fixed universe has \(D=O(d)\) labels, each with one bit at all its occurrences, and \(N=O(d)\) ordered actors. Let \(h\) count absent labels and \(e\) count distinct repeated labels. Assign a weight \(w_v\) to each actor according to the number of labels occurring at that actor alone. Give \(1/2,1/4,0\) respectively for zero, one, or two such private labels. Thus
\[
                    \sum_v w_v=N/2-D/4+(h+e)/4.                   \tag{27}
\]
Fix constants \(\kappa>0\) and \(C>0\). Suppose a global strategy has, at each graph of tags and bits, at most \(d^C\) possible vectors of individual *credited* scores in \([0,1]\), one of which lower bounds the actual scores simultaneously on every deal with this graph. More precisely the choice of the vector may depend on the deal. For instance one vector per pair of successful parities and ordinary checksum word suffices. On a graph where the global strategy is unused one may use the identically zero vector.

For \(p=p(e)\) zero up to \(\kappa d\), linear up to \(2\kappa d\), and one thereafter, there is a single local/global strategy with the following property. Given any fixed \(\eta>0\), for \(d\) sufficiently large the total score is at least
\[
       (1-p)G+p\sum_vw_v-\eta p d-O_{\kappa,C,\eta}(\log d),        \tag{28}
\]
where \(G\) is the global credited total for the same deal. At \(e\le\kappa d\) it agrees exactly with the global strategy. Each actor uses either the global action already specified for its view, or an action at a product box whose center is visible and whose eligible participants add at most one label each. Thus this gives an actual join when the global margin on \([\kappa d,2\kappa d]\) dominates \(\log d\), taking \(\eta<\kappa/8\).


Partition into public large blocks of a fixed size \(P\), leaving fewer than \(P\) actors on the global rule. For each block and each profile of tags and label bits **outside that block**, draw one Bernoulli decision of mean \(p(e_{\rm out})\), where \(e_{\rm out}\) counts distinct repeated labels outside. If positive, partition that block uniformly into subblocks of size \(l\), where \(P\) is a multiple of \(l\). Draw independently across all these keys. All members of a large block know its decision and partition. Here \(l\) is a large constant and \(P/l\) a still larger constant, depending only on the displayed parameters.

For each active subblock put all labels visible outside the subblock into its center. Inside, discard greedily the first actor adding two labels, extending the center by its tag, and repeat until no such actor remains. Each survivor can compute that center, the survivor list and all other residual tags there. Call every survivor with one residual label an \(S\), even if repeated, and the rest \(F\). In every product box used here specify the same bit \(b\) on all labels outside the center. Thus activation of any \(S\) requires just \(b\) equal to its residual bit.

Choose \(b_v\) by assuming oneself an \(S\). Use the parity of the resulting rank among the \(S\)'s, plus the sum modulo two of all the other \(S\)-bits with multiplicity. At the full profile the eligible \(S\) actors are exactly one parity of their ranks, so their number differs from half their population by at most \(1/2\). The \(F\) actors are eligible unconditionally.


For the prediction \(t\), form a graph on words on this survivor list over the alphabet \(F,S_0,S_1\). A line at \(v\) with all other letters fixed gives one edge from the word with letter \(F\) to the word with letter \(S_{b_v}\). Split vertices by the edge's \(b\). The edges can be two-colored so that at each split vertex the two counts differ by at most one. Indeed the graph is bipartite by the parity of the number of \(S\) letters. Pair up incident edges at each vertex, leaving at most one unmatched, and color alternatingly on the resulting trails and even circuits. Take the line color as \(t_v\). Each actor can do this from the other letters only. At each successful parity this gives a total of at least \(f/2+s/4-2\), for the respective survivor counts \(f,s\). This argument is valid also if some formal words have no corresponding actual tags.

An actor suffers no loss relative to its weight in (27), before the two-unit rounding debit, unless it carries some nonprivate label all of whose carriers are in the same subblock. Indeed otherwise its private labels coincide exactly with its labels outside the initial center. Actors with two such labels are discarded, the other actors retain their private labels. Charge a full unit per offending incidence, writing \(B\) for the count of those incidences in a large block. Conditional on activation, each incidence at a repeated label has probability at most \((l-1)/(P-1)\) of being offending, by choosing just one other carrier. Thus \(\mathbb E[B\mid{\rm active}]\le 2P(l-1)/(P-1)\).

For a fixed credited vector, denote by \(G_A\) the sum of its entries on a large block \(A\). Its replacement changes the total lower bound by at least
\[
              Z_A=\mathbf1_{\rm active}
                    \left(\sum_{v\in A} w_v-G_A-2P/l-B\right).
\]
These variables are independent over the blocks at this fixed graph. We have \(p(e_{\rm out})\le p(e)\) and \(p(e)-p(e_{\rm out})\le2P/(\kappa d)\). Hence by (27), including the bounded leftover, the expected global score plus all these changes is at least the first two terms of (28) minus
\[
              O\left(p d/l+p d\,l/P+P/\kappa+P\right).
\]
Take \(l,P/l\) large enough to absorb the first two errors into \(\eta p d/2\).


The variables have absolute value \(O(P)\) and total variance \(O(P p d)\). By Bernstein, the deficit below this expectation is at most \(\eta p d/2+C_3\log d\) with failure probability at most \(d^{-T}\) for any fixed \(T\), taking \(C_3\) sufficiently large. One key of the independent block decisions occurs on only \(d^{O(P)}\) graphs, since the only unknown tags are inside its own block, with size at most two. Including the choices of credited vector, the event dependency degree is polynomial. Take \(T\) larger than its exponent by at least two and apply the symmetric local lemma. This proves (28).

If there are initially larger tags, one may first discard actors by repeatedly choosing the first actor that adds at least three labels, and cover all those labels. This preliminary list is exactly known to all its survivors. If \(a\) discards cover \(2a+r\) labels then \(r\ge a\). Write \(4q+m\) and \(4q\) for the initial numbers of actors and label places after the two pivots. Now \(N=4q+m-a\), \(D=4q-2a-r\), and (27) becomes \(q+m/2+(r+h+e)/4\). Thus the local regime has room for the \(\eta pd\) debit in (28) on its whole transition. All constants can be taken uniformly in the preliminary list by treating it as fixed common data.


# Two singleton deletions remove the need to know the set of eligible labels

This version supersedes the use of (21) if only the initial label support of \(J\) is recorded in a projected state. That support can contain many labels on discarded pairs, so using the sum over it in (21) would generally cost too much. No change to the contact sets is needed.

Use the notation of (22)–(25), put
\[
     (BG)(X)=\frac1{n+1}\sum_{v\in S_b}G(X^v),
       \qquad R=\sum_{j=0}^{t-1}L^j ,
\]
and replace (21) by the following assumption at all required deleted states,
\[
 |D(X)|\le M,\qquad
 \left|\sum_{\substack{i,j\in Q\\i\ne j}}D(U,V\setminus\{i,j\})\right|
       \le W_2\qquad(Q\subseteq I_b).                               \tag{29}
\]
The pairs here are ordered. In the projection it suffices to test all subsets of the labels present in \(J\) and absent outside \(J\), since the genuinely eligible singleton labels are such a subset.

Use the response
\[
                    H=R D-R B R D .                               \tag{30}
\]
As \(T=I-L+B\), its exact error is
\[
                  TH-D=-L^tD+L^t B R D-B R B R D.
\]
For \(d\) sufficiently large the following bounds hold,
\[
 |H|\le C_3M,\qquad
 |TH-D|\le C_3\left(\rho^t M+\frac{W_2}{d^2}+\frac Md\right),        \tag{31}
\]
where \(C_3\) depends on \(\delta,C\).


Require the smallness condition after (25) with \(2t\) in place of \(t\). Expand \(L^j B L^kD\) on ordered tuples of length \(r=j+k\). The set \(F\cup S_b\) stays constant throughout, and the single operation at \(B\) removes a distinct label without changing contacts. For any specific position used by \(B\), all contact differences therefore combine into the same product as in (25) on the union of the two tuple supports. The coefficients may depend on the order but never on the contacts. Consequently
\[
                   |L^j B L^kD|\le (Cd/n)\rho^r M.
\]
This bounds both the size of (30) and the first two error terms in (31).

For \(B L^j B L^kD\), fix an ordered tuple of length \(r\) from the two powers of \(L\), with support \(A\). The two \(B\) operations choose an ordered pair of distinct original \(S_b\) positions. For pairs avoiding \(A\) every such pair is possible and has exactly the same coefficient, of magnitude at most \(n^{-r-2}\). In each expanded term of the mixed contact difference the remaining \(D\) sum is exactly (29) over the labels in \(S_b\setminus A\). The other erased distinct labels, those with positions in \(S_b\cap A\), are fixed for this sum. The exceptional pairs touching \(A\) number at most \(2rCd\) and can be charged pointwise. Counting the possible tuples by (25) gives
\[
        |B L^j B L^kD|
           \le n^{-2}\rho^r (W_2+2rCd M).
\]
The double sum over \(j,k<t\) proves (31). In particular \(W_2=d^{1.9}\) and a polylogarithmic \(M\) suffice. The extra deletion at \(B\) increases by one the depth needed in the lower-cutoff argument. The bounded-parameter perturbation argument also applies to (30), since its pointwise bound in (31) uses only the sup norm of \(D\). Use \(C_3M\) instead of \(2M\) when choosing the probability of a donor action.
