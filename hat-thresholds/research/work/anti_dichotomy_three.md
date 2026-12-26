# Bounded visibility with at most one common mask per triple

This proof uses the vector transfer in [anti_dichotomy_transfer.md](anti_dichotomy_transfer.md) and the primary score estimate in the companion notes. This is a working draft.

## Product law

Fix a desired error \(\epsilon>0\) and a fixed load cutoff \(L\). Count requests only at resources with at most \(L\) applicants. This implies the first-\(L_0\) version by taking arbitrary \(L\gg L_0\) and losing another \(L_0d/L\). Each resource \(T\subseteq[d]\) has at most \(k\) viewers, its members, for a fixed \(k\ge3\). Assume any three distinct actors jointly observe at most one resource. This is automatic for all resources of size at most three. Write \(Y_i\) for the resource named by actor \(i\), which cannot contain \(i\). The capacity fraction is \(\alpha>0\). All constants such as \(a,D,K,b\) below are fixed before sending \(d\) to infinity.

Take \((k+2)\beta<\alpha/3\). At each \(T\), independently, use the following independent raw variables.

* For every \(i\notin T\), a primary bit \(B_{T,i}\) and a filler bit, iid Bernoulli \(\beta\). Write \(Z_{T,i}=B_{T,i}/\beta-1\). Except for scoring and the analytic transfer, observe these bits only through their OR.
* An independent Bernoulli \(\beta\) auxiliary bit \(B_{T,i,j}\) for each \(i\notin T,\ j\in T\), with centered score \(Z_{T,i,j}=B_{T,i,j}/\beta-1\).
* A permission bit per \(i\) as specified below. Take \(b_T\) to contain every \(i\) with at least one successful bit or permission. Replace an oversized set by the empty set.
* Independently with probability \(\delta_d=d^{-1/10}\), override \(b_T\) by a legal state drawn according to a soft maximum below.

Keep all raw data. Call the raw data coarsened only at the primary OR pairs the ordinary data. Write \(W_{ij}\) for the bundle of ordinary data at masks containing both \(i,j\).

Use the probabilities \(p_{ij}=\Pr(j\in Y_i)\), \(h_j=\sum_i p_{ij}\), and
\[
 p^*_{ij}=\mathbb E[\min(G_i,K)\mathbf1_{j\in Y_i}],\qquad
 h^*_j=\sum_i p^*_{ij}.
\]
Here \(G_i\) is a nonnegative local density, and \(K>1\) is fixed, eventually sufficiently large. Choose \(D\) large in terms of \(\epsilon\). Write \(w_j\in[0,1]\) for the product of two continuous decreasing ramps applied to \(h_j,h^*_j\), one up to \(D\) and zero above \(2D\). Put \(\theta=d^{-1/4}\). As \(p_{ij}\) rises from \(\theta\) to \(2\theta\), let \(t_{ij}\) rise continuously from zero to one. All ramps are constant beyond their specified endpoints. The permission probability at \(T,i\) is \(\max_{j\in T}w_j t_{ij}\), empty maximum zero. Only \(O(D/\theta)=o(d)\) entries at any mask have positive permission probability. Thus oversizing has probability \(\exp(-\Omega(d))\).

At mask \(U\) take override masses proportional to
\[
 \exp\left(d^3\sum_{i\ne j\in U}\sigma_{ij}
                 \Pr(j\in Y_i\mid b_U=c)\right)
\]
at legal state \(c\), where \(\sigma_{ij}\) falls from one to zero between \(3\theta\) and \(4\theta\). At a fixed point the entropy bound on at most \(2^d\) states gives, for \(p_{ij}\le3\theta\) and \(U\supseteq\{i,j\}\),
\[
       \Pr(j\in Y_i\mid b_U=c)\le 4k(k-1)\theta/\delta_d+d^{-2}=o(1).
       \tag{1}
\]
This holds also conditional on the entire raw input at \(U\).

For \(i\notin T,\ j\in T\), put
\[
 q_{ij,T}
  =\frac{\mathbb E[\min(G_i,K)\mathbf1_{Y_i=T}\mid W_{ij}]}
             {\max(1,\mathbb E[\min(G_i,K)\mid W_{ij}])}.
\]
Choose \(a>0\) small in the primary score estimate. A proposal \(e=(i,j,T)\) has amplitude
\[
  c_e=w_iw_j\,\sigma'_{ij}\,\psi(q_{ij,T}),
\]
where \(\sigma'_{ij}\) falls from one to zero between \(2\theta\) and \(3\theta\) and \(\psi\) rises from zero to one between \(a\) and \(2a\). Finally set
\[
          G_j=\prod_{e=(i,j,T)} (1+c_e Z_{T,i,j}).
\]
The proposal is active when \(c_e>0\). It depends only on \(W_{ij}\), and its own score mask \(T\) is outside that bundle. Each \(G_j\) uses only the ordinary data of actor \(j\).

All these equations have a simultaneous solution by Brouwer. Use the product of probability simplices for the independent primitive laws allowed to vary, and a cube for all amplitude tables on all ordinary inputs. Compute \(G\) and the probabilities from the proposed laws and tables, then return the laws and amplitudes given by the formulas. For conditional probabilities fix the indicated inputs and integrate over the independent remaining coordinates, even at zero-probability settings. The update is continuous.

## Uniform estimates

Each ordered pair has at most \(1/a\) active proposals. The probability of any activation for the pair \((i,j)\), given any one mask, is uniformly \(o(1)\). For a mask containing \(i,j\) use (1) and \(K/a\) times the conditional probability there. Otherwise use independence. Also
\[
 \mathbb E\#\{T:(i,j,T)\text{ active}\}\le p^*_{ij}/a.
\]
At each anchor \(j\), the expected total number \(N_j\) of active proposals is at most \(2D/a\). Group by applicant and use read-\((k-1)\) Hölder, as every mask containing \(j\) has at most \(k-1\) other viewers. Thus \(N_j\) has all fixed exponential moments uniformly bounded, independently of \(K\). In particular every fixed moment of \(G_j\) is bounded independently of \(K\).

The mean of \(G_j\) is \(1+o(1)\) uniformly. Expand in nonempty sets of active proposals. For each selected proposal with hidden score at mask \(T\), a nonzero term requires a different selected proposal with applicant in \(T\), since otherwise its score is isolated. For any proposal with caller \(i\), the other caller \(i'\in T\) has a bundle sharing at most one mask with \(W_{ij}\), so (1) bounds its activation probability given \(W_{ij}\) by \(o(1)\). The expected number of such interactions is \(o(1)\). Bound the entire expansion on this event by \((1+\beta^{-1})^{N_j}\) and use the moment estimates. Consequently \(\sum_j h_j^*\le (k+o(1))d\). Let \(J\) be the actors with \(w_j=1\). Its complement has size at most \((2k+1)d/D\) for large \(d\).

Retain only anchors in \(J\), keeping their incoming proposals even from callers outside \(J\). We shall delete some proposals by functions of their own raw pair bundles. Call the resulting amplitudes \(c'_e\). Put
\[
 A(s)=\mathbb E\prod_{j\in J}G'_j(s),\qquad
 G'_j(s)=\prod_{e=(i,j,T)}(1+s c'_e Z_{T,i,j}).
\]
Every fixed exponential moment of \(\sum_j N_j\) is \(\exp(O(d))\) by read-\(k\) Hölder over the anchors. Thus every fixed moment of \(G'_j(s)\) stays uniformly bounded on each fixed disk of complex \(s\).

## Coloring the inputs for transfer

For analytic purposes let actor \(j\) see all the raw data of its incident masks, and enlarge the observation by its own raw primary bit at each possible hidden target. The raw variables have at most \(k+1\) viewers each. Use the color cylinder notation \(M_j,D_{j,\ell}\) of the transfer lemma. In testing \(G_j\), ignore \(j\)'s own hidden primary bits. Distinguish raw pair bundles \(\widetilde W_{ij}\) from the coarsened \(W_{ij}\).

For a proposal \(e=(i,j,T)\), write \(E_e=\{c_e>0\}\), \(p_e=\Pr(E_e)\). Given any \(v\in T\setminus\{j\}\), specify the raw data at the unique mask containing \(i,j,v\), if there is such a mask, and all raw primary bits with applicant \(v\) in \(\widetilde W_{ij}\). Call these observations \(D\). Uniformly,
\[
       \mathbb E \Pr(E_e\mid D)^2 \le o(1)p_e .                 \tag{2}
\]
Indeed after fixing the single mask the conditional probability \(p\) is \(o(1)\) by (1). The remaining strip of revealed primary bits occurs in the event only through its noisy OR with independent filler bits. The one-coordinate operator \(f\mapsto\mathbb E[f(B\lor F)\mid B]\) contracts \(L^u\) into \(L^2\) for some \(1<u<2\). To see this, it is a strict \(L^2\) contraction on the centered line, since equality in conditional Jensen would make the function constant. On the compact unit sphere away from constants strict contraction persists by continuity for \(u\) close to two. Near a nonzero constant normalize the mean to one, write the input as \(1+z\) with centered \(z\), and use \(\|1+z\|_u^2=1+(u-1)\mathbb E z^2+O(\|z\|_\infty^3)\). Take \(u-1\) larger than the squared contraction on the centered line. Tensorization follows by iterating this estimate and Minkowski for \(u\le2\). Averaging the remaining inputs first gives an input in \([0,1]\) with mean \(p\). Thus the conditional second moment after observing the strip is at most \(p^{2/u}\). Integrating proves (2).

Give the actors independent uniform colors among \(b\) colors for a sufficiently large fixed \(b\). Discard a proposal unless all vertices in \(\{i\}\cup T\) have distinct colors. For each \(v\in T\setminus\{j\}\) of color \(\ell\), discard the proposal also unless
\[
      \Pr(E_e\mid \widetilde W_{ij}\cap D_{j,\ell})\le\tau_d,
      \tag{3}
\]
where \(\tau_d\to0\) sufficiently slowly. These decisions depend only on the raw pair bundle.

The expected active losses at any anchor are at most \(O(1/b)+o(1)\), with expectation over the coloring as well. To verify the estimate for (3), condition on the specified distinct placement of the at most \(k+1\) vertices. On \(\widetilde W_{ij}\) the test then observes \(D\) in (2) plus all coordinates visible to one of two random color classes, those of \(j,v\), among the remaining vertices. Take \(\lfloor b/2\rfloor\) disjoint pairs of classes as trials, with the same specified data \(D\) supplied to each. Each trial has the correct marginal. Conditional on \(D\) and the class partition, every remaining raw coordinate is seen by at most \(k-1\) trials, at most \(k-2\) from other vertices of its mask and one from the possible extra primary bit viewer. If \(p_D=\Pr(E_e\mid D)\), any \(k\) specified trials fail simultaneously with probability at most \((p_D/\tau_d)^{k/(k-1)}\), by Markov and read-\((k-1)\) Hölder. By (2) and interpolation \(\mathbb E p_D^{k/(k-1)}=o(1)p_e\), so every such tuple costs \(o(1)p_e\) for slowly vanishing \(\tau_d\). The number of failing trials on \(E_e\) is bounded by \((k-1)\mathbf1_{E_e}\) plus the number of failing \(k\)-tuples. Divide by the number of trials and sum over all proposals and target vertices. The color collision losses satisfy the same estimate directly.

Fix a coloring with total expected active loss \(O(d/b)+o(d)\). Delete the discarded proposals, retaining exactly the other amplitudes as \(c'_e\). The chance of losing more than \(\xi d\) active proposals can be made \(\le\exp(-Cd)\) for any fixed \(\xi,C>0\) by first choosing \(b\) sufficiently large. Indeed the loss counts grouped by ordered pair have read at most \(k(k-1)\), are bounded by \(1/a\), and their means sum to \(O(d/b)+o(d)\). Apply exponential Markov. Moreover
\[
 d^{-1}\sum_{j\in J}\mathbb E |G_j-G'_j(s)|^p
 \quad\hbox{can be made arbitrarily small}                   \tag{4}
\]
for every fixed \(p\), uniformly for \(s\) sufficiently close to one. For deletion use Cauchy--Schwarz with the exponential moments of \(N_j\); for the change of \(s\), telescope the bounded factors and use the same moments.

## Pseudorandomness at a single anchor

For every fixed \(b\), uniformly over \(j\in J\), the ordinary cut norm of \(G'_j(s)-1\) is \(o(1)\) on each fixed disk of complex \(s\).

Expand \(G'_j(s)-1\) into nonempty sets of distinct proposals. Truncate at degree \(Q\); the remainder in \(L^1\) goes uniformly to zero as \(Q\to\infty\) by the exponential moments of \(N_j\). At each remaining degree order the selected proposals in a deterministic order, distinguish the first, and group the sum by the color \(r\) of its caller and the set \(P\) of colors of its target vertices other than \(j\). Thus \(r\notin P\) and \(|P|\le k-1\).

Against a product of ordinary cylinder tests, remove the tests for the colors in \(P\) by successive Cauchy--Schwarz. At step \(\ell\in P\), duplicate all raw coordinates at the anchor visible to color \(r\) but outside \(D_{j,\ell}\), treating previously doubled coordinates as vectors of independent copies. The removed test is independent of these coordinates. The result, after taking the appropriate power, is bounded by a joint expectation with one copy of the grouped sum for each of the \(2^{|P|}\) vertices of the box, and with the other bounded tests copied as well.

Expand the copied sums. The distinguished first-copy score bit \(B_{T,i,j}\) is never duplicated, since its mask does not contain a vertex of color \(r\); it is an auxiliary bit, so there is no extra primary viewer. It occurs in none of the remaining tests, since \(T\) contains no other vertex of the anchor color and its other colors were removed. It has mean zero after centering, and hence a term vanishes unless either the exact same proposal is selected in some other copy or some selected proposal in any copy has caller \(i'\in T\setminus\{j\}\). Indeed otherwise no other selected amplitude can use its mask.

The second possibility has probability \(o(1)\) even without fixing the distinguished proposal. Given the first-copy bundle of an active proposal, the other caller's bundle in any copy shares at most one mask with it. Apply (1) and sum over the at most \(k-1\) candidate callers per first proposal, using \(\mathbb E N_j=O(1)\). In the first possibility choose a step \(\ell\) on which the copies differ. The shared coordinates of the two caller bundles are contained in \(\widetilde W_{ij}\cap D_{j,\ell}\): every coordinate in the caller bundle is seen by color \(r\). Conditional on the shared coordinates the first-copy chance of the specified surviving proposal is at most \(\tau_d\), by (3) and averaging over the larger set. The two copies are otherwise independent on these bundles. Sum against the second-copy probabilities, whose sum is \(O(1)\).

Thus every nonzero expanded term is supported on a union of events of total probability \(o(1)\). The sum of absolute values of all expanded terms has uniformly bounded second moment by the fixed number of copies and the exponential moments of their \(N_j\)'s. This proves the assertion after undoing the square roots, summing the bounded number of groups and letting \(Q\) increase.

## The auxiliary polynomial

For each fixed \(R>1\) we have \(\sup_{|s|\le R}|A(s)|\le \exp(o(d))\). Expand \(\prod_{j\in J}(1+(G'_j(s)-1))\) over subsets of anchors. The terms involving at least \(\rho d\) anchors, for any fixed \(\rho>0\), contribute \(\exp(-\omega(d))\) in total by the many-residual conclusion of the transfer lemma. The proof there works with complex conjugates in the iterated squares. Ordinary cut pseudorandomness suffices since the extra bits at each actor can be frozen when testing a function independent of them. Smaller subsets contribute at most
\[
      \sum_{m<\rho d}\binom dm C_R^m
\]
for a fixed constant \(C_R\) by read-\(k\) Hölder and the moment bounds. Let \(\rho\) decrease to zero.

Since \(A(0)=1\) and \(A(s)\ge0\) for real \(s\in[0,1]\), there exists \(s\) in any fixed closed subinterval of \((0,1)\) of positive length with \(A(s)\ge\exp(-o(d))\). To see this, write \(\ell\) for its length, take \(R>4e/\ell\), and truncate the series of \(A\) at degree \(n=\lfloor\rho d\rfloor\). The tail on the interval is at most \(\exp(o(d))R^{-n}/(R-1)\) by the coefficient estimate on that disk. Interpolating the truncation at \(n+1\) equally spaced points and evaluating at zero costs at most \((2e/\ell)^n\), by the factorial denominators in the Lagrange formula. The claimed bound follows upon letting \(\rho\) decrease to zero.

## The primary polynomial

An actor \(i\in J\) is assigned its primary score only when all of the following hold.

* No permission for the actual request \(Y_i=T\) is certain.
* Every \(j\in T\cap J\) satisfies \(q_{ij,T}<2a\).

This is an ordinary local test. Put \(I_{i,T}\) equal to the indicator that this test holds and \(Y_i=T\). For \(j\in T\cap J\), whether or not the proposal survived the color deletion,
\[
 \mathbb E[\min(G_i,K) I_{i,T}\mid W_{ij}]
    \le 2a\big(1+\mathbb E[G_i\mid W_{ij}]\big).                 \tag{5}
\]
This holds when conditioning on the full raw pair bundle as well, by independence of the primitive coordinates and measurability of \(G_i,I_{i,T}\) with respect to ordinary data. Consider
\[
 P_s(t)=\mathbb E\prod_{i\in J}
         G'_i(s)\left(1+t\sum_T I_{i,T} Z_{T,i}\right).
\]
Its constant coefficient is \(A(s)\). For every prescribed \(\lambda>0\) and sufficiently large prescribed \(C\), the parameters can be chosen so that
\[
 \left|\mathbb E\prod_{i\in J}G'_i(s)
                   \prod_{i\in S}\left(\sum_T I_{i,T}Z_{T,i}\right)\right|
                   \le e^{-Cd}\qquad
                 (S\subseteq J,\ |S|\ge\lambda d).             \tag{6}
\]
We give the parameter order in the proof.

First choose \(a\) so small that the [primary score estimate](anti_dichotomy_primary.md) applies with bound \(8a\), size \(\lambda d\) and rate \(C+5\). This is before the choice of moment constants and transfer accuracies. All fixed moments of the auxiliary weights are now bounded uniformly in \(K,b,s,d\). For the primary estimate choose \(\gamma>0\) small after these bounds. It is enough to use a rate \(C+5\) since there are at most \(3^d\) terms per fixed \(S\).

For the factors at \(i\in S\), apply the [vector transfer](anti_dichotomy_transfer.md) to \(H_{i,T}=G'_i(s)I_{i,T}\), rescaling \(Z\) to variance one. This gives \(h_{i,T}\ge0\) with \(\sum_T h_{i,T}\le1\) and residual of enlarged cut norm at most \(\delta\), for any required fixed \(\delta\). In fact we can delete from \(h\) a total expected mass as small as desired, at all but \(\gamma d/4\) actors, to achieve (1) of the primary score estimate with bound \(8a\). To verify this claim, list every pair \(j\in T\cap J,T\) for which the conditional mean of \(h_{i,T}\) given the raw bundle \(\widetilde W_{ij}\) is greater than \(8a\). Write \(L_i'\) for the total length of these lists over \(j\). Each \(j\)-list is of length at most \(1/(8a)\), the sum of their expected lengths is at most \(k/(8a)\), and \(L_i'\) has bounded fixed exponential moments by read-\((k-1)\) Hölder. Let \(F_i\) be the expectation of the total listed \(h\)-mass counted with multiplicity. Thus \(8a\mathbb E L_i'\le F_i\).

Group lists by the color of \(j\). The same-color list is visible in \(M_i\), and all other color lists are visible in the respective cylinder sets. The corresponding score entries are also visible there. Pairing the enlarged discrepancy with the sum of the listed primary bits, centered and divided by their standard deviation, proves that
\[
 F_i\le\mathbb E\sum_{\rm listed} H_{i,T}+o_\delta(1).
\]
Here and below a list sum includes multiplicities. To justify the error, trim each sum to a large fixed number of entries, apply the cut estimate to each bounded test and use the exponential tails and fixed moments for the rest. Take the trim level and \(\delta\) after \(b\). Replacing \(G'_i(s)\) by \(\min(G_i,K)\) in this bound has arbitrarily small error on average over \(i\), by (4), the uniform moments and Cauchy--Schwarz with \(L_i'\). By (5) the new sum is bounded by \(2a\mathbb E[L_i'(1+G_i)]\). Again (4) allows replacing \(G_i\) by \(G'_i(s)\) with small average error. Since each trimmed list length is an ordinary cylinder test up to a fixed scalar, the cut estimate for \(G'_i(s)-1\) yields
\[
       F_i\le 4a\mathbb E L_i' + \mathrm{error}_i
                 \le \tfrac12 F_i+\mathrm{error}_i.
\]
The errors have arbitrarily small mean absolute value. Thus deleting every listed entry costs arbitrarily small expected mass except at a sufficiently small fraction of actors. Keep the untrimmed \(h\) at those exceptional actors, counting them as local exceptions. Deleting a listed entry means setting it to zero on its witnessing input bundle, so the resulting conditional bound holds everywhere in the support.

Expand each factor at \(i\in S\) into its trimmed dense primary term, the deleted primary term, and the original transfer residual. At \(i\in J\setminus S\) expand \(G'_i(s)=1+(G'_i(s)-1)\). If at least \(\gamma d/4\) factors are transfer residuals or nontrivial unselected factors, use the many-residual conclusion of the transfer lemma. For an unselected factor ordinary cut pseudorandomness also implies enlarged cut pseudorandomness by freezing its own hidden bits. The required \(\delta\) can be chosen after \(b\), since the trimming errors from (4) need only be small independently of this \(\delta\). If at least \(\gamma d/4\) are deleted factors, their arbitrarily small \(L^{k+1}\) norms and read-\((k+1)\) Hölder give the required bound, using uniform \((k+1)\)-st moments at the other actors. Otherwise all exceptional terms together occupy fewer than \(\gamma d\) actors. The original transfer residual is itself a signed linear score sum with ordinary local coefficients of total absolute mass bounded by \(G'_i(s)+1\), and the other terms have the required form for the primary estimate. Apply that estimate. This proves (6) after summation.

For clarity, choose \(K\) large to control the clipping error, \(b\) large to control (4) and deleted-proposal losses, and \(s\) in a sufficiently small fixed left neighborhood of one. Then choose the transfer cut tolerance small enough for the given \(b\). Finally \(d\) is sufficiently large, absorbing all the fixed parameters. Tiny deleted-mass tolerances for the read-\((k+1)\) bound are fixed before \(K,b\), independently of the cut tolerance later needed for a large number of residuals.

## Conclusion

Suppose every assignment has at least \(\epsilon d\) counted misses. Take \(D\) so large that fewer than \(\epsilon d/8\) actors were omitted. The probability that at least \(\epsilon d/8\) counted requests are at overridden or oversized masks is \(\exp(-\omega(d))\). Indeed from the sources of these requests take an independent set of linear size in the graph of arrows to viewers of their targets, using average degree at most \(2k\). Condition on all their ordinary inputs. Their targets avoid this set, and include linearly many distinct masks by the load cutoff. Their independent bad flags have probability \(o(1)\) each. Sum over at most \(2^d\) possible sets. This argument uses only that a counted target occurs at most \(L\) times among the chosen actors, without conditioning directly on that counting event.

Also discard profiles with at least \(\epsilon d/8\) active proposals lost in the coloring. Their probability can be made \(\exp(-C'd)\) at any prescribed rate by taking \(b\) large. The contributions discarded on \(|t|\le2\) are negligible by the fixed moment bounds and Cauchy--Schwarz, taking \(C'\) large. Every remaining counted miss at a retained actor and a good mask either has a missing primary bit in a primary term, or has a missing auxiliary bit in a retained amplitude-one proposal, with the possible losses in the coloring charged separately. Indeed a certain permission would prevent a miss, and the lack of such a permission implies \(p_{ij}<2\theta\) for every retained target viewer. An auxiliary witness \(q_{ij,T}\ge2a\) then has amplitude one. Distinct missing callers give distinct auxiliary factors.

If at least \(\epsilon d/4\) auxiliary factors of this kind are missing, the profile contributes a factor \((1-s)^{\epsilon d/4}\) in addition to the crude bound \((1+\beta^{-1})^{\sum N_j}(1+2\beta^{-1})^d\). Its expectation can be made \(\le e^{-10d}\) by choosing the fixed interval for \(s\) sufficiently close to one. Discard these profiles too. The resulting polynomial has a zero of order at least \(\epsilon d/4\) at \(t=1\), because the remaining profiles have at least this many missed primary terms and each contributes \(1-t\).

Choose \(s\) in the specified interval with \(A(s)\ge e^{-o(d)}\) as above, so the resulting constant term is at least \(e^{-o(d)}\). The original terms of degrees less than \(\lambda d\) contribute on \(|t|=2\) at most
\[
        A(s)\sum_{m<\lambda d}\binom dm(2/\beta)^m
        \le \exp\big(O_\beta(\lambda\log(1/\lambda))d+o(d)\big),
\]
by positivity of the auxiliary weights. Terms of larger degree have negligible contribution by (6). Choose \(\lambda\) small enough in terms of \(\epsilon,\beta\) and \(C\) sufficiently large in (6). The upper bound on the circle contradicts Jensen's formula with the indicated order of vanishing. This proves the stated covering theorem.

## Arbitrary finite multiplicities

Each viewer set \(U\) may carry an arbitrary finite nonempty family of independently addressable resources. Each has the same capacity bound. The actor now names a specific resource, and the load cutoff is imposed separately at each resource. The conclusion is uniform even as the multiplicities grow. In particular this applies to a fixed finite collection of rows at each viewer set.

To prove this, carry the resource identifier in every score, label, probability of a specific label and proposal. Membership, size and incidence statements about a label refer to its viewer set. Raw primary, auxiliary, filler and permission bits are separate at the different resources. The entire collection of data with one viewer set is a single block. For the override at \(U\) choose the vector of all its resource states jointly, using the same formula with exponent multiplier \(d^3 m_U\), where \(m_U\) is the number of its resources. The log of the number of legal vectors is at most \(d m_U\log 2\). The conditional estimate (1) therefore remains valid with the full block specified.

There is one modification to the override probability. Multiply it by \(\max_{j\in U}\chi(h_j)\), with empty maximum zero, where \(\chi\) is one up to \(2D\) and decreases continuously to zero at \(3D\), staying zero above it. Estimate (1) is only needed for a pair with both weights positive. For such a pair every common block has multiplier one. Any two distinct caller bundles at an anchor share at most one block. These observations verify every use of the hypothesis on triples. All sampling, moment and transfer bounds are independent of the number of labels per block. In particular the incoming-arrow bound counts only the label actually named by each source, and the noisy-channel argument fixes a whole block in (2).

It remains to check the discarded-profile estimate. Oversizing before the override remains independent across individual resources. The earlier independent-set argument therefore works without modification for oversizing. For a block having a positive override probability, there is at least one viewer \(j\) with expected incoming load \(h_j\le3D\). Let \(n_j\) be its realized load, counting every request to every resource which it sees. For fixed \(\xi>0,C>0\) choose a constant \(H\) so large that
\[
 \Pr\!\left(\sum_{j:\,h_j\le 3D,\ n_j>H} n_j>\xi d\right)
                     \le \exp(-Cd).
\]
Indeed the set of such \(j\)'s has size at most \(kd/H\). For any specified subset \(A\) of the viewers of expected load at most \(3D\), of size at most \(kd/H\), let \(X_i\) be the number of viewers of \(Y_i\) in \(A\). Then \(0\le X_i\le k\), the sum of expectations is at most \(3Dkd/H\), and the family has read at most \(k\). Thus for \(t>0\)
\[
 \mathbb E\exp\left(t\sum_i X_i\right)
         \le \exp\left((e^{k^2t}-1)\frac{3D d}{kH}\right).
\]
Take \(t\) large depending on \(\xi,C\), then \(H\) large and sum over at most \(2^d\) subsets.

Outside the displayed exceptional event, all but \(\xi d\) of the requests to blocks with a positive override probability land on blocks of actual load at most \(H\). If linearly many of these requests encounter an override, take an independent set of their sources in the arrow graph as before. Their named resources belong to linearly many distinct blocks, all disjoint from the selected sources. Independently each of these blocks is overridden with probability at most \(\delta_d\). The union bound over source sets again gives \(\exp(-\omega(d))\). Choose \(\xi\) smaller than the error allowance for discarded requests and \(C\) large enough for the moment estimates. This proves the extension.
