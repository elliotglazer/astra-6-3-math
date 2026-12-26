# Audit of the matching and coupling arguments in run_coding_K2.tex

I checked lines 5599–6275, the interface with (P1) and (P2), and the construction of trial passes and retained paths at 7411–7736. Line numbers refer to the copy with SHA-256
644E6132C030AABC6A2B209CED9B10CF7D7B3CC888328106AA0C29A9F05AB609.

**Verdict.** The matching, low moment, entropy and coupling estimates work, including the use of variable tests at the intermediate cuts. The stated lift supplies the common family structure and the independent ideal seeds needed for (P1). I found no substantive gap in those arguments. This audit does not establish the separate finite score bound or the full forcing induction.

I would make two conventions explicit in the theorem statements. At 5622 the two paired sets may both be empty. A row with no designated bits is admissible, including the deterministic center row used later. At 6009–6010 specify one prescribed ordered moving list per row. If several ordered lists are required to be initial segments of the same list, they must be compatible. The following details can also be inserted where a reader might worry about the order of quantifiers.

## Moving sets and uniformity, 5647–5718 and 5786–5824

Use the original infinite product of the block laws, and write \(P_h f=\mathbb E(f\mid H_h)\). Only the bits designated throughout the history are assumed jointly independent and fair. The extra data in a block may be correlated with its designated bits. Every use of independence from a whole prefix involves bits in strictly later blocks.

The supremum defining \(M\) bounds the information for every fixed prefix and every moving set of bounded size, with no common bound on that size across candidates. Choose \(r,S\) within \(\eta\) of the supremum. Adjoining a prescribed moving list to \(S\), removing repetitions and putting that list first preserves this inequality. Pass to a large set on which the new size \(s\) is constant. The enlarged palette has \(N=2^s|\mathcal C|\) entries, allowing unused entries. For \(h\ge r\) fixed and \(T\) moving and disjoint from \(S\), the difference
\[
 I(c_j;H_h,X_{S_j\cup T_j})-I(c_j;H_h,X_{S_j})
\]
has ultralimit at most \(\eta\). This proves (M1) even if the prescribed list is long.

For a nonempty such \(T\), conditional on \(H_h,X_{S_j}\), the prior sign \(\chi_{T_j}\) is fair on a large set of indices. Data processing and the binary relative entropy bound give
\[
 \lim_j\sum_d \|P_h(\mathbf1_{\{d_j=d\}}\chi_{T_j})\|_1
 \le \sqrt{2\eta}.
\]
Here the sum is the expected absolute posterior mean given \(H_h,d_j\), so Cauchy–Schwarz is applied once to that conditional mean. The finite rank of \(P_h\) turns weak ultraconvergence into norm convergence. Then \(P_h f\to f\) in \(L^2\) as \(h\to\infty\) in the ordinary sense, giving (M2).

The following slightly stronger form of (M3) makes both subsequent uniformity arguments immediate. For every finite set \(\mathscr F\) of distinct equivalence classes of moving sets, allowing the empty class,
\[
       \sum_{T\in\mathscr F}\sum_d\|f_{T,d}\|_2^2\le 1.
\]
Indeed, with \(h\) fixed, all these sets lie after \(h\) and are pairwise distinct on a common large set of indices. Conditional on each positive-mass atom of \(H_h\), the characters are orthonormal. Bessel applied to each color indicator, followed by summation over colors and integration, gives the bound for the projected coefficients at index \(j\). Take the ultralimit in \(j\), then the ordinary limit in \(h\).

Consequently at most \(N/\gamma^2\) classes have \(\sum_d\|f_{T,d}\|_2>\gamma\). Outside this finite family,
\[
 \sum_d\|f_{T,d}-P_h f_{T,d}\|_1\le2\gamma,\qquad
 \sum_d\mathbb E A_{\mathbf k,d}|f_{T,d}|\le K\gamma
\]
for all \(h\) and all nonnegative multipliers bounded by \(K\). The first sum therefore tends uniformly to zero as \(h\) increases. In the second estimate suppose the multipliers have iterated weak limits \(A_d\). On any fixed subclass of the \(T\)'s, the supremum of the second sum commutes with the iterated ultralimit. Take the maximum over the finite exceptional family, include zero, and let \(\gamma\downarrow0\). This proof does not require countable completeness of the ultrafilter or a diagonal choice over all moving sets.

For (M7) maximize the displayed upper bound at 5798–5800 for each last index separately, after fixing \(n,a\). A missing nonempty test contributes zero. Stabilize the cardinality and order the positions by block and by index inside the block. For each of the at most \(L\) entries, either a fixed position occurs on a large set or the entry escapes every fixed prefix, since each prefix is finite. Thus \(U_m=B\cup T_m\) in the ultrafilter. The conditional projection converges in norm to \(P_a(\chi_B f_{T,d})\). If \(B\ne\varnothing\), subtract \(\chi_B P_a f_{T,d}\) before projecting, since \(P_a\chi_B=0\). The first uniform bound applies even if \(B,T\) depend on \(n,a\). With \(B=\varnothing\), enlarge the possible moving classes to all nonempty ones disjoint from \(S\), and apply the second uniform bound with \(K=1/\rho\) fixed. The weak limits \(r_d\) are at most one, so (M2) gives exactly \(\sqrt{2\eta}\). In particular there is no palette factor in front of this term.

## Variable tests at a gap, 5752–5784 and 6083–6098

The following is a version of (M5) suitable for direct use in the many-column argument.

> Fix all earlier parameters. Let \(B_t\) be \(H_t\)-measurable, bounded by \(K\), with weak ultralimit zero. Collect the later indices into a tuple \(\mathbf z\) with its fixed iterated ultrafilter. Let \(F_{\mathbf z}\) have uniformly bounded \(L^2\) norm, with the same function used for every \(t\) once \(\mathbf z\) is fixed. For each fixed \(t\), let \(a(\mathbf z)\ge t\) on a large set. Then
> \[
> \lim_t\lim_{\mathbf z}\sup_G
>       |\mathbb E B_t F_{\mathbf z}G|=0,
> \]
> where \(G\) ranges over functions of blocks strictly after \(a(\mathbf z)\) bounded by one. The choice of \(G\) may depend on all the indices.
>
> Otherwise fix a positive lower bound with slack, and choose arbitrarily many indices \(t_1,\ldots,t_m\) with this lower bound in the inner limit and \(|\mathbb E B_{t_i}B_{t_j}|<1/m\) for \(i\ne j\). Weak convergence permits each finite step. Intersect the finitely many large sets of later tuples to obtain one common \(\mathbf z\) with \(a(\mathbf z)\ge\max_i t_i\) retaining the lower bound. Choose tests \(G_i\) with the signs giving positive expectations. Independence across the cut yields
> \[
> \left\|m^{-1}\sum_i B_{t_i}G_i\right\|_2^2\le(K^2+1)/m.
> \]
> Pairing this average with the common \(F_{\mathbf z}\) contradicts the lower bound for large \(m\).

In (M5) use \(F_{\mathbf z}=\mathbf1_{\{d_m=d\}}\). In the replacement at 6083–6098 fix \(d,j\), take \(t=n_\ell\) for \(\ell<j\) in descending order, and use the cut \(a_{j-1}\). All other surviving factors, including functions of the entire history, enter the common \(F_{\mathbf z}\). When \(\ell=1\) first replace the inverse power of \(p_{n_1,d}\) by the inverse power of \(p_d\), at vanishing \(L^1\) cost since \(\rho\) is fixed. For a granted factor or the anchor, center by subtracting \(P_tq_d\), then replace \(P_tq_d\) by \(q_d\) in \(L^1\). For a denied factor subtract one. These centered factors are prefix measurable and weakly null. All multipliers are uniformly bounded once \(b,s,\rho\) have been fixed.

## Weights, normalization and entropy, 5720–5855 and 6019–6201

The clipped inverse powers converge strongly in \(L^2\) because \(P_nq_d\to q_d\) and \(\rho>0\) is fixed. Multiplication by the bounded color indicators therefore gives the asserted weak limits against fixed tests. In (M4) only the indicator for \(d_n\) survives before taking the absolute value. The resulting limiting loss is \(\mathbb E\sum_d q_d(1-r_d)\le N\rho\). In (M6) the substituted weight lies in \([0,1]\), so its mass loss bounds every second-interval test. With \(Z=\mathbb EW\), (M8) gives in the limit \(\mathbb EW^2\le N\). Conditional on the retained designated signs, the matching event has probability \(2^{-s}\). Conditional Jensen thus gives \(\mathbb E_\lambda D^2\le 2^{-s}\mathbb EW^2/Z^2\). The slack \(N\rho<1/10\) suffices for \(2|\mathcal C|\) at finite indices.

For many columns write \(\alpha=N\rho\). Reverse weak substitution against a fixed history test gives \(W_{j,d}\) iterated weak limit \(q_dr_d^{g_j}\). At the cut \(a_j\), for \(j<b\), the later factors multiply \(W_{j,d}\) in the inner limit by \(P_{a_j}(q_d^{g_b-g_j})/p_{n_1,d}^{g_b-g_j}\). Let the cut increase before the earlier indices. Only \(d_{n_1}\) can contribute at each history, so the limiting \(L^1\) error in (N1) is
\[
 \mathbb E\sum_d q_dr_d^{g_j}(1-r_d^{g_b-g_j})\le\alpha .
\]
For \(j=b\) the error is zero. At the left cut of interval \(j\ge2\) the gap argument above leaves the weight at 6100–6108. It lies in \([0,1]\) because \(\sum_c q_{(c,u)}=2^{-s}\) almost surely, which follows by testing against every fixed prefix. Its mass loss is at most \(\alpha\) in the limit. The combined unnormalized interval \(L^1\) error is at most \(2\alpha\), and the normalized total variation error is at most \(3\alpha/[2(1-\alpha)]\) in the limit.

For (N2) first divide the tests into finitely many classes by their last occupied interval \(j\). Maxima over these classes commute with iterated limits. Apply (N1), which permits every bounded test through \(a_j\). Independence gives zero for the reduced test against \(W_j\) if a character uses a bit after \(n_j\), or if \(j\) is denied. In the granted case \(W_{j-1,d}/p_{n_1,d}\) is a bounded nonnegative prefix multiplier with iterated weak limit \(r_d^{g_j}\). Apply the uniform (M7) argument above at \(a_{j-1}\). After normalization the limiting bound is
\[
 \sup_U \mathbb E_{\nu_J}
 \left|\mathbb E_{\nu_J}(\chi_U\mid H)\right|
 \ \le\ \frac{\alpha+\sqrt{2\eta}}{1-\alpha}
\]
with an iterated limit understood on the left. For each fixed \(U\), choosing the sign of the conditional expectation as the test \(A(H)\) gives precisely the average absolute conditional moment. The supremum over \(U\) stays outside that average.

In (N3) the signed matching event has probability \(2^{-s(b-1)}\) even conditional on \(H,R\). The deleted coordinates are designated bits in later blocks. They are jointly independent of \(H\) and the reduced tail under the original law. Relative entropy decreases upon projection from the weighted history relative to the original history conditioned on this event. This gives exactly the negative term in (N3). The logarithm of the weight supplies the denied factors and the remaining cost is controlled by
\(\sum_d q_dr_d^g\log(1/p_d)\le\sum_d q_d\log(1/q_d)\le\log N\),
using zero for zero masses. Taking \(\rho\) sufficiently small after \(N\) is known leaves strict slack below \(D_0=(b-1)\log|\mathcal C|+1\). This order prevents circular dependence of \(L\) on the number of selected bits.

## Simultaneous couplings, 5859–5917 and 6203–6275

For the common first marginal, \(\nu_J\ge z\mu_J\) as measures on whole histories. Consequently the variation change is at most \(1-z\), and the averages of the nonnegative conditional entropy and absolute conditional moments increase by a factor at most \(1/z\). Conditional kernels need only be chosen where \(p_*>0\).

For fixed weights in the minimax argument, the heaviest \(L\) coordinates are chosen before observing \(H\). Walsh inversion on this fixed set and (N4) give expected conditional variation at most \(2^L\theta\). A bound on the expected supremum over coordinate sets is unnecessary. After the maximal coupling of these coordinates, condition each next actual bit on \(H\) and its own actual past, using a fresh fair ideal marginal given the joint past. With \(u_i\) the corresponding conditional probability of one, entropy gives \(2\sum_i\mathbb E(u_i-1/2)^2\le2D_0\). The remaining weights have squared sum at most \(1/L\), so their contribution is at most \(\sqrt{D_0/L}\). The conditional couplings form a finite product of compact convex transportation polytopes with fixed marginals at each \(H\). The weighted cost is bilinear, so finite minimax yields the simultaneous coordinate bounds. The same proof with no conditioning and entropy bounded by \(\log B\) proves (M9).

Draw the common first history and couple its signs jointly to the ideal first signs. Draw an independent ideal tail. Its conditional law given \(H\) is the required one for every pattern, so the separate couplings can be disintegrated over these same data. Complete each history by its conditional law given \(H,R\). A signed copy has the same error event as its actual first representative in this construction. The union bound for the remaining coordinates is over patterns at a fixed position.

For explicit slack take \(0<\epsilon<1\), \(t=2^{b-1}\), and the maximum \(D_0\) over the finite rows. Choose \(L\ge L_0\) with \(t\sqrt{D_0/L}<\epsilon/8\), then \(\theta\) with \(t2^L\theta<\epsilon/8\). Choose \(\gamma\) with \(t\gamma<1/4\) and \((t+1)\gamma<\epsilon/4\). Choose \(\sqrt{2\eta}<\theta/8\). Select the moving sets, then choose each \(\rho\) to obtain interval variation below \(\gamma\), conditional moments below \(\theta/2\), and entropy below \(D_0\), all with slack. Intersect finitely many large sets for all patterns and rows, including the cut and lower-bound requirements. At finite indices \(1-z\le t\gamma\). After trimming, the first-only moment errors are at most \(2(t+1)\gamma\), mixed and tail moment errors at most \(\theta\), and the required coupling and interval estimates follow. Empty tails need no minimax argument.

## Transfer and forcing interface

At 5919–5965 the dyadic approximation can round each conditional distribution on its positive support with a common sufficiently large power-of-two denominator. For any finite experiment involving resampled rows use one auxiliary seed per distinct row realization, sharing it wherever the row is shared. A telescoping bound by the sum of the variation errors for these seeds proves convergence for the whole experiment. The requests at \(i\) for a fixed state are independent of row \(i\)'s error coupling. Maximizing over the finite state family after charging those errors is legitimate. This only gives additive error. The direct use of (P1) needs no dyadic rounding.

The following invariant explains the fixed palette at 7613–7667. Let \(K_{i,j}\) be the finite set of newly frozen outside positions of label \(i\) in trial pass \(j\). Before retaining any paths, every old slot at each mask has descendants indexed by
\[
                  \prod_{j\le n}\{-1,1\}^{K_{i,j}} .
\]
Empty factors are allowed. The fair coordinate exists as dummy data even at the one mask where its physical value was prescribed. Keep the center slots fixed. A trial pass operates on the entire finite diagram before any path is sampled. Thus the sets \(K_{i,j}\), all exceptional masks and the records on all descendants are fixed. Each original occurrence at the outside label uses one old slot and its path, and the relevant center slots are fixed by the occurrence. The reading at pass \(n\) is a function of that label's path through \(n\). There is one component per original occurrence, independent of the size of the descendant tree.

Evaluate the vectors for every mask on the same formal path and concatenate. This produces a fixed palette per label and common selections for every mask of that label. Use a deterministic row with all grants for center readings. The finite retained path law at each outside mask may be chosen separately. Each grant forces the full color equality on the support. The distinct line triples required at 7447–7451 are supplied for the indexed family at 6855–6869. Independent fallback signs are used per later interval, and the selected first sources and unselected positions supply the independent reduced signs in (P1).

At 7683–7696 a physical position can be exceptional at its own prescribed mask and, for a copy, at a singleton grant mask. The fair source for a copy is the latent seed at the representative. Its representative's physical exclusion therefore creates no third exception. At 7699–7715 center words are padded before returning to the full diagram. At 7725–7736 the same new kernel multiplies the joint old law at every old slot of a fixed mask. No old slot is conditioned on a successful later choice, and the ideal sources have the same product law conditional on every fallback pattern. Consequently earlier coordinate errors do not accumulate across batches.

Finally, the selected mask may depend on the simulation data. The domination by \(2\nu_b\) at 6681–6705 holds conditional on those data. Apply it first to the error indicator, then average at a fixed original mask tuple and fixed cube input, where the request has the required outside-label dependence. This gives \(2(6/L+2\delta)\) per label and state with \(L\) here the private cube size. There is no union over masks, batches or physical row lengths. The separate fixed-position interpretation of (N0) is sufficient throughout.
