# Audit of the probabilistic and Fourier estimates in the K2 manuscript

I checked lines 4057–4987 of *run_coding_K2.tex* (SHA-256 644E6132C030AABC6A2B209CED9B10CF7D7B3CC888328106AA0C29A9F05AB609), then traced the use of these estimates in (L), lines 5134–5247, and the stated template hypotheses. This review uses the finite model in the manuscript. All logarithms below are natural except for the explicitly indicated base two.

**Verdict.** The displayed theorem bounds and their constants pass under the stated finite product assumptions. The phrase “an exchangeable line” at 4941 understates the hypotheses of the intermediate claim. Read literally as sufficient, exchangeability is false here. The applications supply the missing hypotheses. I recommend the replacement below. No change of constants, order of choices, or conclusion of (L) is needed. This review does not certify the separate heavy estimate, the construction of admissible states, or the forcing argument.

## Exact repair for the grid argument

Replace the introduction to (3) at 4939–4945 by the following text.

> Conditional on fixed auxiliary data, take independent copies \(R^1,\ldots,R^s\) of a finite fair row. Each copy gives a message \(Y_j=m(R^j)\) in the same alphabet of size at most \(L\). A common test \(T\) is selected from these messages and the fixed data. For every fixed selection it is a centered polynomial as in the theorem. Then
> \[
> \left|\mathbb E\left[\frac1s\sum_j T(R^j)\right]\right|
> \le 2A\sqrt{\frac{\log(2V_r(L))}{s}}.
> \]
> When the selection is invariant under permutations of the copies, the same bound applies to \(|\mathbb E T(R^1)|\). These expectations still average over the messages. Indeed, conditional on the messages each character on copy \(j\) has mean \(g_\chi(Y_j)\). Thus the absolute conditional mean of the average is at most \(A\max_\chi|\sum_jg_\chi(Y_j)|/s\). Apply the exponential series estimate to the latter quantity and use permutation invariance for the last assertion.

For a counterexample to exchangeability alone, take \(s\) identical copies of a single fair sign \(X\) and let each message reveal that sign. Select \(T(x)=Xx/2\), using the common message. Every fixed test is centered with degree one, coefficient norm \(1/2\), and range in \([-1/2,1/2]\). The observed average is \(1/2\) for every \(s\), while the right hand side with \(L=2,A=1\) goes to zero. With independent copies but a distinguished first message selecting the sign, the same example breaks the *first-copy* assertion alone. Neither failure applies at 4591–4607 or 4804–4812.

Two further wording edits would eliminate ambiguity. At 4099 specify “finite independent fair binary rows,” as at 4307, and at 4311 specify “Player \(i\) observes \((R_{-i},(b_M)_{M\ni i})\).” For the free-row argument at 4591 take all background uniform signs in advance, independently of the row samples, even at the indices that will be overwritten. Condition on this entire independent array. Conditioning on an array labeled by *which* signs were left uniform could reveal information about the private row.

## Grid energy and concentration, lines 4064–4168 and 4905–4955

* The even-moment expansion of a linear sign sum is bounded by the sum over pairings. For a crossing quadratic sum \(\sum_{a,b}c_{ab}X_aY_b\) the first linear estimate gives \(\sqrt p\) times the \(L^p\) norm of the Euclidean length of the vector \((\sum_b c_{ab}Y_b)_a\). Minkowski in \(L^{p/2}\) and the second linear estimate bound the result by \(p\|c\|_2\). A random partition retains each quadratic monomial with probability \(1/2\). Hence \(\sqrt p+2p\le3p\) works for unit coefficient norm.
* The least even \(p\ge\max(2,\log(1/u))\) satisfies \(p\le2+\log(1/u)\) and \(u^{-1/p}\le e\). Squaring the resulting bound \(6e(1+\log(1/u))\) on a message atom and applying Jensen to the atom masses, padded by zeros, gives \(36e^2(1+\log L)^2\). The second derivative of \(u(1-\log u)^2\) is \(2\log u/u\le0\).
* For a centered \(g\) bounded by one, \(v=\mathbb E g^2\), the terms of order at least two in the exponential series have expectation at most \(vt^2(e-2)\le vt^2\) for \(0<t\le1\). Independence and convexity in \(v\in[0,1]\) give the two bounds in 4149–4151. The shifted cosh sum has expectation at most \(2+2V(e^{st^2}-1)\le2Ve^{st^2}\). Jensen followed by \(t=\sqrt{\log(2V)/s}\), with the trivial bound one if \(t>1\), gives \(2\sqrt{\log(2V)/s}\) for the expected maximum absolute empirical mean. Three coefficients of size \(1/4\) give \(3/2\) in 4118. A zero test costs nothing. The grid union is legal by \(\ell s^k\le h\), and the maximizing witness at each tuple is contained in this same union. This verifies the direction of the max–min comparison.
* For degree \(r\), the displayed binomial coefficient ratio at 4914–4916 is correct. The induction gives \((p-1)^{r/2}\) for the \(L^2\) to \(L^p\) estimate. An explicit admissible constant in (2) is
  \[
  C_r=e^2\sum_{j=0}^r\binom rj 2^{r-j}j!.
  \]
  Indeed for the mass \(u\) of the encountered message let \(W=(\log(1/u)-\log L)_+\). Then \(\Pr(W>t)\le e^{-t}\), \(\mathbb EW^j\le j!\), and \(2+\log(1/u)\le(1+\log L)(2+W)\).
* For \(h\ge1,\ t=s^{k-1}\log D\), we have \(\log(2C_r(1+ht)^r)\le\log(2C_r(1+t)^r)+r\log h\). Since \(\log h\le h^2\) this gives the asserted \(h\gamma_s\). In the two-bit case use coefficient norm \(3/4\) and \(C_2=36e^2\) from the original lemma, explaining \(72e^2\) and the additive \(2\). For the address grid \(D=\sum_{j\le L}\binom mj\) is polynomially bounded for the fixed truncation level \(L\), since \(m=O_{k,L,\alpha}(s^k)\). The binary grid uses \(D=4\). Both give \(\gamma_s\to0\).

## Energy of a sum with at most \(k\) readers per sign, lines 4170–4303

The mixed term in the thinned fourth moment costs \(6p\sqrt{a_1a_pb_1b_p}\). The two spare terms on the right are \(p a_1 b_p+b_1 a_p\), whose sum dominates it for \(6p\le2\sqrt p\). This includes the endpoint \(p=1/9\).

For each nonempty support at most \(k\) readers can contribute, since each must read any one chosen coordinate of the support. Largest-coefficient assignment therefore gives squared coefficient mass at most \(k^2\) per owner. The random coordinate allocation exists since \(kp\le1/9\). Within each reader's set its inclusion events are independent Bernoulli \(p\). Jointly with the fair signs this is exactly the thinned polynomial in the lemma. Allocation events for different readers need no mutual independence here. We obtain
\[
\mathbb E_B\sum_i e_i=V_p,\quad
\mathbb E_B\sum_i\|h_i\|_4^4\le k^2V_p,\quad
\mathbb E_B\sum_i\|G_i\|_2^2\le kV_p.
\]

For a fixed allocation each \(w_i\) is a nonnegative normalized density, as \(h_i\) is centered, and the blocks are disjoint. In the linear perturbation,
\[
\mathbb E[F u_i]
=\frac{-2\eta e_i+\eta^2\langle G_i,h_i^2\rangle}{1+\eta^2 e_i}
\le -\eta e_i+\eta^2\|G_i\|_2\|h_i\|_4^2
\]
uses \(\eta^2e_i\le1\). Cauchy–Schwarz on readers and allocations gives the term \(\eta^2 k^{3/2}V_p\). The centered square satisfies \(\|h_i^2-e_i\|_2^2\le\|h_i\|_4^4\), giving \(8\eta^2+2\eta^4 k^2\le10\eta^2\) after averaging and factoring out \(V_p\).

Projection of the product density onto the signs of a reader factors because the blocks are disjoint. For \(\lambda=\sum_i\|u_{i,a}\|_2^2\le1\), orthogonality gives an interaction remainder of squared norm \(\prod_i(1+\|u_{i,a}\|_2^2)-1-\lambda\le(e-2)\lambda^2\). For \(\lambda>1\), positivity and normalization give the \(L^1\) bound \(2+\sqrt\lambda\le3\lambda\). Each projected nonconstant coefficient survives at most \(k\) times. Thus the interaction cost is at most \(30k\eta^2V_p\). Finally
\[
\eta(k^{3/2}+30k)\le31/128<1/2,\qquad
2/\eta=256k^{3/2}.
\]
The product expansion on at most \(a\) states has bit degree at most \(am\). For \(p=1/(9k)\), every such nonconstant coefficient has weight at least \((9k)^{-am}\). This proves the corollary with the stated exponent.

## Overlapping groups and the common cutoff, lines 4305–4509 and 4690–4768

The following checks count groups by index, so coincident memberships cause no identifications.

1. A restored state can alter at most \(k\) tests, each by at most one. After truncation at \(L=\lceil2k/\epsilon\rceil\) every removed list pays its own restoration from \((\epsilon/2)|A_M|\). A disjoint interval average bounds the cost of ignored events by \(k2^kP/a\) in the address case and \(B2^kP/a\) in the binary case. The event is included in this cost only when the group actually has a requirement. Activity itself must be computed using the original truncated conditional probabilities, even on ignored tuples.
2. A minimal set \(S\) with \(d_{M,S}\ge\theta\) works outside the gap. Each activation ignores all free rows jointly. On a line varying fixed \(i\), \(d_{M,S\setminus\{i\}}\) is the line average of \(d_{M,S}\). The line is empty if this average exceeds \(\rho\), and otherwise Markov gives density at most \(\zeta=\rho/\theta\). Also \(\Pr(C_{M,S})\le\Pr(E_M)/\theta\), giving \(\mathbb E Q'\le2^kP/\theta\).
3. For \(d\ge m\), the encoded state uses at most \(2^kLs^k\lceil d/m\rceil\le2^{k+1}Ls^kd/m\le\alpha d\) addresses. A required set on any actual tuple fits in one index's block list. Each active prescription fits because its grid has at most \(s^k\) points. Changing at most \(Q\) groups gives \(g\le \min F+kQ\) from the encoded minimum. From \(\mathbb E\bar F=0\) and \(\mathbb E g>0\) we get the gap \(kP\). The binary penalized minimum is at most \(\min F+B\sum_M\mathbf1_{E_M}\), giving the analogous \(BP\).
4. At fixed \(R\) each independent encoding sign has at most \(k\) readers. The coefficient estimate therefore gives \(256k^{5/2}(9k)^{mK}P\) in 4444. A binary term has at most \((2^k)^{|J|}\) decorations. Summing over all gives \(2^{kK}256k^{3/2}(9k)^K BP\) in 4750. On one actual tuple only the selected decoration can contribute. In particular the **per-player** pointwise Parseval estimate has no extra decoration multiplicity.
5. At any retained \(z\) there are at most \(2^K\) eligible subfamilies. The number of relevant \(z\)'s is bounded by \(3^kQ'\), or by \(3^kn_i\) at player \(i\). On the product of three-element chains the inverse of the upper-sum operator is a product of first differences. Thus the coefficients are as in 4476–4477. A bulk difference of expectations is at most one in absolute value. Each \(w\) occurs in at most \(3^k\) inversions, giving \(9^kn_i\). Alternatively a fixed pattern costs at most \(2^{mK}\) times the mean square, giving \(C_K\sqrt{n_i}\), \(C_K=(3^k2^{K+mK})^{1/2}\). Use \(m=1\) for the binary bound.
6. Write \(H=k2^k/\theta\) to avoid conflict with the binary penalty \(B\). No error arises at \(n_i\le K_u\). The error in the middle interval is bounded in expectation by \((1+9^k)HP/a\) for some global \(u\). The error above \(K_{u+1}\) is at most \((1+C_{K_u})HP/\sqrt{K_{u+1}}\). Each can be made at most \(\epsilon P/16\) in the address case and \(\epsilon P/10\) in the binary case. The counts in the latter include all active decorations, even those not chosen.

## Fixed and free rows, lines 4511–4649, 4770–4831 and 4957–4986

**Fixed rows.** Hold the selected signs and all original activity flags fixed throughout a difference. Each player's degree-\(r\) monomial omits at least one of its \(r+1\) flip classes. Differencing in that player's row kills it, even with arbitrary dependence on the other rows. Projection in the encoding signs is linear. This proves (5), allowing also the empty fixed set. Random class assignments must be independent of the data and shared among terms with the same \(z\), as prescribed.

At a nonzero corner choose one row with nonempty flips. Its independent bit flips have \(|\lambda|\le r/(r+2)\). At \(|\lambda|\le1/2\), the fourth-moment comparison holds since \(6\lambda^2\le2\) and \(\lambda^4\le1\). By duality and the stated interpolation, for an indicator of line density \(v\),
\[
\|T_\lambda a\|_2^2
\le (v^{3/2})^\beta v^{1-\beta}
\le\zeta^{\beta/2}v,\qquad
\beta=\min(1,\log_2((r+2)/r)).
\]
This follows coefficientwise from \(|\lambda|\le2^{-\beta}\) and Hölder, including the constant coefficient. Remaining row operators commute and contract on \(L^2\). Self-adjointness moves them to the event indicator, giving \(\zeta^{\beta/4}\Pr(E_J)^{1/2}\) after taking the norm. The event may include the choice of decorations, since it remains a subset of the sparse activation for the selected fixed row.

To remove the dependence on the prescribed signs, bound the absolute term by its sum over all patterns. For \(N=2^{m|J|}\) patterns, the sum of the \(L^2\) norms is at most \(N(\mathbb E_{R,x}F_J^2)^{1/2}\). The full factor \(N\) is allowed in (7). Cauchy–Schwarz over \(J\) then gives (7) and the binary (3), with \(\sum_J\Pr(E_J)\le 3^k2^K2^kP/\theta\). The corner factor is \(8^k\) for two-bit tests and \(2^{(r+1)k}\) in general.

**Free rows.** The inverse sum must be formed before taking absolute values. At fixed \(z,w,i\) with \(z_i=2\), any index counted in \(r_z\) or \(r_w\) has \(i\) free. These counts and the identities of all qualifying indices are independent of every copy of row \(i\). With the background signs fixed in advance, each copy supplies at most \(r_w s^{k-1}\) alphabet entries, and the selected common prescriptions are invariant under permuting the copies. The first-copy estimate above applies to the modified score. The unmodified score has conditional expectation zero. There is no dependence on \(K\) in this bound, because one uses \(r_w\gamma_s\) and sums \(\sum_{w\ne0}r_w\le3^kQ'\). At most \(3^k\) subvectors \(z\), \(k\) players and \(8^k\) corners per \(w\) give exactly \(k8^k9^k\gamma_s2^kP/\theta\).

For binary choices a genuine extra step is needed. An active \(S\) cannot strictly contain another active \(S'\). For incomparable sets, choose \(i\in S\setminus S'\). Conditioning on the other rows gives \(\Pr(C_{M,S}\cap C_{M,S'})\le\zeta\Pr(C_{M,S'})\). Therefore at most \(4^k\zeta P/\theta\) groups in expectation have multiple active indices. At the free-row bulk term use the first *qualifying* active index. This changes only such groups, and for one group at most \(3^k\) different \(w\)'s can be affected, since they are all supported on this same group. With the same subvector, player and corner counts this yields (4). The modified rule restores independence of the choice of indices from the free row. Applying the free-row estimate before this modification would be unjustified.

Every ordered pair of grid points has the required resampling law for a fixed subset \(U\subseteq M\), including \(U=\varnothing\). Dropping the activation restrictions before taking probabilities, there are at most \(2^ks^{2k}\) pairs counted across the decorated grids at one group. The conflict charge is at most \(B2^ks^{2k}D\). This accounts also for prohibiting both alternatives at the actual tuple.

The order of parameters closes. For each upper endpoint choose \(s\) for the free-row term, then \(m\) if needed, then the full finite cutoff list. Choose \(\rho>0\) small enough to control the fixed-row term for *every* cutoff, and also the replacement error in the binary case. Repeat using \(\rho\) as the next upper endpoint. The final lower bound on \(d\), or upper bound \(C\) on the conflict coefficient, is the maximum over finitely many intervals. The pigeonhole choices of interval and cutoff are global decisions for the instance. Address errors total \(4\epsilon P/8\) before paying for large lists. Binary errors total \(5\epsilon P/5\) in addition to \(CD\).

## Candidate colors and applicability to (L)

At 4833–4868, conditioning first on candidate colors preserves the independent row law. For the expectation of the conflict term instead hold both row tuples and all *other* candidate colors fixed. The two colors of the group are independent of both forbidden sets, so the product bound at 4863 holds even when the resampling set is empty. This gives \(2p\) and \(2^k\lambda p\) as stated.

In the menu application use the binary theorem directly. The palettes can depend on the private rows, so independent random tapes, rather than the realized menu contents, must be fixed in the initial conditioning. For clarity insert after 5149 the following text.

> All auxiliary conditioning here fixes external parameters and random tapes independent of the enlarged private rows. Realized flag tables, menu entries, open probes and the classification of resources remain functions of the rows. They are not conditioned on in the binary estimate. The same tapes are used on both tuples in its resampling term, with independent tapes for alternatives zero and one.

For fixed gates, a matched pair gives a fresh private endpoint factor, and a list product still contributes only one private factor at a participating label. The endpoints of every observed resource exclude the observer. At a closed label all its own flags stay basal. Thus the recorded template, for fixed selectors and other rows, tests signed private characters of degree at most two. The product has degree at most four and is nonconstant if the first sources differ or, in a shared family, the multipliers are distinct. These conditions are stated at 5003–5011, 6514–6528, 6733–6747, 6810–6823, 6855–6869 and 7072–7088. The three nonconstant terms have coefficient norm at most \(3/4\). Zero tests at open labels give a common range \([-1/4,3/4]\). Hence \(r=4,A=1\) works. The number of observers of a selector is bounded by \(k\), even for repeated reader sets. No observer sees the light/heavy classification through an extra bit.

The forbidden sets of entries must be determined without either candidate tape at that bucket. This is why open preprocessing must use no closed menu seeds. With \(\ell_B\ge\gamma p d\) and \(\ell_B\ge6L\), at least \(\ell_B/2-L\ge\ell_B/3\) denied entries remain. Thus a specified menu hits \(D_B\) with probability at most \(J|D_B|/d\), \(J=3L/(\gamma p)\). Independence of the two tapes after fixing both row tuples gives the product bound, without requiring their classification of light buckets to agree. Since \(\sum_B|D_B|\le2d\) and \(|D_B|\le\rho d\),
\[
\mathbb EP\le4J,\qquad
\mathbb ED\le2^{k+1}J^2\rho .
\]
The pointwise charge \(L\) per forbidden menu is sufficient because each promotion affects only its own label's probe. Choosing \(\epsilon\) and then \(\rho\) proves (L) with the displayed constants. Later actions depending on the selectors need the separate uniform-in-selector estimate (H). Nothing in the Fourier bound justifies interchanging that supremum and expectation.

