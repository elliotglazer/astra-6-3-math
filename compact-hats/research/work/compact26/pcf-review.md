# Freeness at a singular strong limit

**Recommendation for the hats paper.** The freeness lemma in [the draft](../../outputs/Strong-compactness-and-hats.tex) holds as stated. The shortest published route is Shelah's [Conclusion II.5.7, p. 94](https://shelah.logic.at/files/94577/355.pdf#page=33) followed by his [Remark 1.2(2), p. 98](https://www.impan.pl/shop/en/publication/transaction/download/product/88908#page=4) in *Reflection implies the SCH*. The proof in Section 1 below is self-contained in ZFC and works verbatim inside each elementary target. Section 2 details the published route. Section 3 records the issue with the draft's citation to Claim II.1.5A and the scope of the author's corrections.

## 1. A direct proof

Let \(\lambda\) be a singular strong limit, let \(\theta=\operatorname{cf}(\lambda)>\omega\), and suppose \(\lambda<\delta=\operatorname{cf}(\delta)<2^\lambda\). We construct \(\delta\) many \(\theta\)-element subsets of \(\lambda\) such that every subfamily indexed by at most \(\lambda\) ordinals has a transversal. The second half of the proof is a special case of Shelah's construction of free sequences in [*Cardinal Arithmetic*, Chapter II, §§1.3–1.5B](https://shelah.logic.at/files/94577/355.pdf#page=9).

### A product with strict upper bounds

There are infinite regular cardinals \(r_i<\lambda\) for \(i<\theta\) and an ultrafilter \(U\) on \(\theta\) such that every \(H\subseteq P=\prod_{i<\theta}r_i\) of size at most \(\delta\) has a strict upper bound modulo \(U\). Thus some \(g\in P\) satisfies
\[
                    \{i:f(i)<g(i)\}\in U \quad(f\in H).
\]
Write \(f<_U g\) for this comparison.

Suppose otherwise. Fix any such sequence of factors. For each ultrafilter \(U\) choose a family \(H_U\) of size at most \(\delta\) with no strict upper bound modulo \(U\). Take their union and close under finite pointwise maxima, obtaining a family \(F\) of size at most \(\delta\), since \(2^{2^\theta}<\lambda\). Then \(F\) is cofinal under pointwise \(\le\). Indeed, if \(g\in P\) lay below no member, the sets \(\{i:f(i)<g(i)\}\) for \(f\in F\) would have the finite intersection property. Extending them to an ultrafilter \(U\) would give a strict upper bound for \(H_U\). Consequently every product of the indicated kind has a pointwise cofinal family of size at most \(\delta\).

Choose increasing ordinals \(\lambda_i<\lambda\) cofinal in \(\lambda\). For an array \(Y=\langle Y_i:i<\theta\rangle\), with \(Y_i\subseteq\mathcal P(\lambda_i)\), say that \(Y\) captures \(b\subseteq\lambda\) if \(b\cap\lambda_i\in Y_i\) for every \(i\). Begin with \(Y_i=\mathcal P(\lambda_i)\). Each entry has size less than \(\lambda\).

Given an array, for each infinite \(Y_i\) put \(r_i=\operatorname{cf}(|Y_i|)\) and write \(Y_i\) as the union of an increasing sequence \(\langle Y_i^\xi:\xi<r_i\rangle\) of sets of strictly smaller cardinality. For finite \(Y_i\) put \(r_i=\omega\) and \(Y_i^\xi=Y_i\) for every \(\xi<\omega\). Take a pointwise cofinal \(F\subseteq\prod_i r_i\) of size at most \(\delta\). Use as children the arrays
\[
                   Y^f=\langle Y_i^{f(i)}:i<\theta\rangle
                   \qquad(f\in F).
\]
Each \(b\) captured by \(Y\) is captured by some child. Just dominate a function choosing a suitable index at each coordinate.

Iterate through all finite levels. There are at most \(\delta\) arrays altogether. For any \(b\subseteq\lambda\) choose a path of arrays \(Y^n\) capturing \(b\). At each fixed \(i\), the sizes \(|Y_i^n|\) decrease strictly while infinite, so become finite at some finite level. Since \(\operatorname{cf}(\theta)>\omega\), some pair \(n,k<\omega\) satisfies \(|Y_i^n|\le k\) for unboundedly many \(i<\theta\). That array captures at most \(k\) subsets of \(\lambda\), since \(k+1\) distinct subsets have pairwise distinct restrictions at all sufficiently large indices. Every subset is therefore captured by one of at most \(\delta\) arrays, each capturing only finitely many subsets. This contradicts \(2^\lambda>\delta\) and proves the product assertion.

For the resulting product, \(\{i:r_i>\gamma\}\in U\) for every \(\gamma<\lambda\). Otherwise on a set \(B\in U\) all factors would be at most some infinite cardinal \(\gamma<\lambda\). The product restricted to \(B\) has size at most \(\gamma^\theta<\lambda\) by the strong limit hypothesis. Extend every such restriction by zero off \(B\). The resulting family has no strict upper bound modulo \(U\), since any candidate agrees on \(B\) with a member.

### Simultaneous comparisons on clubs

For each nonzero limit ordinal \(\beta<\delta\) of cofinality less than \(\lambda\), fix a club \(C_\beta\) in \(\beta\) of order type \(\operatorname{cf}(\beta)\) with first point zero. Recursively choose \(f_\alpha\in P\) strictly above all \(f_\xi\) for \(\xi<\alpha\) modulo \(U\). At the same step require it to be strictly above the following auxiliary functions modulo \(U\), one for each \(\beta\) such that \(\alpha\in C_\beta\).
\[
 g_{\beta,\alpha}(i)=
 \begin{cases}
 \sup\{ f_\xi(i)+1 : \xi\in C_\beta\cap\alpha\},
                         & r_i>\operatorname{cf}(\beta),\\
 0,                      & \text{otherwise}.
 \end{cases}
\]
Regularity of each \(r_i\) puts these functions in \(P\). At most \(\delta\) functions are involved at each step, so the product assertion applies. For each \(\alpha\in C_\beta\) this gives
\[
 G_{\beta,\alpha}=\{i:r_i>\operatorname{cf}(\beta),\
                         g_{\beta,\alpha}(i)<f_\alpha(i)\}\in U .
\]
For every \(i\in G_{\beta,\alpha}\), **all** \(\xi\in C_\beta\cap\alpha\) satisfy \(f_\xi(i)<f_\alpha(i)\). No completeness of \(U\) beyond finite intersections is required.

### Thinning and transversals

We prove by induction on the order type of \(w\subseteq\delta\), \(|w|\le\lambda\), that one can choose \(S_\alpha\in U\) for \(\alpha\in w\) so that
\[
    \alpha<\alpha'\text{ in }w,\quad i\in S_\alpha\cap S_{\alpha'}
        \quad\Longrightarrow\quad f_\alpha(i)<f_{\alpha'}(i).
\]
The empty case is immediate. If \(w\) has a last member \(\zeta\), take \(S_\zeta=\theta\) and intersect each earlier set given by induction with \(\{i:f_\alpha(i)<f_\zeta(i)\}\).

In the remaining case let \(\beta=\sup w\). Regularity of \(\delta\) gives \(\beta<\delta\), and \(\operatorname{cf}(\beta)\le\lambda\) implies \(\operatorname{cf}(\beta)<\lambda\) since \(\lambda\) is singular. Enumerate \(C_\beta\) increasingly and continuously as \(\langle c_\xi:\xi<\operatorname{cf}(\beta)\rangle\). Apply induction separately to each \(w\cap[c_\xi,c_{\xi+1})\). These pieces cover \(w\), and each is bounded in \(\beta\), hence has strictly smaller order type than \(w\). For each \(\alpha\) in this piece intersect its set given by induction with
\[
 G_{\beta,c_\xi}\cap G_{\beta,c_{\xi+1}}\cap
 \{i:f_{c_\xi}(i)\le f_\alpha(i)<f_{c_{\xi+1}}(i)\}.
\]
These intersections are in \(U\), allowing equality at the left endpoint. If \(\alpha,\alpha'\) belong to pieces \(\xi<\eta\), at every common retained coordinate we have
\[
 f_\alpha(i)<f_{c_{\xi+1}}(i)\le f_{c_\eta}(i)\le f_{\alpha'}(i).
\]
The middle comparison follows from \(G_{\beta,c_\eta}\) if the endpoints differ and is equality otherwise. This completes the induction.

Identify \(\theta\times\lambda\) with \(\lambda\) and take \(A_\alpha\) to be the graph of \(f_\alpha\). For each \(\alpha\in w\) choose \(i_\alpha\in S_\alpha\). The pairs \((i_\alpha,f_\alpha(i_\alpha))\) are distinct because equal first coordinates force unequal second coordinates. This proves the lemma.

**Scope.** The proof uses uncountable cofinality in the finite-level argument. It supplies an arbitrary ultrafilter and the strict upper bounds needed for the recursion. It makes no claim of representation modulo the bounded ideal, of a prescribed true cofinality, or of a cofinal sequence of length \(\delta\). The strict inequality \(\delta<2^\lambda\) permits the use of up to \(\delta\) auxiliary functions at a single stage.

## 2. The shortest published route

**Pseudopower.** In Saharon Shelah, *Cardinal Arithmetic*, Oxford Logic Guides 29 (1994), [Chapter II, Conclusion 5.7, third case, p. 94](https://shelah.logic.at/files/94577/355.pdf#page=33), take \(\theta=\operatorname{cf}(\lambda)>\omega\). The strong limit hypothesis gives \(2^\theta<\lambda\) and \(\lambda_1^\theta<\lambda\) for every cardinal \(\lambda_1<\lambda\), so the first two cases do not apply. Hence
\[
  2^\lambda=\lambda^\theta=\operatorname{pp}_{\Gamma(\theta)}(\lambda).
\]
The first equality follows by coding a subset of \(\lambda\) by its restrictions to the \(\lambda_i\). By the [convention on p. 87](https://shelah.logic.at/files/94577/355.pdf#page=29), also repeated in [Conclusion 5.5, p. 93](https://shelah.logic.at/files/94577/355.pdf#page=32), \(\Gamma(\theta)=\Gamma(\theta^+,\theta)\) comprises proper \(\theta\)-complete ideals on cardinals less than \(\theta^+\). By [Definition 1.1(1),(2), p. 41](https://shelah.logic.at/files/94577/355.pdf#page=4), the right side is the supremum of \(\operatorname{pp}^*_J(\lambda)\) over these ideals. Thus some \(J\) satisfies
\[
   \operatorname{pp}_J(\lambda)\ \ge\ \operatorname{pp}^*_J(\lambda)\
      >\delta .
\]
Its domain must be \(\theta\), since the witnessing factors form a cofinal sequence below \(\lambda\). Neither attainment of the supremum nor any particular value of the true cofinality is needed.

**Freeness.** Saharon Shelah, [*Reflection implies the SCH*](https://doi.org/10.4064/fm198-2-1), *Fundamenta Mathematicae* **198** (2008), 95–111, [Remark 1.2(2), p. 98, publisher PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/88908#page=4), also [author's copy of the print article](https://shelah.logic.at/files/95626/794.pdf#page=4). Substitute \((\mu,\theta,\lambda)=(\lambda,\theta,\delta)\) in the article's notation. Its assumption \(\operatorname{pp}_J(\lambda)>\delta=\operatorname{cf}(\delta)>\lambda\) in our notation follows from the stronger fixed-ideal bound just established. The remark explicitly supplies the simultaneous coordinate comparisons off individual sets in \(J\) for every index set of size **at most** \(\lambda\). The graph argument finishes. Neither the extra conclusions of that remark nor a no-holes theorem are needed. To avoid any reliance on them, one can instead take a product witnessing the strict fixed-ideal bound and use the last two parts of Section 1 with the dual filter of \(J\). A cofinal increasing sequence of regular length above \(\delta\) gives all required strict upper bounds by passing beyond at most \(\delta\) indices.

### Cross-check via covering numbers

Todd Eisworth, [*The pseudopower dichotomy*](https://doi.org/10.1017/jsl.2023.1), *Journal of Symbolic Logic* **88** (2023), 1655–1681, [Definitions 1.4.1–1.4.2, p. 1657](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F625A332CFCF3BEEAE39AA5A16E31178/S0022481223000014a.pdf/the-pseudopower-dichotomy.pdf#page=3) and [Theorem 1.5.1, equation (1.5.2), p. 1659](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F625A332CFCF3BEEAE39AA5A16E31178/S0022481223000014a.pdf/the-pseudopower-dichotomy.pdf#page=5). Apply Shelah's covering theorem in that formulation with singular cardinal \(\lambda\), width \(\theta^+\) and completeness \(\theta\). The hypotheses are \(\omega<\theta=\operatorname{cf}(\lambda)<\theta^+<\lambda\). It gives
\[
 \operatorname{pp}_{\Gamma(\theta^+,\theta)}(\lambda)
   =\operatorname{cov}(\lambda,\lambda,\theta^+,\theta)=2^\lambda .
\]
For the last equality, code all pairs \((i,a)\), \(i<\theta,\ a\subseteq\lambda_i\), into \(\lambda\) using the strong limit hypothesis. Each \(b\subseteq\lambda\) determines a branch of \(\theta\) codes \((i,b\cap\lambda_i)\). A covering family of sets of size less than \(\lambda\) covers each such branch by fewer than \(\theta\) members. By regularity one member \(T\) meets it at unboundedly many indices. The trace on \(T\) then determines \(b\), so at most \(2^{|T|}<\lambda\) branches have this property for any given \(T\). Hence the covering family has size at least \(2^\lambda\), and the reverse bound is immediate.

By the definition of the supremum there is a represented regular \(\rho>\delta\), witnessed by a cofinal set of regulars below \(\lambda\) of size less than \(\theta^+\) and an ideal extending the bounded ideal on that set. Its size is necessarily \(\theta\). Transport along any bijection from \(\theta\) and call the transported ideal \(J\). The factors tend to \(\lambda\) modulo \(J\), and the product has true cofinality \(\rho\). In particular the fixed-ideal pseudopower \(\operatorname{pp}^*_J(\lambda)\) is greater than \(\delta\). This already gives the strict upper bounds used in Section 1, with the dual filter of \(J\) in place of \(U\).

## 3. Original statements and amendments

* The [book entry Sh:g](https://shelah.logic.at/papers/g/) points to Sh:E12 and [Sh:E114](https://shelah.logic.at/papers/E114/). The latter concerns Chapter VII and inner-model covering. The [Sh:794 entry](https://shelah.logic.at/papers/794/) distinguishes a 20-page preprint and the 17-page published article. The page references here use the published version. I found no separate correction to its Remark 1.2(2).
* The author's [Sh:355 catalogue entry](https://shelah.logic.at/papers/355/) identifies the scan as the published Chapter II of Saharon Shelah, *Cardinal Arithmetic*, Oxford Logic Guides 29, 1994. [Definition 1.1(1), p. 41](https://shelah.logic.at/files/94577/355.pdf#page=4) distinguishes the fixed ideal in \(\operatorname{pp}^*_I\) from the supremum over extending ideals for \(\operatorname{pp}_I\).
* [Claim 1.5A, p. 51](https://shelah.logic.at/files/94577/355.pdf#page=10) literally says \(|A|<\lambda\). The proof in the regular case points to [Claim 1.4(1),(3), p. 50](https://shelah.logic.at/files/94577/355.pdf#page=10), where part (3) has \(|A|\le\lambda\) and coordinatewise strict increase under alternative (ii). Remark 1.5B(3),(4) on p. 51 explains the directedness criterion and strict comparison. The later *Fundamenta* remark above states the required inclusive quantifier explicitly. The draft should avoid attributing the inclusive version solely to the text of Claim 1.5A.
* Shelah's [*Analytical Guide and Updates*, Sh:E12, version 2022-09-24_3](https://shelah.logic.at/papers/E12/) is catalogued as a preprint. Its [Part B, p. 44](https://shelah.logic.at/files/224013/E12.pdf#page=44) corrects p. 51 line 12 from \(\lambda^+\) to \(\mu\) and directs the reader to [Part C, p. 47](https://shelah.logic.at/files/224013/E12.pdf#page=47) for p. 50 line 22 and p. 51 line 13. The p. 51 repair distinguishes coordinates when disjoint ranges are wanted. Graphs accomplish this directly. In the p. 50 sketch, the next club point must be used for the right endpoint and the exceptional sets must be combined by union. Section 1 above spells out both endpoints and the intersections of the retained sets. [Note 15.1, p. 35](https://shelah.logic.at/files/224013/E12.pdf#page=35) also records the inclusive size bound.
* [Claim **II**.1.6(1), p. 52](https://shelah.logic.at/files/94577/355.pdf#page=11) concerns a given increasing sequence and relates good cofinal subsequences to exact upper bounds under a cofinality hypothesis. It does not give a product of true cofinality greater than \(\delta\). The similarly numbered representation result is in **VIII**. [Sh:E12, Note 6.7(B), p. 18](https://shelah.logic.at/files/224013/E12.pdf#page=18) states the bounded-ideal conclusion used by the draft under its hypotheses. I could not inspect the original p. 321 directly via the [Sh:371 entry](https://shelah.logic.at/papers/371/). The amendments in [Sh:E12, p. 45](https://shelah.logic.at/files/224013/E12.pdf#page=45) and [Sh:E11](https://shelah.logic.at/files/184464/E11.pdf) to the later Chapter VIII §3 concern other claims. Neither proof above depends on the original wording on p. 321.
* For the covering-number cross-check one can also cite [Conclusion 5.5, p. 93](https://shelah.logic.at/files/94577/355.pdf#page=32), the exact needed special case of [Theorem 5.4(1), pp. 87–88](https://shelah.logic.at/files/94577/355.pdf#page=29). In the book's notation set \((\lambda,\kappa,\theta,\sigma)=(\lambda,\lambda,\theta^+,\theta)\). A high-resolution check of the [display on p. 88](https://shelah.logic.at/files/94577/355.pdf#page=30) confirms the inclusive lower endpoint \(\sigma\le\operatorname{cf}(\lambda^*)\). Here the interval for \(\lambda^*\) is the singleton \(\{\lambda\}\) and the added summand \(\lambda\) is absorbed by \(2^\lambda\). The [proof on pp. 88–92](https://shelah.logic.at/files/94577/355.pdf#page=30) directly cites earlier material in Chapter II and [Chapter I, Sh:345a](https://shelah.logic.at/papers/345a/), specifically 2.12(2) and 1.8 on p. 91. The later-chapter reference to Sh:371 on p. 94 concerns Remark 5.8A and the parameter \(\sigma=\aleph_0\). I found no amendment to pp. 87–94 in the author's Part B.
