# Four-player hats from local compactness

## Review of the ultrapower argument and two refinements

All line references are to [Strong compactness gives a four-player hat strategy](../../outputs/Strong-compactness-and-hats.tex), SHA-256 85FC892C467BD20BD3C6358DEA53B893EB215656CFF29EB94610223D941332FE.

**Conclusion.** Assuming the freeness lemma stated at lines 99–105, the positive theorem, its local and club consequences, and the two-ultrapower argument for almost strong compactness are correct. No assumption of correct successor-cardinal computation in the target model is needed. Two further conclusions follow.

1. In the almost strongly compact version one can require the fine ultrafilters on \(\mathcal P_\kappa(\lambda)\) in place of \(\mathcal P_\kappa(\lambda^+)\).
2. For singular \(\kappa\), fine ultrafilters on \(\mathcal P_\kappa(\kappa)\) alone, of all uncountable degrees of completeness below \(\kappa\), suffice. For each fixed uncountable regular \(\theta<\kappa\), **every sufficiently large singular strong limit of cofinality \(\theta\) below \(\kappa\)** wins for all smaller numbers of guesses. These lengths are unbounded. There is a club of strong limit winning lengths for all smaller guess counts, even when \(\operatorname{cf}(\kappa)=\omega\).

Proofs of the refinements are in Sections 5–6. The only assumed pcf input is the following uniform statement, available also in the elementary targets. If \(\lambda\) is a singular strong limit of uncountable cofinality \(\theta\) and \(\delta\) is a regular cardinal with \(\lambda<\delta<2^\lambda\), there are sets \(A_\alpha\subseteq\lambda\) for \(\alpha<\delta\), of size at most \(\theta\), admitting a transversal on each index set of size at most \(\lambda\). This review does not certify the derivation of that input from the cited pcf results.

We use \(\mathcal P_\kappa(X)=[X]^{<\kappa}\). A \(\chi\)-complete ultrafilter is closed under intersections of fewer than \(\chi\) members. All completeness parameters used for ultrapowers are uncountable. Strong compactness is understood in the usual uncountable-cardinal sense.

## 1. Rows and the simultaneous strategy

[Lines 40–89](../../outputs/Strong-compactness-and-hats.tex#L40-L89) and [216–251](../../outputs/Strong-compactness-and-hats.tex#L216-L251).

A row for a stack-index segment through \(\alpha\) need only satisfy
\[
 \forall \xi\le\alpha\ \exists i<\theta\ \forall j\in[i,\theta)\
      (x_\xi\text{ is constant on }t_j).
\]
In particular the witnessing threshold is a member of the index set. Use the least such threshold and fix the same tie-breaking rule everywhere. With all four stacks present, remove a seat of largest stack index, then a remaining seat of largest threshold in that row. Each actual survivor sees both of these seats and carries out both removals identically. The two survivors are constant on the same chosen \(m\)-set. The lower-numbered survivor copies the other's constant bit, and the higher-numbered survivor predicts the complement. Exactly one of the two succeeds, also when stacks repeat. Each of the other players has a legal instruction because the two stacks remaining after the first visible removal belong to the indicated segment. No player must know the threshold of the player's own stack.

The row construction uses a useful distinction between the ambient universe and the target. Suppose \(M\) is transitive, contains the ordinals, and has closure in \(V\) under sequences of lengths \(m\) and \(\theta\). Let \(\lambda\) be a singular strong limit of cofinality \(\theta\) in \(V\), with \(m<\lambda\) a cardinal. Suppose \(M\) has a bijective enumeration of its stacks on \(\lambda\) of length \(\delta=(\lambda^+)^V\). For each fixed \(\alpha<\delta\), the ordinal \(\alpha+1\) has size at most \(\lambda\) in \(V\). In \(V\) exhaust it by increasing sets \(B_i\), \(i<\theta\), of sizes less than \(\lambda\). There are at most \(2^{|B_i|}<\lambda\) column types. If each occurred at fewer than \(m\) positions, the total would be at most
\[
                  2^{|B_i|}\cdot m<\lambda .
\]
This strict inequality uses only multiplication of two fixed smaller cardinals and holds for singular \(\lambda\) and singular \(m\). Choose an \(m\)-set of equal columns at each step.

An enumeration of each chosen set belongs to \(M\) by closure at \(m\), and witnesses its correct size there. Closure at \(\theta\) places the whole row in \(M\). Eventual constancy is a bounded assertion in the row, enumeration of stacks, and indices. The sets \(B_i\) need never be in \(M\). Since every ordinal \(\alpha<\delta\) is covered by this argument, \(M\) satisfies the assertion that each segment has a row. The available rows form subsets of a fixed internal set of sequences. Choice in \(M\) now supplies the simultaneous sequence of rows. The argument requires no closure under sequences of length \(\delta\).

## 2. The local ultrapower and its power set

[Lines 155–211](../../outputs/Strong-compactness-and-hats.tex#L155-L211).

### Seed size, critical point and closure

For a fine \(\chi\)-complete ultrafilter on \(\mathcal P_\kappa(L)\), where \(L\ge\kappa\) is a cardinal, the identity seed \(a\) satisfies
\[
 j''L\subseteq a\subseteq j(L),\qquad
 \sigma=|a|^M<j(\kappa).
\]
An internal bijection between \(\sigma\) and \(a\) is still a bijection in \(V\). Hence \(\sigma\ge L\) as an ordinal, proving \(j(\kappa)>L\). Completeness fixes all ordinals below \(\chi\), so the critical point \(\mu\) exists and satisfies \(\chi\le\mu\le\kappa\). In the local theorem \(\chi=\kappa\), giving equality.

For any \(\rho<\chi\) and any sequence of \(\rho\) elements of the ultrapower, choose representatives and take their pointwise \(\rho\)-tuple. Its ultrapower value is the given sequence since \(j(\rho)=\rho\) and every index is fixed. Representatives of a set of elements can be chosen in ZFC by bounding their ranks first. This argument depends on completeness alone and does not require normality.

The critical point is regular. A cofinal map from any smaller ordinal into \(\mu\) would be fixed pointwise and would have to be cofinal in \(j(\mu)>\mu\). It is also strong limit. For \(\beta<\mu\), each subset of \(\beta\) is fixed, so \(j(\mathcal P(\beta))=\mathcal P(\beta)\). A surjection from this power set onto \(\mu\) would lift with unchanged values and still have to be onto \(j(\mu)\). This proves the two properties needed later, including regularity in the local theorem.

### Compactness on the index set

With \(L=\lambda\), let \(\theta=\operatorname{cf}\lambda<\kappa\) and \(\delta=(\lambda^+)^V\). Coding a subset of \(\lambda\) by its restrictions to \(\theta\) cofinal initial segments gives \(2^\lambda=\lambda^\theta\) by the strong limit property. Fix \(e:\delta\hookrightarrow{}^\theta\lambda\). The set
\[
 B=\{\xi<j(\delta)\mid\operatorname{ran}(j(e)(\xi))\subseteq a\}
\]
is internal and contains \(j''\delta\), because \(j\) fixes \(\theta\) and every coordinate. Internally \(j(e)\) is injective, and
\[
 |B|\le |a|^\theta\le 2^{|a|\cdot\theta}<j(\kappa).
\]
Here one uses the strong limit property of \(j(\kappa)\) in \(M\). Thus a ground assertion giving transversals on all index sets of size below \(\kappa\) gives an internal transversal of the image family on \(B\). For each original set of size below \(\kappa\), an enumeration of that set has length fixed pointwise by \(j\), so \(j(A_\alpha)=j''A_\alpha\). Pullback along \(j\) gives a ground transversal. All maps used on these set-sized domains are available from the defining ultrafilter.

### The ordinal calculation

The cardinals \(\lambda,\theta,\delta\) of \(V\) are cardinals in \(M\), since an internal counterexample would persist in \(V\). The same reasoning preserves regularity of \(\theta,\delta\) downwards and the strong limit property of \(\lambda\). Closure places a cofinal \(\theta\)-sequence in \(M\), and a shorter cofinal sequence there is impossible. Hence \(\operatorname{cf}^M\lambda=\theta\).

If \((2^\lambda)^M>\delta\), apply the assumed freeness statement inside \(M\) at the actual ordinals \(\lambda,\delta\). The internal sets have external size at most \(\theta\). For every \(w\subseteq\delta\) of external size less than \(\kappa\), closure puts an enumeration in \(M\). This witnesses there that \(|w|\le\lambda\). Its internal transversal is a transversal in \(V\). The compactness argument gives an injection from \(\delta\) to \(\lambda\), a contradiction.

For the reverse inequality, \(M\) computes \(2^\lambda=\lambda^\theta\), and all functions from \(\theta\) to \(\lambda\) of \(V\) lie in \(M\). An internal enumeration of this function space by an ordinal smaller than \(\delta\) would enumerate it in \(V\) by at most \(\lambda\) entries. Cantor's theorem and \(2^\lambda=\lambda^\theta\) in \(V\) rule this out. It follows that
\[
                  (2^\lambda)^M=\delta .
\]
In fact the internal enumeration of the common function space by \(\delta\) also shows \(V\models 2^\lambda=\delta\). The equality \((\lambda^+)^M=\delta\) is a separate issue. The strategy uses only the external sizes of the proper initial segments, so no instance of SCH below a regular \(\kappa\) is needed in this argument.

## 3. Reflection and clubs

[Lines 248–274](../../outputs/Strong-compactness-and-hats.tex#L248-L274).

Fix a lower bound \(\gamma<\kappa\). In the target, \(\lambda\) witnesses the existence of a singular strong limit strictly above \(j(\gamma)\) and strictly below \(j(\kappa)\), of cofinality \(j(\theta)=\theta\), with a win for \(j(m)=m\). All the displayed parameters are images of ground parameters. Elementarity therefore yields precisely the desired statement in \(V\). Ignoring unused positions preserves a winning strategy at every larger length. For \(m=\aleph_0\), ordering each announced set in type \(\omega\) by a chosen bijection gives restrictions to all positive finite sample sizes. The same successful player works for all the restrictions on a fixed deal. An arbitrary countable set of ordinals need not itself have increasing order type \(\omega\).

The local fine \(\kappa\)-complete hypothesis already implies regularity and strong inaccessibility of \(\kappa\). For each nonzero cardinal \(m<\kappa\) choose one smaller winning length \(f(m)\). The common limit closure points \(\eta>\omega\) of \(\beta\mapsto f(|\beta|)\) and \(\beta\mapsto 2^{|\beta|}\), for \(0<\beta<\kappa\), form a club by regularity. Here closure means that every value on an earlier argument is strictly below \(\eta\). Such an \(\eta\) is a cardinal, since otherwise \(2^{|\eta|}\ge |\eta|^+>\eta\) would contradict closure at the argument \(|\eta|<\eta\). It is then strong limit and wins for all smaller guess counts. For every infinite regular \(\vartheta<\kappa\) this club has unboundedly many members of cofinality \(\vartheta\), by taking suprema of strictly increasing sequences of length \(\vartheta\) in the club.

## 4. The two ultrapowers at a limit cardinal

[Lines 276–337](../../outputs/Strong-compactness-and-hats.tex#L276-L337).

The stated application to almost strong compactness agrees with the cited embedding definition. For completeness parameter \(\nu\) and target \(\delta\), the embedding \(\ell\) has critical point at least \(\nu\) and an internal cover \(D\) of \(\ell''\delta\) of size below \(\ell(\kappa)\). [You and Yuan, Definition 2.1, p. 3](https://arxiv.org/pdf/2302.13171#page=3). The set \(s=D\cap\ell(\delta)\) belongs to \(\ell(\mathcal P_\kappa(\delta))\). Testing \(s\in\ell(X)\) gives an ultrafilter by the complement law, fineness by coverage, and \(\nu\)-completeness because all shorter indexing ordinals are fixed. The theorem itself only invokes the set formulation by ultrafilters.

**First stage.** Choose a cardinal \(\nu\) strictly exceeding \(m,\theta,\gamma\) and below \(\kappa\). This is possible for every ordinal \(\gamma<\kappa\) since \(\kappa\) is a limit cardinal. The projected ultrafilter on \(\mathcal P_\kappa(\kappa)\) is fine and \(\nu\)-complete. Write \(i:V\to N\) for its ultrapower and \(a\) for its identity seed. As in Section 2,
\[
                \kappa\le \tau=|a|^N<i(\kappa).
\]
Every ordinal below \(i(\kappa)\) has a representative with values in \(\kappa\), by changing the representative off a measure-one set. The index set has size at most \(2^\kappa\), hence
\[
   |i(\kappa)|^V\le \kappa^{2^\kappa}
                = 2^{2^\kappa}<\lambda .
\]
The middle identity follows by bounding \(\kappa\) between \(2\) and \(2^\kappa\). Since \(\lambda\) is an initial ordinal in \(V\), this implies the **ordinal** inequality \(i(\kappa)<\lambda\), even though \(i(\kappa)\) may fail to be a cardinal in \(V\). In particular \(\tau<\lambda\).

**Second stage.** By elementarity \(i(\kappa)\) is a limit cardinal of \(N\). Thus \((\tau^+)^N<i(\kappa)\). This is the successor taken in \(N\), and the image of the full completeness hypothesis applies to it there. The second measure on \(\mathcal P_{i(\kappa)}(i(\delta))^N\) gives \(k:N\to M\) fixing all ordinals up through \(\tau\). Since \(\tau\ge\kappa>\nu\), both steps fix every ordinal below \(\nu\). In particular
\[
       j=k\circ i,\qquad j''\kappa\subseteq k(a),\qquad
       |k(a)|^M=k(\tau)=\tau<\lambda .
\]

There is no external well-foundedness problem. A descending sequence in the second ultrapower could be represented by a countable sequence of functions from \(N\). Closure of \(N\) under sequences of length less than \(\nu\) puts that sequence in \(N\), contradicting internal countable completeness. The internal collapse is transitive and agrees with the external one. Hence \(M\subseteq N\), and a sequence of length less than \(\nu\) in \(V\) of elements of \(M\) belongs first to \(N\), then to \(M\) by the internal closure of the second ultrapower. The second identity seed \(b\) contains \(k''i(\delta)\), hence \(j''\delta\). Its internal size is below \(j(\kappa)\), so \(j(\kappa)>\delta>\lambda\).

**Covering the small index sets.** Every \(x\in M\) has the form \(x=k(g)(b)\) for \(g\in N\), and \(g=i(f)(a)\) for some ground function \(f\). Thus \(x=j(f)(k(a))(b)\). For nonempty \(w\subseteq\delta\) of size less than \(\kappa\) in \(V\), take representatives for its members and pad their list to a ground sequence \(\vec f\) of length \(\kappa\). In \(M\) form
\[
 W=\{j(\vec f)(\zeta)(k(a))(b)\mid
      \zeta\in k(a),\ \text{the indicated evaluation is defined and is below }\delta\}.
\]
This uses the ordinal \(\delta\) as a parameter of \(M\). It need not be the successor of \(\lambda\) there. Each desired value occurs at an index \(j(\xi)\in k(a)\), while \(|W|^M\le\tau<\lambda\). The empty case uses \(W=\varnothing\). This is an internal cover. It entails no claim that the set \(w\) itself is in \(M\).

**Contradiction and reflection.** If the internal power were larger than \(\delta\), the internal family would have transversals on these covers. Their external restrictions to \(w\) suffice to show in \(V\) that every subfamily of size below \(\kappa\) has a transversal. Apply \(j\) to this assertion in \(V\) about the family as a ground set. In \(M\), apply the resulting assertion to \(b\subseteq j(\delta)\). Pullback works because every original set has external size at most \(\theta<\nu\). Thus the contradiction uses only critical point at least \(\nu\), even though the subfamily size bound being transferred is \(\kappa\). The reverse power inequality, the row construction and reflection require only closure at \(\theta,m<\nu\) and fixation of the lower bound. All these properties have been verified.

## 5. Reducing the size of the local domain

The following elementary observation sharpens the hypothesis at lines 280–86. Let \(\kappa\) be a limit cardinal with \(\omega<\theta<\kappa\), and let \(\lambda>\kappa\) be a singular strong limit of cofinality \(\theta\). Suppose that for every uncountable \(\nu<\kappa\) there is a fine \(\nu\)-complete ultrafilter on \(\mathcal P_\kappa(\lambda)\).

First, \(\kappa\) is strong limit. For each cardinal \(\beta<\kappa\) take completeness strictly above \(\beta\). The seed argument gives a critical point \(\mu\) above \(\beta\) and at most \(\kappa\). By Section 2 this implies \(2^\beta<\mu\le\kappa\).

Fix an injection \(e:2^\lambda\to{}^\theta\lambda\) and put
\[
             F(x)=\{\xi<2^\lambda\mid\operatorname{ran}e(\xi)\subseteq x\}.
\]
For \(x\in\mathcal P_\kappa(\lambda)\) one has
\[
      |F(x)|\le |x|^\theta\le 2^{|x|\cdot\theta}<\kappa
\]
when \(x\ne\varnothing\), and \(F(\varnothing)=\varnothing\). This bound holds for singular \(\kappa\) as well. For each required \(\nu<\kappa\), choose completeness \(\chi>\max(\theta,\nu)\) below \(\kappa\). The image measure under \(F\) is fine, since the requirement \(\xi\in F(x)\) is the intersection of \(\theta\) single-coordinate requirements. It is still \(\chi\)-complete. Projection to \(\lambda^+\) gives the stated hypothesis of the manuscript. Conversely the original hypothesis projects immediately to \(\lambda\).

The proof in Section 4 works for this arbitrary \(\lambda\). Beyond its cofinality and strong limit property, the only size estimate used is \(2^{2^\kappa}<\lambda\), automatic here. The same coding with a single \(\kappa\)-complete measure proves the corresponding enlargement in the local strongly compact case.

## 6. Singular \(\kappa\) and a club of simultaneous winning lengths

**Proposition.** Suppose \(\kappa\) is singular and, for every uncountable cardinal \(\chi<\kappa\), there is a fine \(\chi\)-complete ultrafilter on \(\mathcal P_\kappa(\kappa)\). Fix an uncountable regular \(\theta<\kappa\). There is a cardinal \(\rho<\kappa\) such that every singular strong limit \(\eta\in[\rho,\kappa)\) of cofinality \(\theta\) satisfies
\[
                 2^\eta=\eta^+,\qquad
                 \forall\,0<m<\eta\quad\mathsf{Win}_m(\eta)
\]
with \(m\) ranging over cardinals. The indicated lengths are unbounded in \(\kappa\).

**Proof.** Choose \(\chi<\kappa\) above both \(\operatorname{cf}\kappa\) and \(\theta\), and fix the corresponding ultrafilter \(U\). For a cofinal sequence of cardinals \((\rho_\xi:\xi<\operatorname{cf}\kappa)\) below \(\kappa\), the sets \(\mathcal P_{\rho_\xi}(\kappa)\) cover the domain. Some such set belongs to \(U\), since otherwise the intersection of their complements would be empty and would belong to \(U\). Fix the associated \(\rho\).

Take \(\eta\) as in the proposition. If \(2^\eta>\eta^+\), apply the assumed freeness statement in \(V\) at \(\eta,\eta^+\). Since \(\eta^+<\kappa\), for each \(x\in\mathcal P_\rho(\kappa)\) choose a transversal \(h_x\) on the indices in \(x\cap\eta^+\). This is possible because their number is less than \(\rho\le\eta\). For each \(\alpha<\eta^+\), the set of \(x\) in this layer containing \(\alpha\) belongs to \(U\). On that set \(h_x(\alpha)\) takes at most \(\theta<\chi\) possible values. Exactly one, say \(h(\alpha)\), occurs on a member of \(U\). For distinct \(\alpha,\beta\), intersect the two measure-one sets on which their chosen values occur. A transversal \(h_x\) there witnesses \(h(\alpha)\ne h(\beta)\). This injects \(\eta^+\) into \(\eta\), a contradiction. Hence \(2^\eta=\eta^+\). The row construction of Section 1 now works directly in \(V\) for every \(m<\eta\).

To see unboundedness, the critical points from Section 2 are cofinal below \(\kappa\). They can be required to exceed any given bound and, being regular, cannot equal singular \(\kappa\). Given a bound choose a cardinal \(\sigma<\kappa\) above it and above \(\rho,\theta\), and then such a regular strong limit \(\mu\) above \(\sigma\). The cardinal \(\beth_\theta(\sigma)\) is strictly below \(\mu\) by regularity and the strong limit property of \(\mu\). It is a singular strong limit of cofinality \(\theta\), as required. \(\square\)

The same proof with one fixed \(\chi>\operatorname{cf}\kappa\) gives the SCH calculation for all singular strong limits in this tail with uncountable cofinality below \(\chi\). The full family of completeness degrees was used separately to obtain cofinally many regular strong limits.

**Club consequence.** The set of strong limit cardinals \(\eta<\kappa\) satisfying \(\mathsf{Win}_m(\eta)\) for every cardinal \(0<m<\eta\) is closed under taking limit points below \(\kappa\). Indeed any particular smaller cardinal is below some earlier member, so both its power-set bound and its strategy persist. The proposition makes this set unbounded at singular \(\kappa\), including countable cofinality. This argument avoids invoking regular-cardinal closure-point reasoning at a singular cardinal. At regular \(\kappa\) the hypotheses of Section 5 give the smaller winning lengths by Section 4, and the closure-point argument of Section 3 applies. Thus the local almost strongly compact hypothesis yields the club conclusion in both cases.

In both cases there are unboundedly many members of this club of each prescribed infinite regular cofinality below \(\kappa\). For the remaining case of cofinality \(\omega\) at singular \(\kappa\), fix \(\theta=\omega_1\) and take \(\mu\) as in the proof above, beyond the desired bound and the cutoff \(\rho\). Iterate \(\sigma\mapsto\beth_{\omega_1}(\sigma)\) through \(\omega\) steps from a cardinal between those bounds and \(\mu\). Each successive term belongs to the club. Their supremum is still below \(\mu\) and has cofinality \(\omega\). This argument makes no assertion about SCH at that supremum.
