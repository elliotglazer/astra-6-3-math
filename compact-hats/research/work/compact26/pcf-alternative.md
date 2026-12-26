# An elementary proof of the internal power bound

The equality in *Strong compactness gives a four-player hat strategy* admits a self-contained proof in ZFC. The first step takes a family of branches with a minimal sequence of level sizes. The second step uses simultaneous comparisons along clubs, following the construction in [Shelah, *Cardinal Arithmetic*, Chapter II, §§1.3–1.5A](https://shelah.logic.at/files/94577/355.pdf#page=9). The proof below requires no representation theorem, no assertion about true cofinalities modulo the bounded ideal, and no freeness theorem as a black box. The club construction deserves attribution even in a self-contained presentation.

## The combinatorial input

**Lemma.** Let \(\lambda\) be a singular strong limit, \(\theta=\operatorname{cf}\lambda>\omega\), and \(\lambda<\mu<2^\lambda\) a cardinal. There are \(\mu\) sets \(A_\alpha\subseteq\lambda\) of size at most \(\theta\) such that every subfamily indexed by at most \(\lambda\) ordinals has a transversal. Here a transversal picks a distinct element of the corresponding set at each index. Regularity of \(\mu\) is unnecessary.

### 1. Minimize the widths

Fix increasing \(\lambda_i<\lambda\) cofinal in \(\lambda\), indexed by \(i<\theta\). For \(B\subseteq\mathcal P(\lambda)\) of size \(\mu^+\) put
\[
                  w_B(i)=|\{x\cap\lambda_i:x\in B\}|.
\]
Choose \(B\) so that \(w_B\) is minimal under strict eventual comparison. This order is well founded. In an infinite descending chain the countably many cutoffs would all lie below a single \(i<\theta\), giving an infinite descending chain of ordinals there.

Write \(w_i=w_B(i)\). The widths are nondecreasing and below \(\lambda\) by the strong limit property. They are unbounded in \(\lambda\), since a common infinite bound \(\gamma<\lambda\) would give \(|B|\le\gamma^\theta<\lambda\) by coding each branch by its restrictions. Work on a tail \(I\subseteq\theta\) of infinite widths. Put \(r_i=\operatorname{cf}(w_i)\) and \(P=\prod_{i\in I}r_i\). At level \(i\) exhaust the restrictions of members of \(B\) by an increasing union of \(r_i\) sets each of size strictly less than \(w_i\). For \(x\in B\), let \(c_x(i)\) be the first index of a set in that union containing \(x\cap\lambda_i\).

Every \(h\in P\) bounds at most \(\mu\) of these branches pointwise. Indeed, if \(c_x\le h\) on \(I\) for \(\mu^+\) branches, their family has strictly smaller width than \(w_i\) at every \(i\in I\). This contradicts minimality. Consequently no family of at most \(\mu\) elements of \(P\) is cofinal for pointwise \(\le\).

### 2. A simultaneous upper bound

There is an ultrafilter \(D\) on \(I\) such that every \(H\subseteq P\) of size at most \(\mu\) has a strict upper bound modulo \(D\). That is, some \(f\in P\) satisfies
\[
                 \{i:h(i)<f(i)\}\in D\qquad(h\in H).
\]
Otherwise choose a counterexample \(H_D\) for each ultrafilter. Take their union and close under finite pointwise maxima, obtaining \(F\) of size at most \(\mu\) because \(2^{2^\theta}<\lambda\). Choose \(f\in P\) below no member of \(F\) pointwise. Then the sets \(\{i:h(i)<f(i)\}\) for \(h\in F\) have the finite intersection property. An ultrafilter extending them contradicts the choice of its own counterexample.

For every \(\rho<\lambda\),
\[
                         I_\rho=\{i:r_i>\rho\}\in D .
\]
Otherwise on some \(D\)-large set the factors are bounded by an infinite cardinal \(\gamma<\lambda\). Extend every function in the restricted product by zero elsewhere. There are at most \(\gamma^\theta<\lambda\) such functions and they admit no strict upper bound modulo \(D\), since every candidate agrees with one on that large set.

### 3. Compare many predecessors at once

For every nonzero limit ordinal \(\beta\le\mu\) of cofinality below \(\lambda\), fix a closed cofinal \(C_\beta\) of order type \(\operatorname{cf}\beta\) starting at zero. No coherence among these clubs is needed.

Recursively choose \(f_\alpha\in P\) for \(\alpha<\mu\) strictly above all earlier \(f_\xi\) modulo \(D\). At the same step require \(f_\alpha\) to be strictly above each of the following functions modulo \(D\), one for every \(\beta\) with \(\alpha\in C_\beta\).
\[
 u_{\alpha,\beta}(i)=
 \begin{cases}
 \sup\{f_\xi(i)+1:\xi\in C_\beta\cap\alpha\},
        &i\in I_{\operatorname{cf}\beta},\\
 0,     &\text{otherwise}.
 \end{cases}
\]
Regularity of \(r_i\) puts each of these functions in \(P\). There are at most \(\mu\) demands at the step. On the single set
\[
 E_{\alpha,\beta}
   = I_{\operatorname{cf}\beta}\cap
      \{i:u_{\alpha,\beta}(i)<f_\alpha(i)\}\in D
\]
we have \(f_\xi(i)<f_\alpha(i)\) for **all** \(\xi\in C_\beta\cap\alpha\). Taking this pointwise supremum before asking for a bound avoids any need for completeness of \(D\).

### 4. Obtain transversals

By induction on \(\beta\le\mu\), for every \(w\subseteq\beta\) of size at most \(\lambda\) there are \(S_\alpha\in D\) for \(\alpha\in w\) such that
\[
 \alpha<\alpha'\text{ in }w,\quad i\in S_\alpha\cap S_{\alpha'}
             \quad\Longrightarrow\quad f_\alpha(i)<f_{\alpha'}(i).
\]
The empty case is immediate. To add a last index, give it support \(I\) and shrink each earlier support by the comparison with that last function. This proves the successor step. At a limit, a bounded \(w\) is already covered. If \(w\) is unbounded then \(\operatorname{cf}\beta\le\lambda\), hence \(\operatorname{cf}\beta<\lambda\) since \(\lambda\) is singular.

Enumerate \(C_\beta\) continuously as \((c_j:j<\operatorname{cf}\beta)\). Use induction within each \(w\cap[c_j,c_{j+1})\). For \(\alpha\) in this piece further intersect its support with
\[
        E_{c_j,\beta}\cap
        \{i:f_{c_j}(i)\le f_\alpha(i)<f_{c_{j+1}}(i)\}.
\]
The intersection remains in \(D\), allowing equality when \(\alpha=c_j\). Across pieces \(j<k\), the later support ensures \(f_{c_{j+1}}(i)\le f_{c_k}(i)\), with equality of endpoints allowed. Thus the comparisons also hold across pieces. This proves the induction, including \(\beta=\mu\) when \(\mu\) is singular.

Identify \(I\times\lambda\) with \(\lambda\) and take \(A_\alpha\) to be the graph of \(f_\alpha\). Given \(w\), choose \(i_\alpha\in S_\alpha\) for \(\alpha\in w\). The pairs \((i_\alpha,f_\alpha(i_\alpha))\) are distinct, as required.

## The exact change of universe

The proof works under the following separation of hypotheses. Let \(M\) be a transitive inner model of ZFC. Let \(\lambda,\theta\) be as above in \(V\), put \(\delta=(\lambda^+)^V\), and suppose \(M\) contains all functions \(\theta\to\lambda\) from \(V\). Suppose also that for some \(\theta<\kappa<\lambda\),

* each \(w\in[\delta]^{<\kappa}\) in \(V\) is contained in some \(W\subseteq\delta\) in \(M\) of \(M\)-size at most \(\lambda\), and
* in \(V\), a \(\delta\)-indexed family of subsets of \(\lambda\) of sizes at most \(\theta\) has a transversal if all its restrictions to fewer than \(\kappa\) indices do.

Then
\[
                        (2^\lambda)^M=\delta.
\]

Indeed \(\lambda,\delta\) remain cardinals in \(M\). An injection from \(\lambda\) into a smaller power set in \(M\) would persist in \(V\). The assumed functions include a cofinal map \(\theta\to\lambda\), and no shorter cofinal map can exist in \(M\). If \((2^\lambda)^M>\delta\), apply the lemma **inside \(M\)** with \(\mu=\delta\). Its inputs are the ordinals \(\lambda,\theta,\delta\) and the internal power set. The width minimization uses \((\delta^+)^M\) branches, without identifying this successor with a successor in \(V\).

For each \(w\) in the first hypothesis, obtain an internal transversal on \(W\) and restrict it in \(V\) to \(w\). The sets \(A_\alpha\) still have size at most \(\theta\) in \(V\). Now the second hypothesis in \(V\) would give an injection \(\delta\to\lambda\). This proves the upper bound. Neither the internal ultrafilter \(D\) nor its simultaneous upper-bound property has to be transferred to \(V\).

For the reverse inequality \(M\) computes \(2^\lambda=\lambda^\theta\) by coding restrictions along a cofinal sequence. An internal enumeration of \({}^\theta\lambda\) enumerates every external function by hypothesis, and there are more than \(\lambda\) of these in \(V\). Thus the indexing ordinal is at least \(\delta\). This argument even yields \(2^\lambda=\delta\) in \(V\). It does not identify \((\lambda^+)^M\) with \(\delta\).

### Checking the large-cardinal assumptions

For a fine \(\kappa\)-complete ultrapower \(j:V\to M\) on \(\mathcal P_\kappa(\lambda)\), the identity seed \(a\) contains \(j''\lambda\) and has internal size below \(j(\kappa)\). Hence \(j(\kappa)>\lambda\) and the critical point is \(\kappa\). The usual pointwise tuple of representatives gives closure under sequences of length below \(\kappa\), so the first hypothesis holds with \(W=w\). As in the draft, \(\kappa\) is strong limit by applying \(j\) to a putative surjection from a smaller power set onto \(\kappa\).

To verify the second hypothesis, take in \(V\) an injection \(e:\delta\to{}^\theta\lambda\). Inside \(M\),
\[
 b=\{\xi<j(\delta):j(e)(\xi)\in{}^\theta a\}
\]
contains \(j''\delta\) and has size below \(j(\kappa)\) by the strong limit property of \(j(\kappa)\) there. For a family \(\mathcal A\) as in the second hypothesis, elementarity gives a transversal \(h\) of \(j(\mathcal A)\) on \(b\). For each \(\alpha<\delta\) the value \(h(j(\alpha))\) lies in \(j(A_\alpha)=j''A_\alpha\), since \(|A_\alpha|\le\theta<\operatorname{crit}(j)\). Pull these values back in \(V\). This compactness argument is applied to the original family as an object of \(V\), even when it was obtained by construction in \(M\).

In the almost-compact variant of the draft, the second seed already supplies \(b\). Its two-step cover gives \(W\) of internal size at most \(\tau<\lambda\). The argument needs only these covers, closure for the short functions, and \(\theta<\operatorname{crit}(j)\) in pulling back choices. It does not require the composite to fix all ordinals below \(\kappa\).

### Where the game is won

Fix \(m<\kappa\) with \(0<m\), and assume closure for \(m\)- and \(\theta\)-sequences as in the relevant embedding. In \(M\) take the list of its binary stacks of length \(\lambda\) indexed by \(\delta\). For each \(\alpha<\delta\), its segment through \(\alpha\) has size at most \(\lambda\) **in \(V\)**. In \(V\) exhaust that segment by \(\theta\) increasing families of size below \(\lambda\). At each step there are fewer than \(\lambda\) distinct columns, so some column type occurs at least \(m\) times. Take an \(m\)-set of positions of this type. The sets and then the individual row belong to \(M\) by closure. Its eventual homogeneity on the specified segment is absolute. Choice in \(M\) collects the rows. The external exhaustion itself need not belong to \(M\).

The two-maxima strategy thus wins in \(M\) at \(\lambda<j(\kappa)\). The existential assertion about a winning singular strong limit of cofinality \(\theta\) reflects below \(\kappa\) in \(V\), since the embedding fixes \(m,\theta\). A prescribed lower bound \(\gamma<\kappa\) can be inserted when \(j(\gamma)<\lambda\), in particular when the embedding fixes \(\gamma\). Ignoring further positions gives the win at \(\kappa\). This locates the success without a claim that the strategy at \(\lambda\) in \(M\) handles all external stacks.

## Limits of this proof

* The minimal-width step uses \(\operatorname{cf}\theta>\omega\). Strict eventual comparison is not well founded on \(\omega\)-sequences, as seen from \(i\mapsto\max(i-n,0)\) for successive natural \(n\). This proof supplies no countable-cofinality case.
* The construction yields large supports for one auxiliary ultrafilter. It makes no claim that their complements are bounded. The transversal only uses one coordinate from each support.
* External size alone would only bound the ordinal of the internal power set by \((\lambda^{++})^V\) if external SCH were already known. The decisive upper bound at \(\delta\) comes from the internal family and the external compactness test.
