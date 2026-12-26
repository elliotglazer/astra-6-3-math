# Four-player hats, local tree properties and side conditions

Working note, 26 December 2026. This concerns arbitrary strategies in the simultaneous binary game. Write \(W_m(K)\) if four players, each seeing the other three stacks in \(2^K\), can guarantee that somebody correctly names all \(m\) bits at distinct positions on their own stack.

**Status.** The bare weak compactness question remains open. The main unconditional calculations for a forcing approach are in Section 2. In particular, over a GCH ground no forcing with the \(\kappa\)-chain condition can produce an inaccessible \(\kappa\) with a loss. The same holds with the \(\kappa^+\)-chain condition for strongly proper forcings on stationary families of models of sizes \(<\kappa\) when every pairwise compatible triple has a common extension. These arguments allow arbitrarily large forcings. The earlier part of Section 2 separately excludes proper forcing even without a chain condition.

Section 1 proves positive results under local two-cardinal tree properties or additional embedding hypotheses. Section 3 gives a positive criterion from slaloms, including quantitative consequences for finite teams. Section 4 gives a conditional consistency reduction, leaving the preparation open. Section 5 isolates extra properties of the weak compactness ideal that would already give a win for \(\kappa\) guesses.

## 1. A local two-cardinal theorem

Throughout this section let \(\kappa\) be strongly inaccessible, \(\lambda>\kappa\) a singular strong limit with \(\omega<\theta=\operatorname{cf}\lambda<\kappa\), and \(\delta=\lambda^+\). Write \(\operatorname{TP}(\kappa,\sigma)\) for the branch property for thin binary trees indexed by \(P_\kappa\sigma\), in the sense of [Hayut and Unger, Definitions 1–5](https://www.math.toronto.edu/sunger/stp_with_square.pdf#page=1). At an inaccessible \(\kappa\) all these binary trees are thin. Ordinary weak compactness gives the case \(\sigma=\kappa\).

**Theorem 1.** If \(\operatorname{TP}(\kappa,\delta)\), then for every cardinal \(0<m<\kappa\), the singular strong limits \(\mu<\kappa\) of cofinality \(\theta\) satisfying \(W_m(\mu)\) are unbounded below \(\kappa\). One can take \(\theta=\omega_1\) and \(\lambda=\beth_{\omega_1}(\kappa)\), where the beth iteration starts at \(\kappa\).

In fact it suffices that for every uncountable regular \(\nu<\kappa\), every set of at most \(\delta\) infinitary propositional formulas, on at most \(\delta\) letters and with conjunctions and disjunctions of arity less than \(\nu\), is satisfiable if every subtheory of size less than \(\kappa\) is satisfiable.

The theorem uses the PCF argument of *Strong compactness gives a four-player hat strategy*. Its additional point is that an ultrafilter on the full power set of \(P_\kappa\lambda\) is unnecessary. Once the arithmetic is bounded, only \(\delta\) many tests are needed. The second formulation permits separate compactness arguments at bounded arities.

**The tree implication.** Given such a theory, at \(x\in P_\kappa\delta\) use the restrictions to \(x\) of assignments satisfying all formulas whose indices belong to \(x\). Fix enumerations for indices and letters. These levels are nonempty, downward coherent and of size at most \(2^{|x|}<\kappa\). Each formula has fewer than \(\kappa\) letters. A branch satisfies it by considering a level containing its index and all its letters.

**PCF input.** If \(\mu\) is a singular strong limit of uncountable cofinality \(\theta\), and \(\mu<\eta<2^\mu\) with \(\eta\) regular, then there are functions \(f_\alpha:\theta\to\mu\) for \(\alpha<\eta\) such that for every \(w\subseteq\eta\) of size at most \(\mu\) there are cutoffs \(i_\alpha<\theta\), for \(\alpha\in w\), such that
\[
  \alpha\ne\beta\in w,\quad i\ge\max(i_\alpha,i_\beta)
        \ \Longrightarrow\ f_\alpha(i)\ne f_\beta(i).
\]
Indeed, use [Shelah, Analytical Guide and Updates, Note 6.7(B)](https://shelah.logic.at/files/224013/E12.pdf#page=18) with \(\rho=\eta^+\le\mu^\theta=2^\mu\), and then [Cardinal Arithmetic, Chapter II, Claim 1.5A](https://shelah.logic.at/files/94577/355.pdf#page=10), as in the PCF lemma of that manuscript. The coordinatewise conclusion is also recorded in [Reflection implies the SCH, Remark 1.2(2)](https://www.impan.pl/shop/en/publication/transaction/download/product/88908#page=4). Thus the graphs, coded into \(\mu\), are nonempty sets of size \(\theta\) having an injective choice function on every subfamily of size at most \(\mu\).

**Transversals first.** The propositional compactness assumption at \(\nu=\theta^+\) implies that any family \((A_\alpha:\alpha<\delta)\) of nonempty sets of size at most \(\theta\) with injective choices on every \(<\kappa\)-subfamily has a global injective choice. Use one letter per possible choice, a disjunction for each index and exclusions for conflicting pairs of choices. There are at most \(\delta\) letters and formulas, and \(<\kappa\) formulas involve \(<\kappa\) indices. By the PCF input, \(2^\lambda>\delta\) would inject \(\delta\) into \(\lambda\). Hence
\[
                         2^\lambda=\delta,\qquad
                         \delta^{<\kappa}=\delta.
\]

**Partial measures.** Choose a sufficiently large regular \(\Omega\) and an elementary submodel of \(H_\Omega\) of size \(\delta\), closed under \(<\kappa\)-sequences, containing \(\lambda,\kappa\) and including every ordinal at most \(\delta\) and every member of \(V_\kappa\). This is obtained by closing under Skolem functions and short sequences in \(\kappa\) stages, using the displayed arithmetic. Let \(M\) be its transitive collapse. It contains the actual set \(D=P_\kappa\lambda\) and all its members. It contains \(\mathcal P(\kappa)\) with all its members, since \(2^\kappa<\lambda\) and the hull contains the enumeration and all its indices.

For each uncountable regular \(\nu<\kappa\), take one letter per \(X\in M\cap\mathcal P(D)\). Demand the usual Boolean ultrafilter identities, all fineness clauses for \(\alpha<\lambda\) and preservation of intersections of length \(<\nu\). All the required intersections belong to \(M\) by closure. There are at most \(\delta\) formulas, and each \(<\kappa\)-fragment is satisfied by evaluation at a point of \(D\) containing every ordinal named by its fineness clauses. This gives a fine \(\nu\)-complete ultrafilter \(U_\nu\) on this algebra. In particular the completeness applies externally to any sequence of length \(<\nu\) of tests in the algebra.

Form the ultrapower of \(M\) using functions in \(M\), with transitive collapse \(j_\nu:M\to N_\nu\). Łoś's argument uses choice in \(M\), and external countable completeness rules out descending membership chains. The embedding fixes ordinals below \(\nu\) by completeness. Its target is closed under \(<\nu\)-sequences from the universe, since a short tuple of representatives lies in \(M\) and the pointwise tuple represents the desired sequence. The seed \([\operatorname{id}]\) contains \(j_\nu''\lambda\) and has internal size less than \(j_\nu(\kappa)\). Consequently \(j_\nu(\kappa)>\lambda\). All PCF and game assertions needed in the target may be evaluated inside its rank \(V_{j_\nu(\kappa)}^{N_\nu}\), a transitive ZFC model by elementarity from \(V_\kappa\).

**Bounding the internal power.** For \(\nu>\theta\), the target sees \(\lambda\) as a singular strong limit of cofinality \(\theta\). Small cofinal sequences belong to the target, and internal failures of cardinality or the strong limit property would persist externally. An internal listing of the \(\lambda\)-stacks has ordinal length \(\eta_\nu=(2^\lambda)^{N_\nu}\), at least \(\delta\), since the target contains all external \(\theta\)-sequences from \(\lambda\).

Suppose \(\eta_\nu>\delta\) for cofinally many regular \(\nu<\kappa\). For each \(i<\kappa\) take such a \(\nu>\max(\theta,|i|)\). Then \(\delta\) belongs to the relevant target rank and is regular there. Its PCF family yields in the universe sets
\[
           A^i_\alpha\subseteq\lambda\quad(\alpha<\delta),
           \qquad 0<|A^i_\alpha|\le\theta,
\]
free on every set of at most \(|i|\) indices by target closure. Here free means admitting an injective choice.

Project any one \(U_\nu\) with \(\nu>\theta\) by \(x\mapsto\sup(x\cap\kappa)\) onto \(\kappa\), taking \(\sup\varnothing=0\). The resulting \(F\) is a full uniform \(\theta^+\)-complete ultrafilter, since every subset of \(\kappa\) and the projection belong to \(M\), and fineness gives all tails. Let
\[
     C={}^{\kappa}\lambda/F,\qquad
     B_\alpha=\{[g]_F:\{i:g(i)\in A^i_\alpha\}\in F\}.
\]
Each \(B_\alpha\) has size at most \(\theta\). Enumerate its constituent \(A^i_\alpha\)'s in length \(\theta\) with repetitions. Completeness makes any representative agree with one fixed column on a measure-one set. Also \(|C|=\lambda\), since each \(g\) is bounded modulo \(F\) by one of \(\theta\) prescribed cofinal bounds in \(\lambda\), and \(\beta^\kappa<\lambda\) for \(\beta<\lambda\).

For \(w\subseteq\delta\) of size \(<\kappa\), choose injective choices on \(w\) for every sufficiently large \(i\). The resulting functions of \(i\), completed arbitrarily at earlier indices, give distinct \(F\)-classes in the required \(B_\alpha\)'s. Transversal compactness gives an injection \(\delta\to C\), impossible. Thus \(\eta_\nu=\delta\) for all sufficiently high regular \(\nu<\kappa\).

**Rows and reflection.** Fix \(m,\gamma<\kappa\) with \(m\) a positive cardinal. Pick a successful \(\nu>\max(m,\gamma,\theta)\). Every proper segment of the internal stack listing has external size at most \(\lambda\). In the universe exhaust this segment by \(\theta\) increasing subfamilies, each of size \(<\lambda\). On each subfamily there are fewer than \(\lambda\) column types on the \(\lambda\) positions. Choose \(m\) positions of identical column type. The resulting row of \(m\)-sets belongs to \(N_\nu\) by closure, and every stack of the segment is constant on every sufficiently late entry. This property is absolute. Choice in the target now gives rows for all segments, including the segment through any prescribed stack.

On a deal remove a seat with the largest stack index, then one with the latest threshold for constancy in that row. Break ties by seat number. The two survivors can perform precisely these removals on their visible stacks. Both stacks are constant on the entry at that threshold. One survivor copies the other's bit throughout and the other predicts the complement, so one is correct. This defines the same local rule for every seat. Hence the target has a win at \(\lambda\) between \(\gamma\) and \(j_\nu(\kappa)\). Reflection to \(M\), then agreement on \(V_\kappa\), proves Theorem 1.

**What one cardinal less gives.** Already \(\operatorname{TP}(\kappa,\lambda)\) implies \(2^\lambda=\lambda^+\) by a direct binary coding. If the PCF functions above exist at \((\lambda,\delta)\), ask for a coloring \(g:\theta\times\lambda\to\theta\). Along each graph \(f_\alpha\) the color must be eventually constant, with eventual value \(c_\alpha\). For any pair \(\alpha\ne\beta\) require
\[
       i\ge\max(c_\alpha,c_\beta)\quad\Longrightarrow\quad
       f_\alpha(i)\ne f_\beta(i).
\]
Use characteristic functions of colors, with \(\theta\) Boolean letters per point. Each graph involves the set of \(\theta\) letters per point on its entire graph. At \(x\) of size \(<\kappa\), impose the requirements for exactly those graphs whose whole supports lie in \(x\), including all pairs among them. There are fewer than \(\kappa\) such graphs, since they are distinct and \(|x|^\theta<\kappa\) for infinite \(|x|<\kappa\). The PCF cutoffs for this subfamily permit coloring each disjoint tail by its own cutoff, and filling in the rest arbitrarily. Require also a valid color wherever all the corresponding letters are present. The levels of allowed restrictions are nonempty, thin and downward coherent. A branch gives a global coloring, and the points \((c_\alpha,f_\alpha(c_\alpha))\) would be pairwise distinct, impossible. This argument needs only \(\lambda\) letters despite the \(\delta\) graphs.

The step from this last arithmetic conclusion to the internal rows in Theorem 1 is separate. A model of size \(\lambda\) cannot be closed under all \(\theta\)-sequences from \(\lambda\). Also a tree whose level over \(x\) records decisions for all \(\theta\)-sequences from \(x\) need not be a binary tree on the domain \(x\). The preceding proof makes no such identification.

**Proposition 1A.** With the same \(\kappa,\lambda,\theta\), assume only \(\operatorname{TP}(\kappa,\lambda)\) on the tree side. Suppose that for every \(\zeta<\kappa\) there is an elementary embedding \(j:V\to M\) into a transitive class, with critical point \(\rho\) satisfying \(\zeta<\rho\le\kappa\), \(j(\rho)>\lambda\) and \({}^\rho M\subseteq M\). Then the game conclusion of Theorem 1 holds. In particular, one may take a tall \(\kappa\) or a limit of tall cardinals, with only the indicated local height required. For the tallness terminology see [Hamkins, *Tall cardinals*](https://onlinelibrary.wiley.com/doi/10.1002/malq.200710084).

**Proof.** The tree hypothesis gives a uniform \(\kappa\)-complete ultrafilter \(F\) on \(\kappa\). Indeed one needs only \(2^\kappa<\lambda\) tests and \((2^\kappa)^{<\kappa}=2^\kappa\) formulas to require an ultrafilter containing all tails and preserving intersections of length \(<\kappa\). Every small fragment is realized by a point. Apply the binary tree construction above directly, allowing the arities to range below \(\kappa\).

Fix \(\gamma,m<\kappa\). For embeddings with critical point above \(\max(\gamma,m,\theta)\), an internal \(2^\lambda=\delta\) suffices by the same row and reflection proof. An internal value below \(\delta\) is impossible by closure. If there is no such reflected win, for each \(s<\kappa\) consider an embedding as hypothesized with \(\rho>\max(\gamma,m,\theta,|s|)\). Its internal \(2^\lambda\) exceeds \(\delta\). The PCF input now produces functions \(f^s_\alpha:\theta\to\lambda\), \(\alpha<\delta\), with the stated disjoint-tail property for every external set of at most \(|s|\) indices. This follows because such sets are in the target. Only these sets of functions need to be selected, so there is no use of choice over a proper class.

As before \(C={}^{\kappa}\lambda/F\) has cardinality \(\lambda\). Define
\[
             h_\alpha(i)=[s\longmapsto f^s_\alpha(i)]_F
                     \qquad (i<\theta,\ \alpha<\delta).
\]
For any \(w\subseteq\delta\) of size \(<\kappa\), take cutoffs for its members at all sufficiently large \(s\), with arbitrary defaults earlier. For each \(\alpha\in w\), the cutoff function of \(s\) is constant modulo \(F\) with some value \(c_\alpha<\theta\). For \(\alpha\ne\beta\) in \(w\) and \(i\ge\max(c_\alpha,c_\beta)\), the functions representing \(h_\alpha(i)\) and \(h_\beta(i)\) differ on a measure-one set. Thus the \(h_\alpha\) have disjoint tails on each such \(w\). After identifying \(C\) with \(\lambda\), the preceding \(\lambda\)-letter coloring argument is a contradiction.

### A stationarity test at a smaller height

The next result allows countable cofinality and uses a different extra assumption. It also describes the obstruction to applying the usual proof of Solovay's theorem inside an arbitrary closed target. The basic tightness argument is due to Ketonen and Solovay. See [Goldberg, Theorems 7.2.12 and 7.2.16](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=186) and [Lemma 3.13](https://math.berkeley.edu/~goldberg/Papers/UniquenessOfElementaryEmbeddings.pdf#page=8).

**Lemma 1B.** Let \(\kappa\) be strongly inaccessible, \(\mu>\kappa\) singular strong limit of infinite cofinality \(\theta<\kappa\), and \(\delta=\mu^+\). Suppose \(U\) is a \(\kappa\)-complete uniform ultrafilter on \(\delta\), concentrating on ordinals of cofinality \(<\kappa\), such that every regressive function on \(\delta\) is bounded modulo \(U\). Let \(N\) be a transitive ZFC model with \(\mu,\delta,\kappa\in N\) and closed under \(<\kappa\)-sequences. If some \(f:\delta\to\mu\) in \(N\) has the property that
\[
              \{\alpha<\delta:\operatorname{cf}(\alpha)=\omega,\
                                  f(\alpha)=\xi\}
                  \quad\text{is stationary in the universe for every }\xi<\mu,
\]
then \((2^\mu)^N=\delta\).

**Proof.** The lower bound follows from the presence in \(N\) of every \(\theta\)-sequence from \(\mu\), as before. Assume \((2^\mu)^N>\delta\). Form \(i:N\to L\) by the ultrapower using functions in \(N\) and the trace of \(U\). The ultrapower is well founded by external countable completeness. Put \(s=[\operatorname{id}]\). Uniformity gives \(s\ge\sup i''\delta\), and the regressive-function property gives the reverse inequality by bounding each representative below the identity. Thus \(s=\sup i''\delta\). Since \(N\) contains every external sequence of ordinals of length \(<\kappa\) from its domain, it recognizes the small cofinalities used by \(U\). Hence \(\operatorname{cf}^L(s)<i(\kappa)\).

In \(L\), choose a closed cofinal subset \(Y\) of \(s\) of size \(<i(\kappa)\). The set \(X=\{\alpha<\delta:i(\alpha)\in Y\}\) contains every point of countable cofinality in a club of \(\delta\). In fact \(X\) is unbounded by alternately climbing \(Y\) and \(i''\delta\) and taking a countable supremum. The embedding is continuous at every ordinal of external countable cofinality by closure of \(N\) and \(i(\omega)=\omega\). Thus \(X\) contains all points of countable cofinality among its limit points.

Consequently \(f[X]=\mu\). In \(L\) the set \(Z=i(f)[Y]\) has size \(<i(\kappa)\) and covers \(i''\mu\). Write \(\tau=(\delta^+)^N\), and take in \(N\) an injection \(e:\tau\to{}^\theta\mu\), using the assumed strict inequality. Then
\[
                    \{\beta<i(\tau):i(e)(\beta)\in{}^\theta Z\}
\]
computed in \(L\) contains \(i''\tau\) and has internal size \(<i(\kappa)\). The size bound follows from the inaccessibility of \(i(\kappa)\) there. This is impossible. The ordinal \(i(\tau)\) is regular in \(L\), whereas \(i''\tau\) is cofinal in it, since every representative in \(N\) mapping \(\delta\) into \(\tau\) has bounded range there.

The required \(U\) is available from a fine \(\kappa\)-complete ultrafilter on \(P_\kappa\delta\). For its ultrapower embedding \(j\), take \(U\) derived at \(s=\sup j''\delta\). The seed covering \(j''\delta\) witnesses the small internal cofinality of \(s\), and regularity of \(j(\delta)\) gives \(s<j(\delta)\). Every regressive function evaluated at \(s\) has value below some \(j(\beta)\), \(\beta<\delta\), as required. Applying the lemma with \(N=V\), the stationary partition is available by the usual stationary splitting theorem. In particular this proves external SCH here.

**Corollary 1C.** Suppose in addition to the ultrafilter hypothesis of Lemma 1B there is an embedding \(j:V\to N\) with critical point \(\kappa\), \(j(\kappa)>\mu\), a target closed under \(<\kappa\)-sequences and the partition property of the lemma. Then for each \(0<m<\kappa\) there are unboundedly many singular strong limits of cofinality \(\theta\) below \(\kappa\) with \(W_m\). Apply the lemma to \(N\), then the rows and reflection argument. At \(\theta=\omega\) one may take \(\mu=\beth_\omega(\kappa)\).

For example, a single \(\mu\)-supercompactness embedding suffices for this corollary. Its target contains \(j''\mu\), so it also contains \(j''({}^\theta\mu)={}^{\theta}(j''\mu)\) by closure. Pull back along the image of an injection \(\delta\to{}^\theta\mu\) to obtain \(j''\delta\) as a set in the target. Its order type is \(\delta\) and it has size less than \(j(\kappa)\) there, since \(\mu<j(\kappa)\) and \(j(\kappa)\) is inaccessible in the target. This gives the required fine ultrafilter on \(P_\kappa\delta\). Using the normal fine ultrapower on \(P_\kappa\mu\) as our original embedding, the presence of \(j''\delta\) also gives closure under \(\delta\)-sequences. For a \(\delta\)-list of representatives apply its image only at the indices in \(j''\delta\), evaluate each representative at the identity seed, and reindex in increasing order. Thus even a ground stationary partition of \(\delta\) belongs to the target.

**Limit of the argument.** For an arbitrary \(N\) in Lemma 1B the set \(X\) need not be an element of \(N\). The enumeration of \(X\) used to convert the tightness calculation for the universe into a small cover therefore need not be available as a parameter of \(i\). Closure under \(<\kappa\)-sequences alone has not been shown here to supply the stationary partition.

**A uniform obstruction if the internal power is larger.** Keep the ultrafilter and closure hypotheses of Lemma 1B but drop its partition hypothesis. If \((2^\mu)^N>\delta\), then there are a single club \(C\subseteq\delta\) in the universe and a single cardinal \(\sigma\) of \(N\), \(\kappa\le\sigma<\mu\), with the following property. Put \(X_0=C\cap\{\alpha<\delta:\omega\le\operatorname{cf}\alpha<\kappa\}\). For every function \(g\in N\) with domain \(P_\kappa\delta\), the image \(g[P_\kappa X_0]\) contains no set \(A\in N\) of internal cardinality at least \(\sigma\). In particular \(X_0\) itself contains no such set.

To prove this, take \(i,Y,X\) from the proof. Continuity of \(i\) holds at all the cofinalities displayed for \(X_0\), so the club of limit points of \(X\) works for \(C\). The set \(P_\kappa\delta\) of \(N\) is the actual one. For \(z\in P_\kappa X_0\) we have \(i(z)=i''z\subseteq Y\), whence \(i(g)(i(z))\) belongs to the internally small set \(i(g)[\mathcal P(Y)]\) in \(L\). Here \(\mathcal P(Y)\) is computed in \(L\), and \(Y\) and its subsets have internal size \(<i(\kappa)\).

If the bound fails, take in \(N\) an increasing sequence of cardinals \(\mu_j<\mu\) cofinal in \(\mu\), of length \(\theta\). In the universe choose \(g_j,A_j\) as above with \(|A_j|^N\ge\mu_j\), and in \(N\) choose maps \(p_j:A_j\to\mu_j\) onto. The entire sequence of these data belongs to \(N\) by closure. In \(L\) take the union, over \(j<\theta\), of the images under \(i(p_j)\) of the small sets \(i(g_j)[\mathcal P(Y)]\cap i(A_j)\). This union belongs to \(L\), has size \(<i(\kappa)\) there, and covers \(i''\mu\). The continuity contradiction at \(i(\tau)\) in Lemma 1B applies. Singletons, using a fixed function that returns the element of a singleton input, give the claim for \(X_0\) itself. The bound may be raised to \(\kappa\).

In particular, in this situation there is a \(\sigma<\mu\) such that no partition in \(N\) into \(\sigma\) sets on \(\delta\) has all its sets meeting the displayed cofinalities stationarily in the universe. Indeed the function sending a singleton to its cell index would violate the image obstruction. The same \(\sigma\) works for all the functions and partitions.

## 2. What forcing a loss requires of small submodels

Let \(V\subseteq W\) be transitive ZFC models with the same ordinals. Use the standard observation that if \(\mu\) is an infinite strong limit and \(2^\mu=\mu^+\), the segment and row argument in Section 1 gives \(W_m(\mu)\) for all \(0<m<\mu\). A strategy at \(\mu\) works at all larger lengths by ignoring extra positions.

**Theorem 2.** Suppose \(W\) sees an inaccessible \(\kappa\) with \(\neg W_3(\kappa)\), and \(V\) satisfies GCH below \(\kappa\). At every singular strong limit \(\lambda<\kappa\) of \(W\), putting \(\rho=\operatorname{cf}^W\lambda\), there are \(2^\lambda\) many functions \(f:\rho\to\lambda\) in \(W\) such that
\[
                  \operatorname{ran}f\nsubseteq A
                    \quad\text{for every }A\in V\cap[\lambda]^{<\lambda}.
\]
In fact one can choose the functions pairwise eventually different, each eventually outside every such \(A\).

**Proof.** Cardinality of \(\lambda\) in \(W\) implies cardinality in \(V\). For a ground subset of \(\lambda\), having size \(<\lambda\) is absolute in this situation, since any ground bijection from \(\lambda\) would persist. There are at most \((\lambda^+)^W\) ground subsets of \(\lambda\), even if the old successor has collapsed. In \(W\) take an increasing cofinal sequence \(\langle\lambda_i:i<\rho\rangle\) in \(\lambda\) and injections \(e_i:\mathcal P(\lambda_i)\to\lambda\). For \(X\subseteq\lambda\) let \(f_X(i)=e_i(X\cap\lambda_i)\). Distinct \(X\)'s give eventually different functions. For any fixed small \(A\), at most
\[
              2^\rho\cdot\max(2,|A|)^\rho<\lambda
\]
of these functions hit \(A\) unboundedly often. Indeed the set of those indices and the values there determine \(X\) by taking a union of decoded restrictions. Deleting these exceptions over all ground \(A\) removes at most \(\lambda^+\) functions, while \(2^\lambda>\lambda^+\) by the game hypothesis. This proves both conclusions. The codes only need to exist in \(W\).

**Master conditions.** Now take \(W=V[G]\) by a forcing \(\mathbb P\) with a condition \(p\) forcing the hypotheses about \(\kappa\). For each \(\alpha<\kappa\) fix names below \(p\) for a singular strong limit \(\lambda_\alpha\in(\alpha,\kappa)\) of cofinality \(\omega\) and a function \(f_\alpha:\omega\to\lambda_\alpha\) as in the first conclusion. Such cardinals can be obtained by the first \(\omega\) beth steps starting above \(\alpha\). Include the sequences of names among the parameters of a sufficiently large \(H_\Omega^V\).

Let \(M\prec H_\Omega^V\) contain these data, let \(\mu=|M|^V<\kappa\), and suppose \(q\le p\) forces \(M[\dot G]\cap\mathrm{Ord}\subseteq M\). This is the only consequence of masterhood used. Then
\[
                        M\cap\kappa\subseteq\mu.
\]
Indeed if \(\alpha\in M\cap\kappa\) is at least \(\mu\), then \(q\) forces \(f_\alpha(n)\in M\) for each \(n\), since the names for its coordinates can be taken in \(M\). In any extension containing \(q\), the ground set \(M\cap\lambda_\alpha\) has ground size at most \(\mu<\lambda_\alpha\) and covers the range, impossible.

This argument covers varying \(\mu\). In particular no forcing proper on a stationary collection of countable models works, nor does any analogous stationary collection of fixed size \(\mu<\kappa\), since the models containing \(\mu\) as an element form a club. Even for varying sizes, closing a model under a new parameter \(\alpha\in[\mu,\kappa)\) and taking its Skolem hull precludes a master for that hull. Consequently, if \(\mu\subseteq M\), a master requires \(M\cap\kappa=\mu\). Models with exactly this trace need a different argument.

**A second obstruction at ordinal traces.** Work on a cone factoring through an intermediate extension \(V[H]\) by a forcing of size at most \(\mu\) in \(V\), where \(\mu\le\kappa\) is inaccessible in the final extension. Suppose \(V\) has GCH at \(\mu\) and every bounded subset of \(\mu\) in the final extension already belongs to \(V[H]\). Then a final loss requires at least \(2^\mu\) fresh subsets of \(\mu\) over \(V[H]\), each of whose proper initial segments is old. Indeed there are at most \((\mu^+)^V\) old subsets by counting names as subsets of \(\mu\times\mathbb P_0\), where \(\mathbb P_0\) is the initial forcing. In the extension this upper bound is at most \(\mu^+\). A loss implies \(2^\mu>\mu^+\). In particular the quotient must fail the \(\mu\)-approximation property, since every member of \([\mu]^{<\mu}\) from the intermediate model is bounded. Even the weaker property that no fresh subset of \(\mu\) is added would be enough for a win. For the standard approximation terminology and the importance of hypotheses on the quotient see [Cox and Krueger, §§2–4](https://arxiv.org/pdf/1406.3306).

**The weak compactness ideal.** If the final weak compactness ideal on \(\kappa\) is generated by the ground ideal, every new club contains a ground unbounded set. Indeed its complement belongs to the final ideal and is contained in one ground null set. As a result every new \(f:\kappa\to\kappa\) is pointwise bounded by an old function. Use the club of ordinals closed under \(f\), and take the next point of its ground unbounded subset above each argument. For an example of a preservation theorem with this ideal conclusion see [Cody and Sakai, Theorem 3](https://arxiv.org/pdf/1707.08506#page=10). Such pointwise bounding does not itself give a uniform bound on the *sizes* of the sets of options below. Ordinary progressive iterations with a small initial forcing and a tail adding no countable sequences of ordinals already fall under Theorem 2. Every countable set of ordinals then has a ground cover of size at most the maximum of \(\omega\) and the size of the initial forcing, by deciding its entries with antichains. Apply the theorem at a larger singular strong limit of countable cofinality.


**A Cohen stage cannot preserve this generation statement.** Suppose some intermediate model adds a Cohen subset of \(\kappa\) by partial functions \(\kappa\times\kappa\to2\) of size \(<\kappa\), with \(\kappa\) regular there. The least location of a one on row \(i\) defines \(f(i)\) on all \(i<\kappa\). Given any intermediate-model bound \(g:\kappa\to\kappa\), any condition and any prescribed lower bound on \(i\), take a fresh row above this bound. Put zeros through \(g(i)\) on it and a one at \(g(i)+1\). Thus \(f\) exceeds \(g\) unboundedly often. In particular it escapes every original ground function. This fact about fixed functions is absolute through later forcing. If the final \(\kappa\) is weakly compact, its weak compactness ideal therefore cannot be generated by the original ground ideal. The proof applies to the usual product of any positive number of Cohen copies by projection to one copy. It distinguishes preservation of weak compactness itself from the ideal generation conclusion.

A slightly sharper diagnostic is useful. Given any function \(F:\kappa\to\mathcal P(\kappa)\) in the extension with each \(F(i)\) containing a club, apply the same ideal argument to the diagonal intersection of the clubs. One ground unbounded set \(S\) then satisfies \(S\setminus(i+1)\subseteq F(i)\) for every \(i<\kappa\). This condition can be tested simultaneously on arbitrarily chosen \(\kappa\) names for clubs.

### An obstruction for all forcings with the \(\kappa\)-chain condition

A different argument covers arbitrary-sized forcings with no antichain of size \(\kappa\). No assumption on a quotient, side models or preservation of an ideal is needed. For context, Solovay's bound for the size of a Suslin algebra in the countably distributive ccc case is recorded in [Jech, *Distributive laws*, Theorem 18](https://euclid.colorado.edu/~monkd/monk48.pdf#page=32). The argument here works with names and allows the forcing to add bounded subsets of \(\kappa\).

**Proposition 2A.** Let \(\kappa\) be regular and infinite, \(\lambda\ge\kappa\) a cardinal, and \(\mathbb P\) a \(\kappa\)-cc forcing with \(\Vdash 2^{<\kappa}\le\check\lambda\). Then
\[
             \Vdash 2^\kappa\le\bigl(\lambda^\kappa\bigr)^V.
\]
In particular, if the forcing keeps \(\kappa\) inaccessible, take \(\lambda=\kappa\). Since \((\kappa^\kappa)^V=(2^\kappa)^V\) and the chain condition preserves cardinals at least \(\kappa\), \(2^\kappa\) is unchanged. If GCH holds at \(\kappa\) in the ground this gives \(W_m(\kappa)\) for every \(0<m<\kappa\).

**Proof.** Pass to the complete Boolean algebra \(B\) of the forcing. Write names for subsets of \(\gamma\) as functions \(\gamma\to B\) giving the Boolean values of membership. For \(\gamma<\kappa\) fix names \(D_{\gamma i}\) for \(i<\lambda\) forced collectively to list all subsets of \(\gamma\). Take a sufficiently large \(H_\Omega\), and \(N\prec H_\Omega\) containing \(B\), \(\kappa\), \(\lambda\), and this array, with \(\lambda\subseteq N\), \(|N|=\lambda^\kappa\) and \({}^\kappa N\subseteq N\). Such an \(N\) is obtained by closing under Skolem functions and \(\kappa\)-sequences in \(\kappa^+\) stages.

Put \(A=N\cap B\). This is a complete subalgebra of \(B\). Indeed the join of any family in \(A\) equals the join of a subfamily of size \(<\kappa\), by taking a maximal antichain of nonzero elements below members of the family. Such a subfamily belongs to \(N\) by closure. For \(d\in B\), write \(\pi(d)\) for the least element of \(A\) above \(d\). Every nonzero \(a\in A\) below \(\pi(d)\) meets \(d\) nontrivially, since otherwise \(\pi(d)\setminus a\) would be a smaller upper bound in \(A\).

For any name \(Z\subseteq\kappa\) let \(v_{\gamma i}(Z)\) be the Boolean value that \(i\) is the **first** index with \(Z\cap\gamma=D_{\gamma i}\). The nonzero entries of each row are disjoint and their join is one.

Suppose some \(b>0\) forces a name \(X\subseteq\kappa\) to differ from every subset name belonging to \(N\). Form the matrix
\[
          a_{\gamma i}=\pi\bigl(b\wedge
                 v_{\gamma i}(X)\bigr)
          \qquad(\gamma<\kappa,\ i<\lambda).
\]
Each entry lies in \(A\). Before projection, each row has fewer than \(\kappa\) nonzero entries by the chain condition. Projection sends zero to zero. Thus at most \(\kappa\) entries in the whole matrix are nonzero, and closure places the list of those entries with their indices in \(N\). Hence the full matrix lies in \(N\). The statement that some \(b'>0\) below \(\pi(b)\) and some name \(Y\) for a subset of \(\kappa\) satisfy
\[
       b'\wedge v_{\gamma i}(Y)\le a_{\gamma i}
                         \quad(\gamma<\kappa,\ i<\lambda)
\]
has witnesses \(b,X\). All its parameters lie in \(N\), including \(\pi(b)\). Boolean equality is a meet of coordinatewise Boolean equivalences, and the least-index test uses further Boolean operations, so this is a statement in \(H_\Omega\) about the listed parameters. By elementarity take \(b',Y\in N\) witnessing it. In particular \(b\wedge b'>0\).

The latter condition forces \(X\ne Y\). By the \(\kappa\)-chain condition and regularity a maximal antichain deciding the first disagreement bounds it below some fixed \(\gamma<\kappa\). Take \(i<\lambda\) with
\[
               c=b'\wedge v_{\gamma i}(Y)>0.
\]
This is possible because the row lists all subsets. Now \(c\in A\) and \(c\le a_{\gamma i}\), so \(c\) has nonzero meet with \(b\wedge v_{\gamma i}(X)\). This contradicts the fixed bound on disagreement. Thus the names in \(N\) suffice.

### Strong master conditions at two sizes

Here the small models can have \(M\cap\kappa=|M|\), the remaining case of the first master-condition argument. The proof adapts the reduction and quotient methods of [Cox and Krueger, especially §§2 and 4](https://arxiv.org/pdf/1406.3306#page=7). We give the direct argument because of the varying sizes and the local hypotheses.

**Proposition 2B.** Let \(\kappa\) be regular uncountable and assume ground GCH at \(\kappa\). Suppose \(\mathbb P\) forces that \(\kappa\) remains regular and \(2^{<\kappa}\le\kappa\). Let \(N\prec H_\chi\) be sufficiently large in rank, with \(\mathbb P\in N\), \(\kappa+1\subseteq N\), and \(|N|=\kappa\). Put \(R=N\cap\mathbb P\). Assume the following.

1. There is a strongly \(N\)-generic condition \(q\).
2. Whenever \(u\in R\) and \(r,s\in\mathbb P\) are pairwise compatible, they have a common extension.
3. For every \(p\le q\) and every name \(X\) for a subset of \(\kappa\), there is an elementary model \(M\) of sufficiently large rank and of size \(<\kappa\) containing \(\mathbb P,N,R,p,X,\kappa\), and a strongly \(M\)-generic condition \(r\le p\). It suffices to require this for names coded as subsets of \(\kappa\times\mathbb P\).

Then \(q\Vdash 2^\kappa=\kappa^+\). In particular these hypotheses preclude a loss if \(\kappa\) remains inaccessible. The third hypothesis follows from strong properness on a stationary set of models of sizes \(<\kappa\). Neither the large master nor the small masters need be compatible with all conditions in their respective models.

**Proof.** Use the reduction formulation of strong genericity. A reduction of \(s\) to \(R\) is a \(u\in R\) such that every extension of \(u\) in \(R\) is compatible with \(s\). Strong \(N\)-genericity of \(q\) says that each \(s\le q\) has a reduction, and analogously for \(M\).

For any generic filter \(G\) containing \(q\), \(H=G\cap R\) is generic over the ground for \(R\). Indeed every ground dense subset of \(R\) is predense below \(q\) by reductions. Compatibility in \(R\) agrees with compatibility in \(\mathbb P\) by elementarity. For \(x,y\in H\), meet the dense subset of \(R\) of conditions which, for each of \(x,y\), either extend it or are incompatible with it. The resulting member of \(H\) extends both, proving directedness. Also if \(s\in G\) and \(s\le q\), some reduction of \(s\) lies in \(H\). Indeed the reductions together with the members of \(R\) incompatible with \(s\) form a dense subset of \(R\). Below any \(w\in R\) compatible with \(s\), take a reduction of a common extension of \(s,w\). The reduction is compatible with \(w\), so refine it below \(w\) inside \(R\).

All bounded subsets of \(\kappa\) in the final extension belong to \(V[H]\). Choose in \(N\) a name for an array listing all subsets of each \(\gamma<\kappa\) by \(\kappa\) indices. Each individual entry is a name in \(N\), since every ordinal below \(\kappa\) belongs to \(N\). For each membership question about that entry a dense set in \(\mathbb P\) of deciding conditions belongs to \(N\). Its intersection with \(R\) is dense in \(R\) by elementarity, so the entry is recovered using \(H\).

Suppose \(p\le q\) forces \(X\subseteq\kappa\) to differ from the evaluation by \(H\) of every ground \(R\)-name for a subset of \(\kappa\). It is enough here to quantify over subsets of \(\kappa\times R\). The following fact holds for every \(d\le p\). There are \(s,t\le d\) forcing opposite decisions about some \(\alpha<\kappa\) and having a **common reduction** \(u\in R\). Otherwise, for \(G\) containing \(d\), recover \(X\) from \(H\) by taking, at each \(\alpha\), the decision of any \(s\le d\) with a reduction in \(H\). Such deciding conditions exist by taking one in \(G\). Opposite decisions would give a common reduction by taking a common extension of the two reductions in \(H\), so this prescription is well defined, a contradiction.

Now choose \(M,r\) by hypothesis 3, and take \(\gamma<\kappa\) strictly above \(M\cap\kappa\). Strengthen \(r\) so that it forces \(X\cap\gamma=Y[H]\) for one fixed ground \(R\)-name \(Y\), using the bounded-subset conclusion. The strengthened \(r\) is still strongly \(M\)-generic. Choose its reduction \(d\in M\cap\mathbb P\), refining by \(p\) so \(d\le p\). This is possible since \(d\) is compatible with \(r\le p\) and both \(d,p\) belong to \(M\).

By the preceding fact and elementarity take \(s,t,\alpha,u\) in \(M\) witnessing that fact for \(d\). In particular \(\alpha<\gamma\). In \(M\) take common extensions of \(s,u\) and of \(t,u\). Both extend \(d\), so both are compatible with \(r\). Take a reduction to \(R\) of a common extension of \(r,u\), refine it below \(u\), and extend it in \(R\) to a condition \(v\) deciding \(\alpha\in Y\). This \(v\) is compatible with \(r\) by its construction, and with each of \(s,t\) since it extends their common reduction. Hypothesis 2 now amalgamates \(v,r,s\) and separately \(v,r,t\). Both amalgamations must give \(X\) the same bit at \(\alpha\), namely the bit decided by \(v\) for \(Y\), which is impossible.

Consequently \(q\) forces every subset of \(\kappa\) to be in \(V[H]\). There are at most \((2^\kappa)^V\) ground names coded as subsets of \(\kappa\times R\). By ground GCH this is at most the final \(\kappa^+\), as required.

**Corollary 2C.** Let \(\mathbb P\) have the \(\kappa^+\)-chain condition, and suppose any three pairwise compatible conditions have a common extension. Assume it is strongly proper on a stationary set of elementary models of sizes \(<\kappa\). If \(\mathbb P\) forces \(\kappa\) to remain regular uncountable and \(2^{<\kappa}\le\lambda\) for a ground cardinal \(\lambda\ge\kappa\), then
\[
                  \Vdash 2^\kappa\le(\lambda^\kappa)^V.
\]
In particular such forcing keeping \(\kappa\) inaccessible preserves \(2^\kappa\), and over GCH at \(\kappa\) gives \(W_m(\kappa)\) for all \(0<m<\kappa\). This conclusion does not assume a separate master at size \(\kappa\).

**Proof.** Repeat Proposition 2B with \(|N|=\lambda^\kappa\), \({}^\kappa N\subseteq N\) and \(\lambda+1\subseteq N\), taking listings indexed by \(\lambda\). The proof up to the counting of names did not use \(|N|=\kappa\). The larger \(N\) supplies its own strong genericity. Indeed \(R=\mathbb P\cap N\) preserves compatibility and incompatibility by elementarity. Every maximal antichain of \(R\) has size at most \(\kappa\), hence belongs to \(N\) by closure and is maximal in \(\mathbb P\) by elementarity. Therefore every condition has a reduction to \(R\). Otherwise the members of \(R\) incompatible with it would contain a maximal antichain of \(R\).

Strong properness on the stated stationary family gives the small master for every required set of parameters. Here stationarity is on the elementary submodels of a sufficiently large \(H_\Theta\), with \(\Theta\) taken large enough for \(N\) itself, or one can use the parameter-by-parameter condition 3 of Proposition 2B with this \(N\). Thus every final subset of \(\kappa\) is in the extension by \(R\). There are at most \((\lambda^\kappa)^V\) nice \(R\)-names for these subsets, since each is coded by \(\kappa\) antichains of size at most \(\kappa\) and \(|R|\le(\lambda^\kappa)^V\). This proves the estimate.

**Limit of Corollary 2C.** The triple condition cannot simply be omitted from the regular-cardinal statement. Starting with \(2^\omega=\omega_1\) and \(2^{\omega_1}=\omega_2\), the coherent adequate set example in [Cox and Krueger, Proposition 5.2](https://arxiv.org/pdf/1406.3306#page=13) is strongly proper and \(\omega_2\)-cc, preserves CH, and adds an \(\omega_1\)-Kurepa tree with \(\omega_3\) distinct branches. Coding branches by subsets of \(\omega_1\) gives \(2^{\omega_1}\ge\omega_3\). This witnesses the failure of the broader assertion for \(\kappa=\lambda=\omega_1\). It leaves open whether the added requirement of inaccessibility, or weak compactness, allows omitting the triple condition.

## 3. A positive criterion from localization

For the usual localization numbers and generalized Sacks property see [van der Vlugt, §§1–2](https://arxiv.org/pdf/2203.03256). We use the convention that at index \(i\) a slalom of width \(h\) allows at most \(h(i)\) possible ordinal values. A slalom catches a function if the function takes allowed values for all sufficiently large indices.

**Theorem 3.** Suppose \(K\) is strongly inaccessible and some \(h:K\to K\) admits at most \(K^+\) slaloms catching every member of \({}^K K\). Then \(W_m(K)\) holds for every cardinal \(0<m<K\), without any restriction on \(2^K\).

More generally let \(K\) be an infinite strong limit, \(\rho=\operatorname{cf}K\), and \(h:\rho\to K\). Given a positive integer \(d\), suppose at most \(K^{+d}\) slaloms of these widths catch all functions \(\rho\to K\). For \(n\) players, the deterministic guarantee is at least \(\lfloor(n-d-1)_+/2\rfloor\) at every \(0<m<K\). For \(k\) positive and finite, the supremum of worst-deal average scores over finite nonempty lists of strategies is at least
\[
                 \min(n,d+1)2^{-k}+(n-d-1)_+/2.
\]
Thus as in *Fairness across cardinals*, the upper estimate on all lists at \(d+1\) players, if available, gives the exact list value. For \(n>d+1\), freeze the extra stacks up to independent complementation. Apply the estimate on the first \(d+1\) seats to the combined list of all orientations. Averaging over the orientations then gives at most \(1/2\) on each extra seat by pairing the two orientations of its own stack. In particular a model fair for arbitrarily large finite teams must have every one of these covering numbers strictly above \(K^{+\omega}\).

**Proof.** Fix a nondecreasing cofinal sequence of infinite cardinals \(a_i<K\) for \(i<\rho\) when \(K>\omega\). For \(K=\omega\) take \(a_i=i+1\). Choose sizes \(b_i<K\) sufficiently large that
\[
               2^{a_i\cdot |h(i)|}\cdot c < b_i,
\]
where \(c\ge m\) is any fixed positive cardinal below \(K\). Select disjoint \(b_i\)-blocks of positions on \(K\). Encode a binary stack by the function \(i\mapsto\) the code below \(K\) of its restriction to block \(i\), possible by the strong limit property. Label the stack by the index of a catching slalom and also remember a starting index of capture.

For \(n>d+1\), remove a seat of largest slalom index. Using this maximum, relabel the inclusive initial segment injectively into \(K^{+(d-1)}\). Repeat \(d\) times in all, breaking ties by seat number. The relabeled surviving indices are now below \(K\). Fix an increasing exhaustion of \(K\) by sets of size at most \(a_i\), indexed by \(i<\rho\). Every survivor has a least stage after which both its relabeled index belongs to the exhaustion and its slalom catches its stack. Remove a final seat with largest such stage \(i\). Every actual survivor can reconstruct the entire procedure looking only at the others.

The inverses of the successive injections give at most \(a_i\) possible original slalom labels for survivors. In block \(i\) these allow at most \(a_i\cdot |h(i)|\) binary words in total. There are \(c\) positions with identical columns on all these words by the displayed bound. Every survivor is constant on them. Pair survivors in seat order, predicting equality versus inequality, to obtain the deterministic lower bound. Smaller teams require no guarantee beyond zero.

For a finite lottery use arbitrarily large finite \(c\ge k\). Each seat uses a uniformly random \(k\)-subset of its own computed \(c\)-set and guesses a uniformly random constant bit throughout. This is a finite list by using offsets in the ordered \(c\)-set. Each survivor succeeds with probability \(1/2\). For every other seat, if the fraction of ones is \(t\), comparison with sampling with replacement gives success probability at least
\[
                 \frac{t^k+(1-t)^k}{2}-\binom{k}{2}/c
                         \ \ge\ 2^{-k}-\binom{k}{2}/c .
\]
Let \(c\) tend to infinity. For small teams simply average all words on fixed positions. This proves the bounds.

For the strict inequality at \(K^{+\omega}\), the least size of a catching family, when it exists, has cofinality greater than \(\rho\). Otherwise split a smallest family into \(\rho\) subfamilies of strictly smaller size. At coordinate \(i\) encode a tuple from \({}^{i+1}K\) by an ordinal below \(K\), possible since \(K^{|i+1|}=K\). For each \(j<\rho\), project all the slaloms from subfamily \(j\) onto coordinate \(j\) of these tuples for \(i\ge j\), ignoring invalid codes. Choose \(f_j\) escaping every such projected slalom. Combining \((f_j(i):j\le i)\) into the code at \(i\) escapes the original family, a contradiction. The bound for \(d\) excludes fairness for all team sizes by taking \(n=d+2\) and \(k=2\).

**Application to forcing.** In a ground with GCH at \(\kappa\), there are only \(\kappa^+\) ground slaloms on \(\kappa\) of a prescribed width. Hence any forcing keeping \(\kappa\) inaccessible and having the generalized \(h\)-Sacks property at \(\kappa\), even with many new subsets, gives all the wins of Theorem 3. In fact a fixed common width is needed only on an unbounded ground set of indices, since one may code the stack blocks there and ignore other indices. A negative solution preserving the generated weak compactness ideal over such a ground would therefore have to combine pointwise bounding with failure of every such localization estimate.

**A filter version.** For regular inaccessible \(K\), the same conclusion holds if capture is required on a member of a uniform \(K\)-complete filter \(\mathcal F\) with a base of size at most \(K^{+d}\), in place of an eventual tail. Pair each slalom label with a base member witnessing capture. There are still at most \(K^{+d}\) labels. At the final stage \(i\), intersect the at most \(a_i<K\) base members attached to the surviving candidate labels, and take a coordinate \(j\ge i\) in the intersection. Use block \(j\), where \(a_j\ge a_i\). The same counting argument applies. In the ideal generation setting of Section 2 with GCH at \(K\) in the ground, the dual of the final weak compactness ideal has a base of size at most \(K^+\). Thus it would suffice to have this weaker form of capture with the dual filter. This criterion is stated directly for that filter and needs no identification with capture modulo bounded sets.

There is a related sufficient hypothesis even for \(m=K\). Suppose a uniform \(K\)-complete ultrafilter on \(K\) has a base of size at most \(K^+\). Give each stack the label of a base element on which it is constant. After two rank removals as above, intersect the \(<K\) remaining candidate base elements. The whole intersection has cardinality \(K\) and both survivors are constant on it. This gives \(W_K(K)\).

## 4. A conditional preservation result and exact thresholds

For \(s,k\ge1\) let \(D_{s,k}(K)\) say every finite nonempty list of strategies on \(s\) players with \(k\) guesses has a deal of average score at most \(s2^{-k}\). Write \(D_s(K)\) for all finite \(k\). These statements pass to fewer players by adjoining dummy players who cycle uniformly through all words on fixed positions.

**Theorem 4.** Let \(\kappa\) be weakly compact, let \(s\ge2\) be finite and suppose \(D_s(K)\) for all infinite \(K<\kappa\). Assume that adding one Cohen subset of \(\kappa\) preserves weak compactness. Then a forcing preserving \(V_\kappa\) and weak compactness gives
\[
       2^\kappa=\kappa^{+(s-1)},\qquad
       \sup\{t:D_{t,k}(\kappa)\}=s\quad(k\ge2).
\]
For \(s\ge3\) this includes \(\neg W_3(\kappa)\). If adding one Cohen subset preserves every old weakly compact positive set, the forcing preserves every such positive set too. If \(D_s(K)\) below \(\kappa\) holds simultaneously for every finite \(s\), there is also a version giving all of them at \(\kappa\).

**Preparation at the top.** First force with
\[
              C=\operatorname{Fn}_{<\kappa^+}(\kappa^+,2^\kappa)
\]
using the old ordinals. It is \(<\kappa^+\)-closed and its union is onto the old power cardinal. Thus \(2^\kappa=\kappa^+\) in the intermediate model, without adding a subset of \(\kappa\) or changing weak compactness. This forcing can be omitted if the equation holds initially.

Write \(A=\operatorname{Add}(\kappa,1)\). The collapse leaves \(A\) unchanged, and \(C*A\) is equivalent to the product of the two ground orders. Over the \(A\)-extension, \(C\) adds no sequences of ordinals of length at most \(\kappa\). For completeness, given a name for one ordinal and a lower bound on the two coordinates, strengthen the \(C\)-part successively to secure decisions along a maximal antichain in \(A\) below its starting condition. At each stage extend any \(A\)-condition incompatible with all previous choices, together with the current \(C\)-part, to a deciding pair. The process ends by the \(\kappa^+\)-chain condition of \(A\). Take the common \(C\)-strengthening, leaving an \(A\)-name for the ordinal. Repeat for \(\kappa\) many entries by closure. Therefore over the \(C\)-extension, one Cohen subset still preserves the stated weak compactness conclusions, since the final model and the \(A\)-extension have identical subsets of \(\kappa\).

**Many copies.** In the prepared model, \(\operatorname{Add}(\kappa,T)\) for any nonzero cardinal \(T\) is \(<\kappa\)-closed and \(\kappa^+\)-cc. A name for any subset of \(V_\kappa\) uses at most \(\kappa\) coordinates, by antichains and \(|V_\kappa|=\kappa\). The subforcing on a nonempty set of at most \(\kappa\) coordinates is isomorphic to \(A\). A failure of weak compactness of \(\kappa\), or of positivity of an old set \(S\), has a witness consisting of a predicate on \(V_\kappa\) and a \(\Pi^1_1\) sentence true at \(\kappa\) and false at each relevant \(\alpha\in S\), using \(S=\kappa\) for the first case. The predicate lies in such a subextension. Truth at \(\kappa\) descends by universal second-order quantification over a fixed \(V_\kappa\). Failures at \(\alpha<\kappa\) descend because no new subsets of \(V_\alpha\) are added by the remaining coordinates. This contradicts the one-copy hypothesis.

**Scores.** For finite \(s\) take \(T=\kappa^{+(s-1)}\) in the prepared model. We have \(T^\kappa=T\) by induction from \(2^\kappa=\kappa^+\), using bounded ranges at the successive regular cardinals. Counting names and the distinct generic copies gives \(2^\kappa=T\). The inaccessible case of the Cohen lemma in *Fairness across cardinals*, Section 3, applied to \(\operatorname{Fn}_{<\kappa}(T,2)\), gives \(D_s(T)\), hence \(D_s(\kappa)\). Theorem 3 applied with singleton slaloms listing all \({}^\kappa\kappa\) functions has \(d=s-1\). At \(n=s+1\) it gives a strict list improvement over fair for every \(k\ge2\). This is the asserted exact threshold. For \(s\ge3\), freeze the fourth stack up to complementation and apply \(D_{3,3}\) to the two induced strategies on the first three players. Averaging the orientations bounds the total by \(3/8+1/2<1\), ruling out a guaranteed winner.

For all finite \(s\) at once, take any \(T\ge\kappa^{+\omega}\). The same Cohen lemma applies separately to each \(s\). No exact computation of \(2^\kappa\) is needed in this case.

**Why the preparation assumption matters.** Stronger preparations can themselves force a positive answer. For example, a strongly unfoldable \(\kappa\) which remains strongly unfoldable under every \(<\kappa\)-closed, \(\kappa^+\)-preserving forcing has winning singular strong limits unbounded below it, for every fixed \(m<\kappa\). Use the [embedding formulation in Benhamou and Switzer, Definition 4.13](https://arxiv.org/pdf/2511.07411#page=16) and the [Hamkins–Johnstone indestructibility theorem](https://jdh.hamkins.org/indestructiblestrongunfoldability/). Choose a singular strong limit \(\lambda>\kappa\) and force \(2^\lambda=\lambda^+\) by the same collapse at \(\lambda\). This preserves \(V_\kappa\), \(\kappa^+\) and strong unfoldability. In the extension choose a transitive \(\kappa\)-model \(M\) containing \(V_\kappa\) as an element and correct on that rank, and a strong unfoldability embedding \(j:M\to N\) with critical point \(\kappa\), \(j(\kappa)>\lambda+\omega\) and \(V_{\lambda+\omega}\subseteq N\). The winning strategy at \(\lambda\), all stacks and its verification belong to that rank, so \(N\) sees a win below \(j(\kappa)\) above any given \(\gamma<\kappa\). Elementarity reflects it below \(\kappa\), and the collapse preserved all the lower games. Thus this particular strong unfoldability preparation cannot supply Theorem 4's lower fairness hypothesis for \(s\ge3\).

## 5. An obstruction using partitions modulo an ideal

This obstruction concerns how old antichains decide new binary partitions. It gives a win for as many as \(\kappa\) guesses and does not require a complete ultrafilter.

**Theorem 5.** Let \(\kappa\) be strongly inaccessible, and \(I\) a normal proper ideal containing the bounded sets on \(\kappa\). Assume \(\{\beta<\kappa:\operatorname{cf}\beta>\sigma\}\) is \(I\)-positive for every \(\sigma<\kappa\). The weak compactness ideal on a weakly compact \(\kappa\) has this property since the inaccessibles belong to its dual filter. Suppose the following two conditions hold.

1. A family \(\mathcal N\subseteq I\) of size at most \(\kappa^+\) is cofinal under inclusion.
2. There are at most \(\kappa^+\) maximal antichains in \(\mathcal P(\kappa)/I\), each of size at most \(\kappa\), in a specified family \(\mathcal A\) with this property. For each \(X\subseteq\kappa\), some antichain in \(\mathcal A\) refines the split into \(X\) and its complement modulo \(I\). In other words each of its cells lies, modulo \(I\), on one side or the other.

Then \(W_\kappa(\kappa)\) holds.

**Proof.** Choose representatives \(B^\xi_i\), \(i<\tau_\xi\le\kappa\), for each antichain \(\xi\) in the family. Maximality and \(\kappa\)-completeness imply
\[
     \{\beta<\kappa:\text{there is no }i<\min(\beta,\tau_\xi)
          \text{ with }\beta\in B^\xi_i\}\in I.
\]
Indeed this set meets each fixed \(B^\xi_i\) only below \(i+1\). On its complement define \(r_\xi(\beta)\) to be the least such \(i\). Thus \(r_\xi\) is regressive there.

For a stack \(X\), choose \(\xi\) refining its split and, for each \(i\), choose the bit \(b_i\) on whose side \(B^\xi_i\) lies modulo \(I\). The errors on cell \(i\) form a set \(E_i\in I\). Normality puts the diagonal union \(\{\beta:\exists i<\min(\beta,\tau_\xi),\ \beta\in E_i\}\) in \(I\). Together with the exceptional set of the preceding display it lies in some \(N\in\mathcal N\). The stack label is \((\xi,N)\), with no need to include the bits. Outside \(N\) the bit of \(X\) at \(\beta\) is \(b_{r_\xi(\beta)}\).

Order the labels in order type at most \(\kappa^+\). Remove a maximum, inject the inclusive initial segment into \(\kappa\), and remove a maximum of the new ranks, as in Theorem 3. Fewer than \(\kappa\) candidate labels remain. Discard the union of their exceptional sets. All their regressive maps are simultaneously constant on some set of size \(\kappa\). To see this, enumerate the maps in length \(\sigma<\kappa\) and choose a coding of \({}^{\sigma}\kappa\) into \(\kappa\). On a club of closure points, every tuple bounded strictly below the point has code below it, since \(|{}^{\sigma}\alpha|<\kappa\) for every \(\alpha<\kappa\). Intersect this club with the points of cofinality greater than \(\sigma\) and delete the exceptional sets. The result is \(I\)-positive. At every such point the tuple is bounded strictly below the point, so pressing down on its code gives a positive constant fiber. The survivors are both constant on the selected set, so equality versus inequality gives the win.

**Consequences for a ground ideal.** Suppose \(\kappa\) is weakly compact in \(V\subseteq W\), \(2^\kappa=\kappa^+\) in \(V\), and the weak compactness ideal of \(W\) is generated by the ground ideal. Condition 1 follows. All the old maximal antichains of size at most \(\kappa\), given by sequences of old representatives, form a family of size at most \((\kappa^+)^W\). Each remains maximal. Its old diagonal union covers modulo the old ideal by the preceding argument. A new positive set almost disjoint from every cell would be contained in the old exceptional set together with a diagonal union of new null sets, impossible by normality.

Thus a final loss requires a new split \(X\) such that *each* old maximal antichain of size at most \(\kappa\) has a cell meeting both sides positively. This is stronger than just requiring a new subset of \(\kappa\). Preservation of old positive sets alone does not provide the refinement hypothesis in Theorem 5.

### New sequences of homogeneous pieces

The preceding test has two variants when the pieces can be enumerated in the extension. Neither requires the chosen sequence itself to be old.

Fix a family \(\mathcal B=(B_\xi:\xi<\tau)\) of subsets of \(\kappa\), with \(\tau\le\kappa^+\). Suppose every stack \(X\) has a sequence \((B_{\xi_i}:i<\kappa)\) of members, allowing repetitions, such that each is constant for \(X\) modulo \(I\) and
\[
                  \{\beta<\kappa:\exists i<\beta,\ \beta\in B_{\xi_i}\}\in I^*.
\]
Here \(I^*\) denotes the dual filter. Require condition 1 of Theorem 5. For each \(\alpha\le\tau\) of cardinality at most \(\kappa\), fix an injection \(e_\alpha:\alpha\to\kappa\). Choose such a bound \(\alpha_X\) strictly above every \(\xi_i\), possible since there are only \(\kappa\) indices. For each nonzero \(\beta<\kappa\) put
\[
       L^\alpha_\beta=\{e_\alpha(\xi):\xi<\alpha,\ e_\alpha(\xi)<\beta,\ \beta\in B_\xi\}.
\]

**First variant.** Retain the cofinality assumption of Theorem 5. Suppose a family \(\mathcal G\) of at most \(\kappa^+\) regressive functions on the nonzero ordinals below \(\kappa\) dominates all such functions modulo \(I\). Then \(W_\kappa(\kappa)\) holds.

For each stack, discard an \(I\)-null set so that every remaining \(\beta\) has a witness \(i<\beta\), and the code \(e_{\alpha_X}(\xi_i)\) of each such witness is below \(\beta\). For the latter requirement use the club of closure points of the index conversion. For each chosen piece fix a bit up to a null error set. Use the same bit for repetitions. Discard the diagonal union of the errors indexed by the **converted codes** \(e_{\alpha_X}(\xi_i)\), using empty errors at unused codes. On the remaining points record the code of one witness. Extend arbitrarily to a regressive function on the other nonzero points and dominate by \(g_X\in\mathcal G\) modulo \(I\). Include this last exceptional set and zero among the errors, all covered by one \(N_X\in\mathcal N\).

The stack label is \((\alpha_X,g_X,N_X)\). The pair
\[
                 (g_X(\beta),\, L^{\alpha_X}_\beta\cap(g_X(\beta)+1))
\]
has constant stack bit on each fiber outside \(N_X\). Indeed at one occurrence take the code of a witnessing piece. At another occurrence of the same pair this piece still contains the point. The code is below both points, so both avoid its errors. Indexing errors by the original witness index \(i\) could fail at the second point.

These pairs have regressive codes on a club, by the strong limit property and closure under coding bounded subsets. For fewer than \(\kappa\) candidate labels press down on the tuple as in Theorem 5. It yields a set of size \(\kappa\) on which all stacks with these labels are constant. The two removals and the final predictions are unchanged. This hypothesis about regressive domination is stronger in form than the unrestricted ground bounds deduced in Section 2. A bound with value at least \(\beta\) at point \(\beta\) would not work in this proof.

The regressive domination hypothesis also has a test in terms of trees. Suppose \(T\) is a tree of height \(\kappa\) with at most \(|\beta|\) nodes at every infinite level \(\beta\). Then \(T\) has at most \(\kappa^+\) cofinal branches under this hypothesis. To see this, for each branch code its level-\(\beta\) node by an index below \(\beta\). If more than \(\kappa^+\) branches exist, one regressive bound \(g\in\mathcal G\) dominates the codes of at least \(\kappa^+\) distinct branches, each on a possibly different dual-filter set. Press down \(g\) to a fixed value \(\xi\) on an \(I\)-positive set. Pick \(\max(\omega,|\xi|)^+<\kappa\) distinct branches among these. The intersection of their dual-filter sets still meets the positive set unboundedly, whereas at all sufficiently large levels the chosen branches have distinct nodes. There are too few codes at most \(\xi\), a contradiction. This addresses the number of branches, independently of whether the branches represent stacks.

**Second variant.** The following suffices in place of regressive domination and the cofinality assumption. For each \(C\in I^*\) and each list \((A_\beta\subseteq\beta:\beta<\kappa)\), there is a set \(H\subseteq C\) of size \(\kappa\) with
\[
               A_\beta=A_\gamma\cap\beta
               \quad(\beta<\gamma,\ \beta,\gamma\in H).
\]
This holds, for example, for the nonstationary ideal at an ineffable cardinal, directly by the definition of ineffability.

Use the label \((\alpha_X,N_X)\), choosing \(N_X\) to cover the exceptions to diagonal coverage, the failure of closure under the index conversion, zero and the errors diagonally indexed by the converted codes. After both removals there are \(<\kappa\) candidate labels. Intersect the corresponding complements of \(N_X\) to obtain \(C\in I^*\). For each of the candidate bounds \(\alpha\) the list \(L^\alpha_\beta\) is available. Combine the lists into one via a fixed pairing function on \(\kappa\), further restricting \(C\) to a club of points closed under pairing and above the number of lists. The resulting \(H\) is coherent for all lists. For each possible stack take one witness at \(\min H\). Its converted code belongs to all later lists for that same \(\alpha_X\), so the whole of \(H\) lies in the witnessing piece and avoids the corresponding errors. This again gives \(W_\kappa(\kappa)\).

**Exact homogeneity on a club.** There is a useful version without condition 1. Suppose \(\kappa\) is ineffable and every stack has a sequence of pieces from the same family \(\mathcal B\), each genuinely constant for it, with diagonal union containing a club. Give the stack only the bound \(\alpha_X\). After the first removal with maximum bound \(\alpha\), choose a stationary coherent set \(H\) for the list \(L^\alpha\). For each remaining stack, some point of \(H\) belongs both to its club of diagonal coverage and to the club of closure under its index conversion to \(e_\alpha\). Its witnessing piece then contains the entire tail of \(H\) from this point on. Remove the seat with latest such threshold and use the final tail for both survivors. This gives \(W_\kappa(\kappa)\), also if each piece has a bounded set of errors, by increasing the individual threshold beyond this bound.

**Ground-model application of the second variant.** Suppose \(V\subseteq W\), \(\kappa\) is almost ineffable in \(V\) and weakly compact in \(W\), \(V\) satisfies GCH at \(\kappa\), and the weak compactness ideal in \(W\) is generated by that of \(V\). Use all the old subsets as \(\mathcal B\), enumerated in the ground, and assume the diagonal coverage condition for every final stack, with errors in the final ideal. Then \(W_\kappa(\kappa)\) holds in \(W\), even if almost ineffability there is unavailable.

First, \((\kappa^+)^V=(\kappa^+)^W\) follows automatically. Otherwise, by ground GCH, in \(W\) all old functions from \(\kappa\) to \(\kappa\) can be listed as \((f_\xi:\xi<\kappa)\). Then \(g(i)=\sup_{\xi\le i}(f_\xi(i)+1)\) escapes every old bound, contrary to Section 2.

Next, every old set \(C\) in the ground dual weak compactness filter supports an old unbounded coherent set for every old list. Indeed, Baumgartner's inclusion of the weak compactness ideal in the almost ineffability ideal holds at an almost ineffable cardinal. Thus \(C\) belongs to the dual almost ineffability filter and in particular is almost ineffable as a set. See [Cody, *Large cardinal ideals*, Lemma 3.18 and the proof of Corollary 3.22](https://arxiv.org/pdf/2102.09591#page=13).

Finally, choose old injections \(e_\alpha\) throughout. Even a new selection of \(<\kappa\) candidate bounds has a common upper bound \(\alpha<(\kappa^+)^V\). Replace their lists by the single old list \(L^\alpha_\beta\). For each candidate \(\alpha_X\) require closure under the conversion from \(e_{\alpha_X}\) to \(e_\alpha\) and its inverse on the corresponding ranges. The intersection of these clubs and the admissible domains includes an old dual-filter set by generation. In the ground take a coherent set of size \(\kappa\) for \(L^\alpha\) on that old set. The conversion preserves each smaller witness code at the required points. The same \(H\) therefore works in \(W\). The assumption about diagonal coverage is essential to this argument and has not been derived from ideal generation.

## Remaining distinction

At ordinary weak compactness the local tree property in Theorem 1 has only the parameter \(\kappa\). The argument there uses \(\lambda^+>\kappa\) to compactify independent choices across many tests. Proposition 1A lowers the parameter to \(\lambda\) with a separate local embedding hypothesis. Theorem 2 rules out strong properness on fixed small models and gives separate necessary failures of approximation at larger cuts. Proposition 2A rules out the \(\kappa\)-chain condition. Proposition 2B treats strong masters at two sizes. Corollary 2C covers \(\kappa^+\)-cc forcing with the stated compatibility and small-master assumptions, including models with ordinal traces. These results leave forcings outside their hypotheses open. Theorem 3 identifies a further condition such a forcing must avoid. Theorem 4 shows what a one-Cohen preparation with the necessary lower games would accomplish. No such preparation is constructed here. Section 5 isolates additional restrictions on how new subsets can meet old positive sets. No general implication from weak compactness to \(W_3(\kappa)\), or consistency of its negation, is claimed.
