# Simultaneous fairness from a sequence of cardinals and scales

Mathematical review, 26 December 2026

**Conclusion.** The game argument in [R, §10](../portfolio/fair_improve.tex) works conditional on the indicated forcing outputs. For the simultaneous case there is a shorter proof. The singular construction gives a family of size at most the largest of the finitely many scale lengths used. The remaining exponents then give a direct successor argument. With a final Cohen forcing, the game proof needs only cardinal, map and scale statements in the Radin extension. In particular it needs neither preservation of an initial family through the Radin forcing nor a product decomposition at every cut. The original product argument is checked separately below.

The large-cardinal and forcing assertions producing those outputs are hypotheses of this review. GCH is an assumption on the ground in the proposed application. The universal conclusion is incompatible with CH, since under CH four players on countable stacks can guarantee one success at three guesses.

## 1. A conditional transfer theorem

For a nonempty family \(W\subseteq 2^L\), write \(\mathsf D_{n,k}(W)\) if every nonempty finite list of full-visibility strategies has one deal in \(W^n\) whose average number of successes over the list is at most \(n2^{-k}\). Each player predicts all \(k\) bits at distinct positions of their own stack, using the ordered tuple of the other stacks. Strategies can be arbitrary and deals may repeat stacks. Write \(\mathsf D_n\) for the conjunction over all positive finite \(k\) on an infinite \(L\).

Assume in a universe \(U\) of ZFC the following data.

1. \(\delta\) is strongly inaccessible. The sequence \((\nu_i:i<\delta)\) of infinite cardinals is strictly increasing, continuous and cofinal in \(\delta\). Every \(\nu_t\) for a nonzero limit \(t<\delta\) is a singular strong limit.
2. For every \(i<\delta\) there are cardinals
   \[
     \nu_i<T_{i,2}<T_{i,3}<\cdots<\Theta_i<\nu_{i+1},
              \qquad \Theta_i^{\nu_i}=\Theta_i .
   \]
   Each \(T_{i,e}\), \(2\le e<\omega\), is regular. At each nonzero limit \(t<\delta\), \(\Theta_t=2^{\nu_t}\).
3. There are functions \(h_{i,e}^u:\Theta_{i+1}\to T_{i,e}\), \(u<T_{i,e}\), separating each pair of distinct arguments for all sufficiently large \(u\). Consequently the functions are injective on any specified set of size below \(T_{i,e}\) for all sufficiently large \(u\). Take the supremum of the fewer than \(T_{i,e}\) pairwise cutoffs.
4. At every nonzero limit \(t<\delta\), for each \(e\) there is a strictly eventually increasing, eventually cofinal scale of length \(T_{t,e}\) in \(\prod_{r<t}T_{r,e}\). Here \(f<_{\rm bd}g\) means \(f(r)<g(r)\) for every \(r\) in a final segment of \(t\). An eventual weak bound can be made strict by advancing one place on the scale.

**Theorem.** In \(U\), force with the finite partial binary functions on \(\Theta_0\), ordered by extension. In the resulting universe the rank \(V_\delta\) satisfies ZFC and, for all positive finite \(n,k\) and every set \(L\) with \(|L|\ge k\),
\[
                          \mathsf D_{n,k}(2^L).
\]
Thus the optimal deterministic score is \(\lfloor n2^{-k}\rfloor\). On an infinite position set the least team guaranteeing \(w\) successes is \(2^kw\).

**Application to [R].** In the simultaneous GCH construction take \(\Delta_\mu=\mu^{+\omega}\), \(Z_\mu=\Delta_\mu^{++}\) and \(\tau_e(\mu)=\mu^{+e}\) in the ground of the Radin forcing. If [R, 1240–1355] and the scale assertion at [R, 1058–1069] hold, take the least regular accumulation point \(\delta\) of the marker club, allowing the top cardinal, and enumerate its earlier markers as \(\nu_i\). A club in the regular cardinal \(\delta\) has order type \(\delta\). Put \(\Theta_i=Z_{\nu_i}\) and \(T_{i,e}=\tau_e(\nu_i)\), using these ground ordinals with their asserted final cardinal properties. Each preceding \(Z_\mu\) is below the next marker by ground inaccessibility of the latter. Accumulation points are strong limits since the earlier markers are cofinal and \(2^\mu\le Z_\mu\) there. Minimality of \(\delta\) makes all proper nonzero accumulation points singular. The enumeration identifies the eventual order on \(C\cap\nu_t\) with that on \(t\). No scale at \(\delta\) is required. For this route the initial boundary of [R, 309–312, 366–371] can retain an infinite small parameter such as \(T=\omega\). There is no initial Cohen preparation to lift through a strength embedding.

## 2. The final Cohen step

The forcing is ccc by the finite delta-system argument, thinning to agreement on the common finite root. It preserves cardinals and cofinalities. For a ground \(\Theta_i\) and functions \(\nu_i\to\Theta_i\), a name is specified by countable deciding antichains with value labels at each input. There are at most
\[
     ((\Theta_0\cdot\Theta_i)^{\aleph_0})^{\nu_i}
           =\Theta_i^{\nu_i}=\Theta_i
\]
such codes. This proves the packing equalities in the extension. At the nonzero limits the old subsets of \(\nu_t\) give the reverse bound for \(2^{\nu_t}=\Theta_t\). Every strong limit \(\chi\) in question, including \(\delta\), is above \(\Theta_0\). For infinite \(\lambda<\chi\) the number of names for subsets of \(\lambda\) is at most the ground \(2^{\Theta_0\cdot\lambda}<\chi\), by coding the forcing pairs. Thus these strong limits persist.

Pairwise separation persists and regularity gives injectivity on new small sets as well. For a new product member named below a condition, at each \(r\) take the supremum of the successors of the possible values read on a countable deciding antichain. The result is below \(T_{r,e}\) by uncountable regularity. This ground function bounds the name pointwise on the cone, so the same scale is cofinal. The strict comparisons are unchanged.

### One forcing supplies all first families

Partition \(\Theta_0\) into \(\Theta_0\) disjoint copies of itself. Read the generic bits on each copy as a candidate stack. For each \(n\ge1\) take the first \(\aleph_n\) copies as \(W_{0,n}\). This is possible because \(\aleph_n\le T_{0,n+1}<\Theta_0\), by the increasing sequence of regulars. The same forcing gives
\[
             |W_{0,n}|\le T_{0,n+1},\qquad \mathsf D_n(W_{0,n})
                         \quad(n\ge1).
\]

Here is the finite argument of [H, 233–295] with the quantifiers made explicit. For any infinite \(\chi\), a rule assigning at most \(\chi\) forbidden labels to each \((n-1)\)-set from \(\chi^{+n}\) labels admits \(n\) distinct labels, each outside the set forbidden by the others. For \(n=1\) avoid one forbidden set. Otherwise reserve \(\chi^{+(n-1)}\) labels and choose one more outside the reserve and all forbidden sets from its \((n-1)\)-subsets. Induct on the reserve with this extra label adjoined to each input.

Suppose a condition \(p\) forces a contrary list. Decide \(n,k\) and its length \(l>0\) first. Discard copies touched by \(p\). For each ordered choice of distinct visible copies, take maximal antichains below \(p\) deciding the outputs for each list entry and missing seat. Their supports touch only countably many copies for each underlying unordered set of labels, including all orders and seat choices. Use the free-label argument with \(\chi=\aleph_0\). On the resulting \(n\) copies each seat's antichains avoid its own copy. The predictions take ground values, since they consist of finitely many ordinals and bits.

Choose an integer \(N>nkl2^k\). Give each selected copy \(j\) a parameter \(z_j<N\). Keep a common finite condition off those copies, starting with \(p\). Each recorded bit on copy \(j\) has a variable binary default, with one fixed override allowed at a single value of \(z_j\).

Visit every \(z\in N^n\) once. Freeze the set of defaults present at the start of the visit and process all their assignments. At each assignment form the corresponding condition, including the common part and every bit introduced earlier in the visit. Extend by compatible deciding antichain members for all outputs in turn. New bits off the copies go into the common part. Each new bit on copy \(j\) is prescribed at this \(z_j\) and given a fresh default at other values. New bits therefore have fixed values during the entire current visit. Later visits never change a previously assigned rule. Every final assignment extends the decisions made at its tuple for its restriction to that visit's initial defaults. Finally give untouched requested positions fresh defaults with no overrides.

Sample all parameters and defaults uniformly and independently. The common part is fixed before sampling. Fix the other copies' parameters and defaults. Each deciding antichain member for seat \(j\) present in one trial is also present in all trials varying just copy \(j\), since it avoids that copy. Thus the actual positions and predictions are constant in this variation. At most \(k\) values of \(z_j\) override a queried bit, and elsewhere the queried defaults are independent and fair. The expected score is at most
\[
      n2^{-k}+nk/N<n2^{-k}+1/(l2^k).
\]
Any possible score strictly above \(n2^{-k}\) is at least the right endpoint by integrality of \(l\) times the score. Every trial is one actual condition below \(p\) deciding the full score, a contradiction. The choice of family preceded the list, and \(k\) was arbitrary.

## 3. Direct successors using unused exponents

Work now in the final extension, fixing \(n\). We construct \(\mathsf D_n\)-families \(W_i\) on \(\Theta_i\) with
\[
  |W_i|\le T_{i,n+1}\quad\text{for every }i,\qquad
  |W_{i+1}|<\nu_{i+1}.
\]
At zero use \(W_{0,n}\). At a successor assign the \(n\) seats distinct exponents \(e=n+2,\ldots,2n+1\), and put
\[
 W_{i+1}=\{w\circ h_{i,e}^{u}:w\in W_i,\ n+2\le e\le 2n+1,\
                                      u<T_{i,e}\}.
\]
The size is at most \(T_{i,2n+1}<\Theta_i<\nu_{i+1}\).

Given a list on \(W_{i+1}\), choose one \(u_e\) per seat in decreasing order of \(T_{i,e}\). At the choice for \(e\), collect all positions asked of this seat on tuples of the other stacks \(w_b\circ h_{i,b}^{u_b}\). Vary every visible \(w_b\in W_i\), and every as yet unfixed \(u_b\). The previously chosen indices are fixed. The number of inputs is below \(T_{i,e}\), since it is a finite product of smaller cardinals and \(|W_i|\le T_{i,n+1}<T_{i,e}\). The queries involve no hidden \(u_e\). Choose \(u_e\) giving injectivity on their union. Subsequent choices only restrict those possibilities.

On \(W_i\) lift the visible stacks by the chosen maps and transport the requested positions by the hidden seat's fixed map. This defines legal strategies with distinct positions. Every success agrees exactly with the corresponding success on the lifted deal. Applying \(\mathsf D_n(W_i)\) gives the required bound. The argument also works for one seat. This successor proof uses the simultaneous supply of exponents. A version with only \(n\) exponents still has the product argument in Section 6 below.

## 4. Singular transfer with the sharper size bound

Fix a nonzero limit \(\alpha<\delta\). Put \(K=\nu_\alpha\), \(\rho=\operatorname{cf}\alpha=\operatorname{cf}K\), and \(\sigma=\rho^+\). Continuity and strict increase give the cofinality equality by transferring cofinal subsets in each direction. In particular \(|\alpha|\le K\), with equality allowed. Singularity and the strong limit property imply \(\sigma^+<K\) and \(2^{\sigma^+}<K\). Use seats \(e=2,\ldots,n+1\) and scales
\[
  (f_\beta^e:\beta<\Lambda_e)\subseteq\prod_{r<\alpha}T_{r,e},
                  \qquad \Lambda_e=T_{\alpha,e}.
\]
Each \(\Lambda_e\) is regular and greater than \(K\). Let \(D\) be the successor indices \(i<\alpha\) with \(\nu_i>\sigma\). These are cofinal, and the preceding successor construction gives \(|W_i|<\nu_i\) there. The general argument of [H, 384–590] needs only a cofinal set satisfying \(|W_i|<\min_e T_{i,e}\).

### Short ladders at a regular scale length

For each \(\Lambda=\Lambda_e\), there is a list \((a_\gamma:\gamma<\Lambda)\) of sets of size at most \(\sigma\) and a stationary set \(S\) of \(\delta'<\Lambda\) of cofinality \(\sigma\) such that each \(\delta'\in S\) has a cofinal increasing ladder \(U_{\delta'}\) of type \(\sigma\), every proper initial segment occurring on the list before \(\delta'\).

Indeed, for every \(\xi<\Lambda\) of cofinality \(\sigma^+\) fix a club \(C_\xi\) in \(\xi\) of type \(\sigma^+\). List all subsets of size at most \(\sigma\) of all those clubs, possible by \(2^{\sigma^+}<K<\Lambda\). Given a club \(E\subseteq\Lambda\), build an increasing continuous sequence \((v_j:j<\sigma^+)\) in \(E\). At each successor take \(v_{j+1}\) strictly above \(v_j\) and the first list occurrences of all listed subsets of \(\{v_k:k\le j\}\). There are at most \(2^\sigma\) such bounds. Then \(\xi=\sup_jv_j<\Lambda\) has cofinality \(\sigma^+\), so the sequence's range and \(C_\xi\) meet in a club of \(\xi\). The first \(\sigma\) points of that intersection have supremum \(\delta'\in E\) of cofinality \(\sigma\). Each proper initial segment of those points is listed and is contained in some \(\{v_k:k\le j\}\) with \(v_{j+1}<\delta'\). This proves the assertion for every \(E\). Use superscripts \(e\) for the different lists, stationary sets and ladders.

### Coding compositions

Fix \(e\). A plan \(P:2^{<\omega}\to\Lambda_e\) vanishes outside finitely many nodes. On a set \(A\) it may use values in \(A\cup\{0\}\). Write \(P_0,P_1\) for the two subplans. There are at most \(\sigma\) plans on any set of size at most \(\sigma\). Fix the following encodings independently of the plans. Define \(L^P_{t,i}:\Theta_t\to\Theta_i\) for \(i\le t\le\alpha\) by induction on \(t\).

* Use the identity at \(t=i\).
* At \(t=r+1>i\) apply \(h_{r,e}^{f^e_{P(\varnothing)}(r)}\), then \(L_{r,i}^{P_0}\), with \(T_{r,e}\) included in \(\Theta_r\).
* At a limit \(t>i\), choose \(\ell_t<t\) with \(\operatorname{cf}t<\nu_{\ell_t}\). This is possible since \(\nu_t\) is singular and \(\operatorname{cf}t=\operatorname{cf}\nu_t\). Put \(d=\max(i,\ell_t)\). Encode each member of \(\Theta_t=2^{\nu_t}\) injectively by a vector of symbols from \(\Theta_{b_\xi}\), \(d\le b_\xi<t\), for \(\xi<\operatorname{cf}t\). Take restrictions of a subset of \(\nu_t\) to a cofinal sequence of shorter initial segments. Each restriction space has size below \(\nu_t\) by the strong limit property and so fits some \(\Theta_{b_\xi}\). Apply \(L^{P_0}_{b_\xi,d}\) at each symbol using the same subplan. Pack the resulting vector injectively into \(\Theta_d\) by \(\Theta_d^{\nu_d}=\Theta_d\). Apply \(L^{P_1}_{d,i}\) to this value.

For \(i\in D\) and \(\zeta\in S_e\), define \(F_i^{e,\zeta}:\Theta_\alpha\to\Theta_i\) by injectively packing all outputs \(L_{\alpha,i}^P\) for plans on \(U_\zeta^e\) into one value. This uses \(\Theta_i^\sigma=\Theta_i\). Before seeing any strategies take
\[
 W_\alpha=\{w\circ F_i^{e,\zeta}:i\in D,\ 2\le e\le n+1,\
                                      \zeta\in S_e,\ w\in W_i\}.
\]
**The sharper bound** follows directly from this definition. There are at most \(K\) choices of \((i,w)\) since \(|D|\le K\) and each \(|W_i|<K\). Counting the finitely many seats and their labels gives
\[
                       |W_\alpha|\le\max_e\Lambda_e=T_{\alpha,n+1}.
\]
The vectors over plans are evaluations of fixed maps. Their coordinates do not introduce extra choices of stacks.

### Bounding all possible arguments

In an evaluation of a fixed plan on one input, there are at most \(\nu_r\) calls to a local map at rank \(r\), where a local call goes from \(\Theta_{r+1}\) to \(T_{r,e}\). This follows by induction on \(t\). A successor uses its own rank once and recurses below it. At a limit, if \(d>r\) only the final call from \(d\) can reach that rank. If \(d\le r\) only the symbol calls can, and there are fewer than \(\nu_d\le\nu_r\) of them. The induction bound is unchanged after summing since \(\nu_r\) is infinite.

Fix a finite list on \(W_\alpha\). For one seat \(e\) provisionally fix each other seat's label \(\zeta_b\in S_b\). Let \(X_i\) collect every position requested at \(e\) with visible inputs \(w_b\circ F_i^{b,\zeta_b}\) for all \(w_b\in W_i\). This set is independent of the hidden label \(\zeta_e\) and has size at most \(w_i=\max(\aleph_0,|W_i|)\) by finiteness of the list, team and guesses.

For \(\gamma<\Lambda_e\), let \(A_\gamma(r)\) be all arguments entering a local call at rank \(r\) in evaluations of \(L_{\alpha,i}^P(x)\) for \(i\in D\), \(i\le r\), \(x\in X_i\) and plans on \(a_\gamma^e\). For sufficiently large \(r\) its size is strictly below \(T_{r,e}\). Indeed \(|r|\le\nu_r\), since the earlier \(\nu_i\)'s are strictly increasing below \(\nu_r\). At each earlier index \(w_i<\nu_{i+1}\le\nu_r\). At \(r\in D\) the current contribution uses \(w_r<T_{r,e}\). The factors for plans and calls per input are at most \(\nu_r\). This argument works even for \(\alpha=K\).

Take \(b_\gamma(r)<T_{r,e}\) past which all maps at this rank are injective on \(A_\gamma(r)\), using zero at irrelevant early ranks. Choose \(H_e(\gamma)<\Lambda_e\) with \(b_\gamma<_{\rm bd} f_{H_e(\gamma)}^e\). All of \(H_e\) was defined with the other seats' labels fixed. Choose the actual \(\zeta_e\) in decreasing order of \(\Lambda_e\). At the turn of \(e\) there are fewer than \(\Lambda_e\) tuples of smaller labels. Intersect the clubs of closure points of the corresponding \(H_e\)'s and meet \(S_e\). Regularity and the distinct scale lengths justify this intersection. In the resulting tuple \(H_e[\zeta_e]\subseteq\zeta_e\) holds for every seat with its actual visible labels.

For \(j<\sigma\) take \(\gamma_j<\zeta_e\) coding the first \(j\) ladder points, and choose \(\beta_j\) on the ladder above \(H_e(\gamma_j)\). There is a cutoff \(r_j<\alpha\) such that
\[
                 b_{\gamma_j}(r)< f_{\beta_j}^e(r)\quad(r\ge r_j).
\]
Group the cutoffs by a cofinal sequence of length \(\rho\) in \(\alpha\), assigning each to a sequence point above it. Since \(\rho<\sigma\) and \(\sigma\) is regular, one class is unbounded in \(\sigma\). A common cutoff therefore works for unboundedly many \(j\). Increase the cutoff to work for all finitely many seats. For any finite plan on the chosen ladder, one may take such a \(j\) whose first \(j\) ladder points contain all nonzero labels of the plan. The local map selected by \(\beta_j\) is then injective on every current argument set for that plan above the cutoff.

### Separation with shared subplans

Fix \(i\in D\) above the cutoff. For distinct \(x,y\in X_i\), begin with the zero plan and separate their outputs by induction on the upper index of the selected call. At the identity the two inputs already differ. At a successor the two incoming arguments are fixed before its node is set. The current full plan, with unassigned nodes set to zero, includes both arguments in the preceding bound. Put the indicated \(\beta_j\) at the node and continue in the first child with unequal outputs. At a limit choose one symbol where the two encoded inputs differ. By induction choose the first subplan to preserve that difference down to \(d\). Its simultaneous action on other symbols is harmless because the packed vector differs in the chosen coordinate. Freeze the whole first subplan. The second child now has two fixed unequal packed inputs, and its disjoint subplan can be chosen by induction.

Only a single pair of parallel calls sharing a subplan is selected at any one step. Its inputs depend on earlier nodes or on already frozen disjoint subplans. Every recursive task has strictly smaller upper index, with at most two tasks required at a limit. Well-founded induction therefore yields a finite modification, even though the evaluations themselves can have infinitely many symbols. The plan may differ for every pair. The packed map includes them all, hence is injective on \(X_i\) for every seat simultaneously. Pull the strategies back to \(W_i\) just as at successors. This proves \(\mathsf D_n(W_\alpha)\) and completes the induction.

## 5. Passage to all games and to the rank

All the inductions for finite \(n\) take place in the same Cohen extension. A common family across team sizes is unnecessary. Even if separate families were produced for each \(k\), their union would work for every \(k\) by restricting the proposed list to the appropriate subfamily. Countable unions preserve the infinite upper bounds used here. With the construction above, the candidate family at each step is already independent of \(k\).

For any position set \(L\) of size below \(\delta\), choose an injection \(a:L\to\Theta_i\) at a sufficiently high index. Given a list on \(2^L\), replace a visible \(w\in W_i\) by \(w\circ a\) and transport each queried position \(x\) to \(a(x)\). A witnessing deal on \(W_i\) restricts to a witnessing deal on \(2^L\). This includes finite \(L\) when \(k\le |L|\). A single strategy gives an integer score and hence the asserted upper bound on guarantees. Disjoint groups of \(2^k\) players give the matching lower bound by assigning all distinct targets for the sum of the first \(k\) chosen colors in \(\mathbb F_2^k\). For arbitrary positions use any fixed ordered \(k\)-tuple. Cycling uniformly over all words gives a list with the exact fair score everywhere.

The final \(\delta\) is strongly inaccessible. Thus \(V_\delta\) is a model of ZFC. Every position set in that rank has size below \(\delta\) in the ambient extension, by the inaccessible bound on earlier ranks. Full stack spaces, their fixed finite powers, the sets of legal outputs and arbitrary finite lists of strategies on such a set lie in the rank. Forming them uses only boundedly many power sets and finite tuple operations over the position set. Every witnessing finite deal is there too. Hence the universal assertion holds internally, including for sets of positions other than cardinals. The sequence of all the witnesses indexed by \(\delta\) need not belong to \(V_\delta\).

### Finite alphabets and unequal numbers of guesses

Here is a direct finite-list consequence, avoiding any dependence on the probability-law construction of [H, 2917–3056]. Let the common alphabet have size \(c\ge2\), and require \(k_i\ge1\) distinct positions at seat \(i\). For any finite list the minimum average score is at most \(\sum_i c^{-k_i}\). To prove this, encode each position by \(b\) bits on \(L\times b\), read modulo \(c\), and put \(M=b\max_i k_i\). For each individual color announcement on a visible tuple, list its binary preimages, padding by arbitrary words up to \(\lceil2^b/c\rceil^{k_i}\) entries. Extend each to \(M\) distinct positions by fixed additional positions chosen outside the request and all completions of the bit word. These give
\[
                A_i=\lceil2^b/c\rceil^{k_i}2^{M-bk_i}
\]
individual binary announcements whose success indicators sum to at least the original success indicator.

An individual binary announcement can be used in \(2^M\) whole-team strategies by repeating it at its seat and having every other player cycle through all words at fixed positions. The centered total of these whole-team scores is \(2^M(\mathbf1_{\rm success}-2^{-M})\). Concatenate over all individual announcements and list entries. Binary fairness gives a deal on which the original mean score is at most \(\sum_i A_i2^{-M}\). The minimum over color deals is consequently at most the limit \(\sum_i c^{-k_i}\) as \(b\) increases. This argument permits arbitrary visible choices of positions and has no measurability hypothesis.

For a single strategy the sharp guarantee is \(\lfloor\sum_i c^{-k_i}\rfloor\), as in [H, 3058–3073]. Sort by nondecreasing \(k_i\) and concatenate half-open intervals of lengths \(c^{-k_i}\) starting at zero. Each interval starts at an integer multiple of its length and projects modulo one to a single aligned \(c\)-adic interval. Choose \(\max_i k_i\) distinct positions in order and take the coordinatewise sum of all colors modulo \(c\) as the digits of a number \(s\in[0,1)\). Each player targets the initial digits of their interval by subtracting the other players' visible sums. Successes count the integer translates of \(s\) in the concatenated interval, hence are at least the stated floor.

## 6. Independent check of the original address transfer

The alternative successor in [A, Lemma 5, 319–413] and [H, 297–382, 3424–3450] is valid under its product hypotheses. It is useful if spare exponents are unavailable. The following details distinguish the two different size bounds and the two extensions used in that proof.

In the ground for the cut, let \(X\) be an infinite cardinal and let
\[
      \gamma=X^+,\quad x=2^X,\quad A=x^{+n},\quad |L|\ge A,
      \qquad Q=\operatorname{Fn}_{<\gamma}(L,X).
\]
Suppose \(R\) is \(\gamma\)-cc. Use the ground order \(Q\) in \(R\times Q\), possibly on a product cone. If the final extension has a \(\mathsf D_n\)-family on \(X\) enumerated in ordinal length \(X\), it has such a family on \(L\) enumerated in length at most \(A\). The two lengths are ground ordinals.

**Descent of an enumeration.** For a name for a ground value below \((p,q)\), recursively choose a lower condition below \(p\) incompatible with the previously recorded lower conditions whenever possible. Strengthen this condition and the current top condition to decide the value. Record the lower strengthening and its value. Take unions on top at limits. The procedure stops before \(\gamma\) by the chain condition of \(R\), giving a maximal antichain below \(p\) and thus an \(R\)-name. The final top strengthening forces this identification while leaving \(p\) fixed. Repeat for \(X\) outputs by ground closure, taking one final union. For each name the set of conditions admitting this reduction is dense. In particular the enumeration, coded on \(X\times X\), belongs to the lower extension. No closure assertion about the ground order in a later universe is needed.

Fairness for that enumeration descends. A contrary lower list would remain contrary since the family is unchanged and all finite tuples of its elements already belong to the lower extension. Thus after localization there are lower names \(w_\xi\), \(\xi<X\), enumerating a family \(W\) forced fair below \(p\). Choose \(A\) disjoint images of injections \(e_a:L\to L\) avoiding the prescribed top cone domain. If \(g\) is the top generic, use the candidate family
\[
                      \{w_\xi\circ g\circ e_a:\xi<X,\ a<A\}.
\]

**Choosing free copies.** Suppose \((p,q)\) forces a contrary list, strengthening first to decide \(k,l\). The generalized delta-system lemma at \(x^+\) applies to domains of size at most \(X\), since \(x^X=x\). To see it, relabel the union of \(x^+\) such domains \(D_\xi\) inside \(x^+\). On a club of \(\alpha<x^+\) all earlier domains lie below \(\alpha\). At the stationary set of these \(\alpha\) with cofinality \(X^+\), each \(D_\alpha\cap\alpha\) is bounded below \(\alpha\). Press down to a common bound. There are at most \(x^X=x\) traces below it, so \(x^+\) members have the same trace. This is their common pairwise intersection. Matching the at most \(x\) possible root assignments gives \(x^+\)-Knaster for \(Q\), so \(R\times Q\) is \(x^+\)-cc.

For each tuple of \(n-1\) distinct copies, read all missing-seat outputs by product antichains, including all visible indices below \(X\), orders, seats and list entries. This uses at most \(x\) top coordinates per underlying label set, and therefore touches at most \(x\) copies. Discard labels touched by \(q\) and use the free-label argument with \(\chi=x\). The antichains for the selected readings avoid the respective hidden top copies.

**Constructing the trials.** Choose \(N>nkl2^k\). For each \(z\in N^n\) construct a top condition \(q_z\) extending \(q\). Off the selected copies their assignments agree. At \(e_{a_j}(u)\) in copy \(j\) use a default address \(d_j(u)\in X\) with a prescribed override at a single \(z_j\) if necessary. The partial map \(d_j:L\rightharpoonup X\) is injective. Visit each tuple once. At its current top condition use the descent procedure to identify all outputs for all visible indices with lower names below \(p\). This takes at most \(X\) reductions. Add the new off-copy assignments in common. On copy \(j\) retain each new top assignment as the override for the current \(z_j\), giving the other masks a fresh default address. These steps extend every trial condition, including those at earlier tuples. Partition \(X\) beforehand into \(N^n+1\) parts of size \(X\), reserving one per visit and a final part for untouched queried positions.

Here the lower antichains have size at most \(X\), even if the earlier product antichains used as many as \(x\) entries. Thus there are at most \(X\) possible requested positions over the lower names. The final reserved part suffices to complete the default injections on all these positions with no further overrides.

For fixed other masks and visible indices, the lower names for an output at seat \(j\) agree below \(p\) as \(z_j\) varies. Otherwise strengthen \(p\) to decide different values. An original product antichain member compatible with this strengthening and one \(q_z\) also fits the other trial, because its top component avoids the hidden copy. That member decides the same value for both trials, a contradiction. This proves the needed independence even when the lower factor has a long history.

In the lower extension use the least index representing each stack of \(W\). For each mask tuple and list entry transport the lower outputs by the default injections, giving \(lN^n\) legal strategies on \(W\). Fix a single witnessing deal for the concatenated list. For these fixed lower stacks and all other masks fixed, at most \(k\) values of \(z_j\) change any queried address in a prediction at \(j\). The actual score averaged over masks and the list is at most \(n2^{-k}+nk/N\). Some tuple therefore has score at most \(n2^{-k}\) on the original list by the integer gap. A lower strengthening decides this tuple and the witnessing indices. With the corresponding \(q_z\) it contradicts the original condition.

## 7. Applying the original proof and its limitations

For the original order of the forcings in [R, 83–100, 1357–1413], one explicit choice is \(T=\aleph_{\omega+1}<\kappa\) and the finite partial binary functions on \(T\) over the GCH ground. The argument of Section 2 with \(T\) in place of \(\Theta_0\) gives a common family of at most \(T\) stacks, taking all \(T\) copies. Restriction to the first \(\aleph_n\) proves fairness for each \(n\). By name counting this forcing preserves GCH at every cardinal \(\lambda\ge T\). It is important to distinguish preserving the game on this small family from preserving the game on the whole cube.

For completeness, under the simultaneous strength hypothesis the small forcing also admits the usual lift. For a witnessing embedding \(J:V\to N\) the order belongs to \(V_\kappa\) and is fixed. The same generic gives \(J^*:V[G]\to N[G]\). Here is one way to justify the rank bound in [R, 128–150] for this step. In the GCH ground put \(Z=|V_{\kappa+\omega+2}|=\kappa^{+(\omega+2)}\). Containment of \(V_{\kappa+\omega+3}\) in the transitive target gives \(H_{Z^+}\subseteq N\) by coding pointed well-founded relations on subsets of \(V_{\kappa+\omega+2}\). To code ordered tuples in that set, use ordinary tagged tuples at the limit rank \(\kappa+\omega\), then at each successor code tuples of subsets by disjoint tagged copies with arity markers. The resulting relation code is a subset of \(V_{\kappa+\omega+2}\). Collapsing in the target recovers the original set.

For the small order \(P\), form the hierarchy of possible names starting at the empty set, taking \(\mathcal P(B_\beta\times P)\) at successors and unions at limits. Every element of \(V_\beta^{V[G]}\) has a representative in \(B_\beta\), by using all lower names and conditions forcing their membership in a given name. Below \(\kappa\) the levels have size below \(\kappa\) by inaccessibility. At \(\kappa\) the bound is \(\kappa\), and through \(\kappa+\omega+2\) it is \(Z\). Every individual name at the next level has hereditary size at most \(Z\). Its evaluation is in \(N[G]\), proving the needed successor-rank containment. This extra argument is avoidable in the final-Cohen version.

If no subsets of \(T\) are added after the initial Cohen forcing, all lists on the initial enumerated family are old. The finite powers of the enumeration and the announcements can be coded using a ground bijection of \(T\) with each of its positive finite powers. The resulting table is a subset of a ground set of size \(T\). This is the exact preservation statement needed at [R, 1379–1384].

At the first marker use the product-cone assertion of [R, 1277–1285] with \(X=T\), a trivial lower factor, and the first address order. The upper cut must preserve the indicated arithmetic below \(\nu_0\) and the absence of new \(T\)-codes. In the intermediate model \(A=(2^T)^{+n}<\nu_0\). This uses inaccessibility of the ground marker and preservation through that cut. The mere inequality \(a>2^{2^T}\) would not, by itself, bound every finite successor of \(2^T\).

At successive markers \(\mu<\nu\), [R, 1254–1285] gives in the intermediate model \(M\) the address factor from \(I_\nu\) to \(I_\mu\) and the lower factors. Use the ground bijections \(I_\mu\simeq Z_\mu\) and \(I_\nu\simeq Z_\nu\). The assumed short-code property through \(\nu\) keeps \(X=Z_\mu\) a cardinal, makes the address order the full ground order of \(M\), and gives
\[
                  (2^X)^{+n}<\nu\le |I_\nu|^M .
\]
The product of the two other factors must be \(X^+\)-cc in \(M\). These are exactly the hypotheses of Section 6. Descending the family enumeration on this particular cone handles a family obtained only in the final universe, even if it arose from a different earlier cut. The output has enumeration length an ordinal below \(\nu\), so is small at the new endpoint in the final model, since the isolated marker \(\nu\) remains a cardinal. The singular proof then applies with \(\kappa_i=\nu_{i+1}\), \(\bar\kappa_i=\nu_i\) for \(i>0\) and \(\bar\kappa_0=\omega\). All packing equalities with exponent \(\bar\kappa_i\) follow from the displayed power equalities in [R].

The direct successor proof in Section 3 avoids these product checks for the simultaneous conclusion. It does not verify any of the Radin forcing's order, decision, scale or preservation arguments. Nor does the final Cohen variant purport to preserve previously specified finite changes in the ordered range of the fairness function. It is designed for the singleton range \((\infty)\).

## Source versions

Line references and hashes are for the following texts.

* [R] [A proposed Radin construction for finite hat games](../portfolio/fair_improve.tex), especially §§1–2 and §§7–10. SHA-256 `7A00026DFB2865919F121019E6A171E380A2FD9D2639251CA1ECDD26CEC10C54`.
* [H] [Finite hat games at every cardinal](../../outputs/Finite-hat-games.tex), lines 140–175, 225–590, 2917–3073 and 3424–3450. SHA-256 `328B4C82EE0220A7B82DF340F8779790E58DBDEDD37B63BA8CC00A7340EF1092`.
* [A] [Where finite hat games first beat the fair score](../../outputs/Fairness-across-cardinals.tex), especially Lemma 5, lines 319–413. SHA-256 `6B3C6C187C628E5FB7F9E7875CF46045FF90DE0487E2B60F465836308A0E08A0`.
