# How much strength is used at the last fair team size?

**Separate proposal.** The [Radin draft](./fair_improve.tex) gives a different construction using a single partially strong cardinal. Its §11 proposes \((\kappa+s+1)\)-strength for a finite terminal \(s\ge3\), or \((\kappa+\omega+2)\)-strength for the simultaneous case, without GCH. The [independent audit](./fair_review.md) checks the main forcing steps. The conditional overlapping-extender calculation below remains a separate route. The lower bounds in §6 do not depend on either proposed forcing.

This note separates a rank calculation, a conditional application to the hat forcing, and a lower bound. All ordinal sums in the strength hypotheses are **ordinal additions**, not iterated cardinal successors.

For an infinite cardinal \(K\), let \(F(K)\) be the largest number of players for which every nonempty finite list of full-visibility strategies on binary stacks of length \(K\) has a common deal scoring at most \(n/2^k\) on average, for every positive finite guess length \(k\). Use \(\infty\) for an unbounded set of team sizes. In a strategy each player chooses \(k\) distinct positions on their own stack and must predict every one of the \(k\) bits correctly to score a point. Let \(F_k\) be the analogous function for fixed \(k\).

## 1. The bounds

Write \(L(d)\) for the assertion that some inaccessible \(\eta_*\) has unboundedly many \((\eta_*+d+2)\)-strong cardinals below it. Here \(d\) is a positive integer or \(\omega+1\). We use the usual rank convention for strength, with \(V_\xi\) contained in the target of a \(\xi\)-strongness embedding and the image of the critical point above \(\xi\).

* **Relative to ZFC alone**, all finite strictly decreasing lists of distinct values from \(\{\infty,2,3,\ldots\}\) ending at \(2\) occur as ordered ranges of \(F\). This is the elementary construction in [Where finite hat games first beat the fair score, §§1–7](../../outputs/Fairness-across-cardinals.tex).
* **Conditional on the overlapping-extender arguments specified below**, a list ending at a finite \(s\ge3\) requires only \(L(s)\) for that construction. This includes lists beginning at \(\infty\), with the first change at \((2^{\aleph_0})^+\) if desired. For example, \(L(3)\) uses just the common rank \(\eta_*+5\). It gives a model of the pattern \((\infty,3)\) where five players guessing three hats win exactly above the continuum and four players always lose.
* With the same qualification, \(L(\omega+1)\), using rank \(\eta_*+\omega+3\), suffices for the singleton range \((\infty)\) and for placing all the changes of a prescribed list beginning at \(\infty\) at strongly inaccessible cardinals. The latter application uses one simultaneous all-fair initial interval.

These constructions make all the \(F_k\), \(k\ge2\), agree with \(F\) in the resulting models. The fixed final value matters in the hypothesis because earlier intervals of a list can be made by elementary forcing. Only the last value has to be carried through arbitrarily many singular limits.

The upper bounds use neither GCH nor a fully strong cardinal as a hypothesis. They reduce the specified strength of each cardinal in the cofinal sequence. No strict separation in consistency strength between the successive upper hypotheses is asserted. In particular the existence of a whole inaccessible limit of the indicated partially strong cardinals is still a substantial assumption. Its inaccessible rank already models the existence of a proper class of strong cardinals.

### Status of the proof

The rank coding, simultaneous anticipation, small-forcing preservation, and arithmetic estimates below are independent of the correctness of the proposed forcing. The model conclusions for final values above two **remain conditional** on the forcing, direct extension, quotient and scale arguments of [Finite hat games at every cardinal, hereafter FH](../../outputs/Finite-hat-games.tex), with its [no-GCH appendix](../../outputs/Finite-hat-games.tex#L3091-L3465). Section 4 specifies the numerical substitutions and the interfaces to those arguments. This note does not independently establish the Prikry property or cofinality of the proposed scales. It uses neither the final all-fair theorem of FH nor a separate assumption that an arbitrary reflected system gives that theorem.

## 2. Coding hereditary size by low rank

Let \(B\) be inaccessible, \(\lambda=B+d\), and put \(Z=|V_\lambda|=\beth_d(B)\), with the beth sequence started at \(B\). Thus \(\beth_0(B)=B\), successors take power sets, and limits take suprema.

**Coding lemma.** Every member of \(H_{Z^+}\) has a code in \(V_{\lambda+1}\) with a uniform, absolute decoding rule. Any transitive inner model containing \(V_{\lambda+1}\) contains \(H_{Z^+}\). If \(\sigma<B\) is \((\lambda+2)\)-strong, then for any \(x\in H_{Z^+}\) there is a \((\lambda+1)\)-strongness embedding \(J\) with critical point \(\sigma\), and a function \(u:\sigma\to V_\sigma\) with \(J(u)(\sigma)=x\).

To see the coding assertion, start with ordinary tagged finite tuples on \(V_B\), or on \(V_{B+\omega}\) in the limit case. These sets are closed under finite tuple coding. If a set \(A\) admits such coding, so does \(\mathcal P(A)\). Encode \((i,X_0,\ldots,X_{r-1})\) by a subset of \(A\) using a distinguished tag for \((i,r)\) and disjoint tagged copies of the \(X_j\)'s. This gives uniform injections of tagged finite tuples from \(V_\lambda\) into \(V_\lambda\). Choose a pointed well-founded extensional relation representing \(x\) on a subset of \(V_\lambda\). Encode the domain, relation and point by a single subset of \(V_\lambda\). Include a further tagged copy of the entire \(V_\lambda\) so the code has rank exactly \(\lambda\). This allows the decoder to recover the ordinal used for the coding and the corresponding pairing convention. Decode by Mostowski collapse. In particular, a larger transitive target containing the code and all sets of smaller rank computes the same answer.

For the last assertion use [Hamkins, *A class of strong diamond principles*, Corollary 7(2)](https://arxiv.org/pdf/math/0211419#page=11) with \(\theta=\lambda+1\), anticipating the code by a function on \(\sigma\). Compose with the uniform decoder, taking the empty set on ill-formed inputs. Decoded well-founded relations of size below \(\sigma\) give sets in \(V_\sigma\) by inaccessibility. The same applies at \(J(\sigma)\). It exceeds \(Z\), since \(J(\sigma)>\lambda+1\) is inaccessible in the target and the target computes \(V_\lambda\) and its cardinality correctly. To check the latter directly, bijections between subsets of \(V_\lambda\) are among the relations just coded. Equivalently, take a well-order of \(V_\lambda\) of true order type \(Z\) and use its code.

**Preservation lemma.** A forcing \(\mathbb S\in V_\sigma\) of size \(<\sigma\) preserves \((B+d+2)\)-strength of \(\sigma<B\), and preserves inaccessibility of \(B\).

Lift an embedding through the same generic since it fixes the forcing and every dense set in its target belongs to the ground universe. For rank control let \(\nu=B\) for finite \(d\) and \(\nu=B+\omega\) otherwise. The usual name recursion starts with \(A_0=\varnothing\), takes \(A_{\xi+1}=\mathcal P(A_\xi\times\mathbb S)\), and unions at limits. Evaluations cover each rank by the forcing theorem. All members of \(A_B\) have ground rank below \(B\) by regularity. For \(\nu=B+\omega\) the finite additional steps each cost at most a fixed finite amount of rank, so \(A_\nu\subseteq V_\nu\) here too.

Now code the additional successor steps. Starting with \(A_\nu\), if names have codes in \(V_\alpha\), encode a set of pairs of such names and conditions by a subset of \(V_\alpha\) using the tagged pairing just constructed. The target has every such code through rank \(B+d+2\), and reconstructs each name by the same absolute recursion. In the base case membership in the name hierarchy through \(\nu\) agrees by rank induction. This proves that the lifted target contains the required rank of the extension, with no extra successor of strength lost. Inaccessibility follows by the usual chain condition and counting subset names. The proof applies simultaneously to every witness above the rank and size of the forcing.

## 3. A smaller set structure for the extender calculation

Use the following parameters at every inaccessible ceiling \(B\). Take \(d=s\) when only \(s\) seats are needed in the continuation, and \(d=\omega+1\) when all finite teams are needed. Keep exponents \(2\le e\le s+1\) in the finite case and all finite \(e\ge2\) otherwise. Define

\[
  x_e=\beth_{e-2}(B),\qquad \tau_e=x_e^+,\qquad
  \Delta=\begin{cases}\beth_{s-1}(B)&d=s,\\
                       \beth_\omega(B)&d=\omega+1,\end{cases}
  \qquad Z=2^\Delta.
\]

In both cases \(Z=\beth_d(B)\) exactly. The basic arithmetic is

\[
    B\le\Delta<Z,\qquad Z^\Delta=Z,\qquad
    \chi(\Delta):=(2^\Delta)^+=Z^+,\qquad
    \tau_{e+1}=\chi(x_e).
\]

The endpoint of the order is the **ordinal** \(Z\). It is a cardinal in the ground. We will not need it to remain a cardinal in the final extension.

Rather than assuming \(2^{<Z}\le Z\), replace \(H_\Theta\) in the initial admissibility calculation of FH by the following transitive set \(\mathcal A=\mathcal A(B)\). It contains every ordinal below \(Z\). Include a set \(y\) exactly when the transitive closure of \(\{y\}\) contains no ordinal \(\ge Z\), contains at most \(\Delta\) nonordinals and every such nonordinal has size at most \(\Delta\).

* \(\mathcal A\) has size \(Z\). Code its nonordinal nodes and their edges by at most \(\Delta\) entries, using ordinals below \(Z\) as terminal labels. The remainder of the membership relation on ordinal labels is automatic. Use \(Z^\Delta=Z\) and the lower bound from the ordinals.
* Every sequence of length at most \(\Delta\) of members of \(\mathcal A\) belongs to \(\mathcal A\). Ordered pairs and graphs cost at most \(\Delta\) further nodes. The same holds for functions on finite powers of any \(\kappa_i<B\) used to represent elements in the set ultrapower.
* The structure contains \(H_{\Delta^+}\), and for any inner model containing it and computing the displayed parameters correctly, the two computations of \(\mathcal A\) agree. Indeed, enumerations of the nonordinal nodes and their members are short lists of elements of \(\mathcal A\), hence present. Conversely, internal witnesses to the defining size bounds still work externally.

Use the predicate of [FH, lines 624–674](../../outputs/Finite-hat-games.tex#L624-L674) with the same countable completeness, identity generators and anticipation equations. Take extenders of length \(Z\), and use the transitive collapse \(P_i\) of the ultrapower of \(\mathcal A\). Require \(\mathcal A\subseteq P_i\), \(j_i(\kappa_i)>Z\) and agreement of \(P_i\) on \(B\), the displayed beth values through \(\Delta\), \(Z=2^\Delta\), and the indicated successors. The agreement tests are first order. The restriction of the full ultrapower to this set structure has collapse \(j_i(\mathcal A)\), a transitive set whose ordinals have height \(j_i(Z)\). Since \(j_i(\Delta)\ge j_i(B)>Z\), it contains the internal \(H_{j_i(\Delta)^+}\) and therefore checks these facts just as the full target does. Only successors up to \(Z\) are required.

Here is the construction. At stage \(i\) anticipate \(x=(B,\langle E_h:h<i\rangle)\) by Section 2. It has hereditary size at most \(Z\) since each measure has hereditary size below \(B\) and each extender has \(Z\) entries. Derive the length-\(Z\) extender from \(J\). Its factor \(k:M_i\to N\) fixes each ordinal below \(Z\), hence fixes \(B\). Since \(N\) computes the displayed \(Z\) from \(B\) and \(Z\) is in the range, \(k(Z)=Z\). This also proves \(j_i(\kappa_i)>Z\). The factor fixes any set of internal hereditary size at most \(Z\), by enumerating its transitive closure and induction. It follows that \(j_i(u)(\kappa_i)=x\), because its image under the factor is \(x\), of hereditary size at most \(Z\) in \(N\). The two coordinate functions of \(u\), with default values, give the required \(s_i,t_i\).

The transitive set \(\mathcal A^N(B)\) has size \(Z\) there. It is the image under \(k\) of \(\mathcal A^{M_i}(B)\), so it is fixed by the same argument. It agrees with \(\mathcal A^V(B)\) by the coding lemma. Thus \(\mathcal A\subseteq M_i\), and \(\mathcal A\subseteq P_i\) since each member has hereditary size at most \(Z\). The parameter agreement follows by applying \(k\) to the defining formulas, as all values involved are at most \(Z\). The short-list closure gives \(M_i^{\kappa_i}\subseteq M_i\) by the usual list-of-supports argument. It also supplies the simultaneous assignment test for countable completeness exactly as in [FH, lines 677–742](../../outputs/Finite-hat-games.tex#L677-L742).

For \(h<i\) all representatives of the earlier set ultrapower are in \(\mathcal A\), and the earlier extenders are in \(M_i\) by anticipation. The collapses agree, including the ordinal \(j_h(Z)\). Every list of at most \(\Delta\) earlier row ordinals below the various \(j_h(Z)\)'s can be coded by short lists of supports and representative functions into \(Z\). All these codes belong to \(\mathcal A\). Thus the prefix comparison and normal projection of [FH, lines 753–853](../../outputs/Finite-hat-games.tex#L753-L853) apply with this predicate, including the strict inequalities \(\bar\kappa_i<\nu_i<b_i<\kappa_i\). The argument gives an admissible system from the stated partial strongness hypothesis without assuming any correctness of the forcing.

## 4. Conditional application to the forcing

Take the least inaccessible ceiling \(B\) above the requested lower bound which is a limit of cardinals of the fixed strength \(\eta_*+d+2\). Choose the increasing critical points \(\kappa_i\), \(i<B\), among these cardinals, above the lower bound and above the preceding supremum. At every proper nonzero limit \(t\), \(\bar\kappa_t=\sup_{i<t}\kappa_i\) is singular. A regular such supremum would be a smaller inaccessible with the same defining property. Use \(\bar\kappa_0=\omega\).

The remaining assumption is the validity of the FH construction on these admissible systems, with the following changes to its numerical estimates. In particular, this assumes its point insertion, integration, fusion, strong Prikry, high projection, pair amalgamation, column and adjacent-cut arguments work with the bounds below. These are assertions about the order before applying any hat-game argument.

### 4.1. Conditions, rows and closure

Use \(Z\) for the row endpoint and \(T_{i,e}=\tau_e(b_i)\) for the regular targets. A rectangle at exponent \(e\) uses at most \(x_e\) rows, since \(x_e^+=\tau_e\). A vector, including up to \(B\) tags at every exponent, uses at most \(\Delta\) rows in total. The ordinary labels and their attached data are coded in \(\mathcal A\). For instance, each object space has size at most its inaccessible critical point, and the values attached to a particular object in a projected smaller system have rank below that point. Tables over these objects, with any ordinary row labels below \(Z\), therefore have at most \(B\) nonordinal nodes apart from their bounded lists of entries. The earlier guide comparisons use precisely the short lists of representatives in Section 3.

The ground size bound is \(Z^\Delta=Z\), including \(|j_h(Z)|\le Z\) from the finite supports and functions into \(Z\). At a projected ceiling \(b\) the same proof gives \(T=Z(b)\). The count of objects over a normal point \(\nu<b\) is at most \(T^\nu=T\). In the internal/external row argument the internal antichain may now involve \(2^\Delta=Z\) rows. Use its internal enumeration. An individual external rectangle vector on this set uses at most \(\Delta\) row indices below \(Z\), lengths and assignments of total size at most \(\Delta\). Its code is in \(\mathcal A\). This suffices for the internal restriction and compatibility argument, including products with the earlier guides. No external list of \(Z\) many row ordinals needs to belong to the ultrapower.

The smallest guide closure is \(<B^+\), enough for all \(B\) stages of a diagonal bound. After projection it is \(<b^+\), above the preceding supremum. The address closure is unchanged at \(<T^+\). The sweeping antichains at the projected point have size at most \(2^{\Delta(b)}=T\), and there are at most \(T\) objects and lower choices there. Their product still costs only \(T\) decisions, including the possible equality in the antichain bound. Pulled-back rectangles on the common domain cost at most \(\kappa_i^{\Delta(b)}=\kappa_i\) possibilities by inaccessibility.

### 4.2. Chain conditions

Write \(\chi(x)=(2^x)^+\). Use the delta-system proof of [FH, lines 3147–3159](../../outputs/Finite-hat-games.tex#L3147-L3159). The full rectangle and guide bound is \(\chi(\Delta)=Z^+\). There are at most \(2^\Delta\) patterns on the roots, since all lengths and values are bounded by \(\Delta^+\le 2^\Delta\) and the combined tables have size at most \(\Delta\).

For the quotient at a cut of length \(\alpha\) and ceiling \(B\), put \(\lambda=\bar\kappa_\alpha\). We only need the high projection and the scales at **proper cuts**, where \(\lambda<B\). The quotient after projecting exponents at least \(e\) has these bounds.

| Exponent | Bound on retained ordinary and low row sets | Resulting chain condition |
| --- | --- | --- |
| \(e=2\) | \(\lambda\) | \(\chi(\lambda)<B<\tau_2\) |
| \(e>2\) | \(x_{e-1}\) | \(\chi(x_{e-1})=\tau_e\) |

For \(e=2\) all separate rows and top guides have been projected. At \(e>2\) the at most \(B\) tags per low exponent contribute at most \(B\cdot x_{e-1}=x_{e-1}\) rows. The entries for each exponent below \(e\) are bounded by \(x_{e-1}^+\le2^{x_{e-1}}\). Thus the same root-pattern counts and the short coding of compatible pairs suffice. Projection onto the higher components is \(<\tau_e\)-closed. Each \(T_{i,e}\) is consequently preserved as a regular cardinal by the same argument as in FH. The estimate \(\chi(\lambda)\le\tau_2\) is unnecessary at the very top \(\lambda=B\), where it need not hold. There is no scale at that top in the game argument. Regularity of the top follows from the upper decision trees and the remaining product at each proper adjacent cut, as in [FH, lines 3405–3422](../../outputs/Finite-hat-games.tex#L3405-L3422).

### 4.3. What is needed of an endpoint

At each adjacent cut \(i,i+1\) localize to a cone with \(0,i,i+1\) active. Put \(X=Z(b_i)\), \(L=Z(b_{i+1})\). As in [FH, lines 3314–3404](../../outputs/Finite-hat-games.tex#L3314-L3404), the upper system, inert vector and active \(f_i\) factor are required to leave all sequences of length at most \(\kappa_i\) into \(L\) unchanged. In the intermediate model \(X\) is still a cardinal, \((2^X)^{+n}<\kappa_i\le|L|\) for every finite \(n\), and the remaining forcing up to density on cones is

\[
 \operatorname{Fn}_{<X^+}(L,X)\times\mathbb P_i\times\mathcal D_{b_i}(L).
\]

Here the address order is full, the lower system with its permanent guide has size at most \(X\), and the rectangle factor is \(X^+\)-cc by the full estimate above. The latter bound need only be \(X^+\)-cc. The address order preserves all sequences of length at most \(X\), so the low quotient estimates, high closure and amalgamations still apply after taking it first. The high projection at \(e=2\) leaves a quotient whose deciding antichains use at most \((2^{\bar\kappa_i})^V\) entries. The corresponding codes are short enough for the \(<b_i^+\)-closed high part. The ground equality \(X^{2^{\bar\kappa_i}}=X\) therefore gives, in the final universe before the last independent factor,

\[
             |X|^{\bar\kappa_i}=|X|.
\]

Indeed every such function has a ground code which evaluates using the lower generic alone. The same reasoning as in FH transfers the preserved scales. At a proper nonzero limit \(t\) the strictly eventually increasing column family indexed by \(Z(b_t)\) injects that ordinal into the functions from \(t\) into \(\bar\kappa_t\), by the row comparison proof. Thus \(2^{\bar\kappa_t}=|Z(b_t)|\). The \(\kappa_i\)'s stay cardinals by the \(\chi(X)\)-cc calculation in the intermediate model. The resulting strong-limit and singularity calculations require only the displayed cardinalities.

These are all the numerical facts needed at the endpoints. In the singular transfer, first identify each endpoint ordinal with its cardinal by a bijection. We have

\[
       \bar\kappa_i<T_{i,e}\le |Z(b_i)|<\kappa_i.
\]

Equality in the middle causes no problem. In the successor clause of the finite-plan recursion in [FH, lines 453–490](../../outputs/Finite-hat-games.tex#L453-L490), the local map's value must embed into the endpoint. Identity is sufficient when they coincide. All incoming-argument counts are still **strictly** below \(T_{i,e}\), by the small family bound at the cofinally many successor indices and \(\bar\kappa_i<T_{i,e}\). At nonzero limit \(t\) the finitely many chosen scales have distinct regular lengths \(T_{t,e}\) in \((\bar\kappa_t,|Z(b_t)|]\). The club intersections retain strict inequalities between scale lengths. The endpoint itself need not be one of the preserved regulars.

For the successor transfer of [§4 of the elementary argument](../../outputs/Fairness-across-cardinals.tex), cardinality of \(X\) is used in the intermediate model. The enumeration in the extension has **ordinal** length \(X\). Descent by closure codes this enumeration by a subset of \(X\times X\). The support bounds and the partition of the default addresses are made in the intermediate model. They only require the fixed injections and enumeration thereafter. Hence a later collapse of \(X\) does not invalidate the game argument.

## 5. Combining the levels

Suppose we have reached an infinite endpoint \(T\) by the elementary steps and have a family on \(T\) of size at most \(T\) witnessing fairness for \(s\) seats and all guess lengths. Use the bounded preparation of [§8 of the elementary argument](../../outputs/Fairness-across-cardinals.tex), which makes only finitely many power-set adjustments below \(\eta_*\). The preservation lemma applies to all the sufficiently high partial strongs. For the singleton \((\infty)\) take \(T\) immediately after the initial Cohen step, with one family for each finite team size.

Take the system above \(b\ge2^{2^T}\), fixing the first normal point \(b<\nu_0<b_0\) with both \(\nu_0,b_0\) inaccessible. At zero the surviving orders add no sequences of length \(<b_0^+\) into \(Z(b_0)\). Use the fixed ground factor

\[
           J=\operatorname{Fn}_{<T^+}(Z(b_0),T).
\]

Its conditions have unchanged codes at every adjacent cut. Its size in any such intermediate universe is at most \(X\). In the pre-final universe it is \(<T^+\)-closed and \((2^T)^+\)-Knaster. At zero, all the family bounds \((2^T)^{+n}\) lie below \(\nu_0<b_0<T_{0,2}\), for every finite \(n\). At every later successor, the analogous bound \((2^X)^{+n}\) is below \(\kappa_i<T_{i+1,2}\). Use the product at the cut with \(J\) in its lower factor. At the proper limits apply the finite-plan lemma of FH, using the hypotheses from Section 4.3 and the preceding successor families. Adding \(J\) preserves the required targets and the cofinality of each scale by small deciding antichains. It preserves the packing estimates by coding names with \(\bar\kappa_i\) entries for \(i>0\), and by closure for \(i=0\). All small tables supported on \(T\) are unchanged. The same one extension works for every finite team size in the countable-exponent case. Truncate at the inaccessible top. This proves the conditional ordered-range assertions of Section 1.

For the optional inaccessible breakpoints, the bounded reflection in [§9 of the elementary argument](../../outputs/Fairness-across-cardinals.tex) needs less than rank agreement through the ordinal \(Z^+\). In the larger construction choose a partial strong \(\sigma>b\) below \(\eta_*\), then the least available ceiling \(B>\sigma\). The forcing including \(J\) can be coded as an order on an ordinal at most \(Z=Z(B)\). A strength embedding at \(\sigma\) as in Section 2 has \(j(\sigma)>Z\) and target \(M\supseteq H_{Z^+}\). Every subset of any ordinal below \(B\) in the extension has a nice name of hereditary size at most \(Z\), so \(M[G]\) and \(V[G]\) agree on these subsets. In particular they agree on every smaller stack space and on all the ground \(T\)-codes. Inaccessibility of \(B\) descends to \(M[G]\) by the outer regularity and the smaller power-set bounds, witnessed also by well-order codes on ordinals below \(B\). Any list in \(M[G]\) is a list on the same stacks in \(V[G]\), and any finite counterdeal in \(V[G]\) already belongs to \(M[G]\). Thus the bounded forcing conclusion reflects to a forcing of size and rank below \(\sigma\), with an inaccessible top between \(b\) and \(\sigma\). The small-forcing lemma allows repetitions, including the elementary change at each obtained top. This uses the countable-exponent hypothesis for the very first top and only finitely many exponents thereafter.

## 6. A lower bound for every finite final value above two

The following argument is independent of the extender forcing. Suppose \(s\ge3\) and for just one \(k\ge2\) we have \(F_k(K)\ge s\) at every infinite cardinal \(K\). This applies to any ordered range with finite final value \(s\). For every infinite strong limit \(\mu\),

\[
                             2^\mu\ge\mu^{+(s-1)}.
\]

Indeed if \(2^\mu\le\mu^{+(s-2)}\), the successive-maxima lottery of [Lemma 2 of the elementary argument](../../outputs/Fairness-across-cardinals.tex) gives the \(s\) seats a list value at least \((s-1)2^{-k}+1/2>s2^{-k}\). For \(s=3\) the same cardinal-arithmetic bound follows from mere four-player loss everywhere at three guesses by the deterministic two-maxima argument.

Use the standing hypothesis of [Gitik and Mitchell](https://arxiv.org/pdf/math/9507214#page=5) that there is no sharp for an inner model with a strong cardinal. Let \(\mathcal K\) be their core model. For any singular strong limit \(\mu\) of uncountable cofinality \(\delta\), put \(\rho=(\mu^{+(s-1)})^V\). The predecessor of this successor cardinal in the ambient universe is regular and greater than \(\mu\). By [Gitik–Mitchell, Theorem 3.1](https://arxiv.org/pdf/math/9507214#page=30),

\[
        o^{\mathcal K}(\mu)\ \ge\
        \begin{cases}
         \rho &\delta=\omega_1,\\
         \rho+\delta &\delta>\omega_1 .
        \end{cases}
\]

Here \(o\) denotes their order type of the full extender indices, and the sum is ordinal. Since internal successors cannot exceed the ambient successors, the bound in particular gives the internal \(\mu^{+(s-1)}\). For universal fairness use \(\rho=(\mu^{+\omega})^V\) instead, by applying the arithmetic estimate to every finite \(s\). The parameter is then a limit cardinal, and \(2^\mu\) actually exceeds it by König's theorem.

This extends the iterated stationarity observation in [§10 of the elementary argument](../../outputs/Fairness-across-cardinals.tex) to the finite final values. In \(\mathcal K\) start with the class \(C_0\) of measurables \(\mu\) with \(o(\mu)\ge\mu^{+(s-1)}\), or with \(o(\mu)\ge\mu^{+\omega}\) under universal fairness. Form intersections at limit stages and put

\[
 C_{\alpha+1}=\{\mu\in C_0:C_\alpha\cap\mu\text{ is stationary in }\mu\}.
\]

The recursion is performed below each fixed height. Every ambient singular strong limit \(\mu\) with \(\operatorname{cf}\mu\ge\aleph_{\alpha+1}^V\) belongs to \(C_\alpha\). The theorem gives the base case. At a successor take an increasing continuous cofinal sequence of strong limits above \(\delta=\operatorname{cf}\mu\) of length \(\delta\ge\aleph_{\alpha+2}^V\). Each internal club in \(\mu\) stays club externally. Its preimage meets the stationary set of indices of cofinality \(\aleph_{\alpha+1}^V\) in \(\delta\). The strong limit there belongs to \(C_\alpha\) by induction. Limits follow by intersection. Such \(\mu\) occur arbitrarily high for each \(\alpha\), by taking suprema of continuous sequences of strong limits of the required regular length.

Consequently even the global four-player loss gives this lower bound with \(s=3\), subject only to the core-model alternative just stated. This does not identify the exact consistency strength.
