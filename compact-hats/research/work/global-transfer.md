# Transfer through a singular limit by finite plans

This is a conditional combinatorial lemma in the final universe. It applies also at an index \(\alpha=\bar\kappa_\alpha\). Its proof never requires an elementary submodel containing every index below \(\alpha\).

## Hypotheses

Let \(\alpha\) be a limit ordinal, \(K=\bar\kappa_\alpha\), \(\rho=\operatorname{cf}\alpha\), \(\sigma=\rho^+\). Let \(\bar\kappa_r=\sup_{b<r}\kappa_b\) for a strictly increasing sequence of infinite cardinals. Assume \(K\) is a singular strong limit. In particular \(\rho=\operatorname{cf}K<K\) and \(|\alpha|\le K\). Levels are ordered from small to large by their indices. We can restrict to a final segment of the indices, so all sizes used below are infinite and \(\sigma<\bar\kappa_i\) there.

* The position cardinals \(\Theta_t\) increase, with \(\Theta_t<\kappa_t\) for \(t<\alpha\), and \(\Theta_\alpha=2^K\). At each nonzero limit \(t\le\alpha\), the cardinal \(\bar\kappa_t\) is singular strong limit and \(\Theta_t=2^{\bar\kappa_t}\). More generally it suffices to have the limit encodings below. At each index \(d\) used for packing, \(\Theta_d^{<\bar\kappa_d}=\Theta_d\).
* For each of four roles \(e\), let \(T_{r,e}\) be regular cardinals with \(\bar\kappa_r<T_{r,e}<\Theta_r\). Fix maps
  \[
  h_{r,e}^u:\Theta_{r+1}\longrightarrow T_{r,e}\subseteq\Theta_r
       \quad(u<T_{r,e}).
  \]
  For each \(A\subseteq\Theta_{r+1}\) of size \(<T_{r,e}\), the restrictions \(h_{r,e}^u|A\) are injective for all sufficiently large \(u<T_{r,e}\).
* For each \(e\) there is a scale \(\langle f^e_\beta:\beta<\Lambda_e\rangle\) in \(\prod_{r<\alpha}T_{r,e}\) strictly increasing and cofinal under domination off a bounded set of indices. The four \(\Lambda_e\) are distinct regular cardinals. They are \(>K\) by diagonalization and \(\le 2^K\) by counting. Indeed for any \(\le K\) functions indexed by \(\zeta<K\), at coordinate \(r\) exceed the values of all indices \(\zeta<\bar\kappa_r\). The proof also works for jointly co-bounded restrictions to a final segment.
* There is a cofinal set \(D\) of smaller indices \(i\) with a family \(W_i\subseteq 2^{\Theta_i}\) of size \(w_i<\min_eT_{i,e}\) on which every finite nonempty list of four-player strategies admits one deal with average number of successful players at most \(c\). The main case is \(m=3\) distinct positions and \(c=1/2\). Only \(i\in D\) are used as game levels.

**Conclusion.** There is a family \(W\subseteq 2^{\Theta_\alpha}\) of size at most \(\Theta_\alpha\) with the same finite-list bound. For \(c<1\) this excludes a winning strategy.

## Small ladders available in the final universe

For each \(\Lambda=\Lambda_e\) there is a list \((a_\gamma)_{\gamma<\Lambda}\) of subsets of \(\Lambda\) of size at most \(\sigma\), a stationary \(S\subseteq\{\delta<\Lambda:\operatorname{cf}\delta=\sigma\}\), and, for \(\delta\in S\), a strictly increasing cofinal sequence \(U_\delta\) of order type \(\sigma\) in \(\delta\), each proper initial segment of which equals some \(a_\gamma\) for \(\gamma<\delta\).

To verify this, use \(2^{\sigma^+}<K<\Lambda\). Choose a club \(C_\xi\) in every \(\xi<\Lambda\) of cofinality \(\sigma^+\), of order type \(\sigma^+\). List all size \(\le\sigma\) subsets of all these clubs in length \(\Lambda\), with repetitions as needed. For any club \(E\subseteq\Lambda\), choose a strictly increasing continuous sequence \((v_j)_{j<\sigma^+}\) in \(E\). At each successor choose \(v_{j+1}\) so large that any subset of \(\{v_i:i\le j\}\) occurring anywhere on the list has an occurrence before \(v_{j+1}\). There are at most \(2^\sigma\) requests at that step. Set \(\xi=\sup_j v_j\), of cofinality \(\sigma^+\). The range of \(v\) meets \(C_\xi\) in a club in \(\xi\). Its first \(\sigma\) points have supremum \(\delta\in E\) of cofinality \(\sigma\). Each proper initial segment of these points is included in some \(\{v_i:i\le j\}\) with \(v_{j+1}<\delta\), and was listed since it is contained in \(C_\xi\). This proves stationarity. Attach superscripts \(e\) for the four systems.

## Maps and finite plans

Fix a role \(e\) for the moment. A plan \(P\) is a function on the finite binary strings into \(\Lambda_e\) which is 0 except at finitely many strings. A plan on \(U\) is one whose values lie in \(U\cup\{0\}\). The two subplans \(P_0,P_1\) are the restrictions below the two children, with addresses reindexed from the child. A plan on an infinite set of size \(\le\sigma\) has at most \(\sigma\) possible choices in total. Nodes not prescribed during any finite construction retain 0.

For \(i\le t\le\alpha\) define \(L^P_{t,i}:\Theta_t\to\Theta_i\) by recursion on \(t\).

1. For \(t=i\), use the identity.
2. For \(t=r+1>i\), apply \(h_{r,e}^{\,f^e_{P(\varnothing)}(r)}\), then \(L^{P_0}_{r,i}\).
3. For a limit \(t>i\), choose once and for all \(\ell_t<t\) with \(\operatorname{cf}t<\bar\kappa_{\ell_t}\) and set \(d=\max(i,\ell_t)\). Encode a member of \(\Theta_t\) as a vector of \(\operatorname{cf}t\) symbols in sets \(\Theta_{b_\xi}\), with \(d\le b_\xi<t\). Such an injection exists by coding the restrictions of a subset of \(\bar\kappa_t\) to cofinally increasing smaller initial segments. Each restriction space has size \(<\bar\kappa_t\), and the position cardinals below \(t\) are cofinal there. Apply \(L^{P_0}_{b_\xi,d}\) to every symbol with the **same** subplan \(P_0\). Pack the output vector by an injection into \(\Theta_d\), using \(\operatorname{cf}t<\bar\kappa_d\), then apply \(L^{P_1}_{d,i}\). All encodings and injections are fixed independently of the plan.

Write \(F_i^{e,\delta}\) for the single map from \(\Theta_\alpha\) into \(\Theta_i\) packing, by an injection, the vector of \(L^P_{\alpha,i}\) over **all** plans on \(U^e_\delta\). This uses \(\Theta_i^\sigma=\Theta_i\) for \(i\in D\) on a final segment. Use those \(i\) only. The family of candidate stacks is now fixed, before any strategy is given:

\[
 W=\{w\circ F_i^{e,\delta}:i\in D,\ e\text{ a role},\
             \delta\in S_e,\ w\in W_i\}.
\]

This has size at most \(2^K\). There is no choice of a plan depending on the hidden stack in the definition of the lifted game.

**Arity bound.** Fix one plan and one input in a full evaluation. For each \(r\) there are at most \(\bar\kappa_r\) invocations of \(h_{r,e}\) in that evaluation. Induct on \(t\). A successor step at \(r+1\) makes just one and all later calls have lower rank. For a limit step with \(d>r\), only the post-packing call can reach \(r\). With \(d\le r\), only the symbol calls can reach \(r\) and there are at most \(\operatorname{cf}t<\bar\kappa_d\le\bar\kappa_r\) of them. This counts occurrences across all symbols even though their subplan is shared.

## The simultaneous injectivity argument

Take any finite nonempty list of proposed strategies on \(W\). For role \(e\), choose temporarily the other three labels \(\delta_b\in S_b\). For \(i\in D\), let \(X_i\subseteq\Theta_\alpha\) be the set of all positions the strategies might ask role \(e\) to announce on visible inputs \(w_b\circ F_i^{b,\delta_b}\), \(w_b\in W_i\). Enlarge \(w_i\) to be infinite if necessary. Then \(|X_i|\le w_i\), and **no** \(\delta_e\) has yet been used in computing this family.

For each \(\gamma<\Lambda_e\) and each rank \(r\), collect the incoming arguments of all invocations of \(h_{r,e}\) when computing \(L^P_{\alpha,i}(z)\), for \(i\in D,\ i\le r,\ z\in X_i\), and all plans on \(a^e_\gamma\). Call this set \(A_\gamma(r)\). The arity bound shows \(|A_\gamma(r)|<T_{r,e}\) for every sufficiently large \(r\). In detail there are at most \(\bar\kappa_r\) earlier levels, each earlier \(w_i<\kappa_i\le\bar\kappa_r\), and the possible current \(w_r<T_{r,e}\). The number of plans is at most \(\sigma<\bar\kappa_r\). Let \(b_\gamma(r)<T_{r,e}\) be a threshold above which the local maps are injective on this whole set. Use 0 for irrelevant early ranks. Take \(H_e(\gamma)<\Lambda_e\) so that

\[
 b_\gamma(r)<f^e_{H_e(\gamma)}(r)
 \quad\text{eventually in }r.
\]

Each \(H_e\) depends on the other three labels only. Choose the four labels in decreasing order of \(\Lambda_e\). At a step, the larger labels are fixed. There are fewer than \(\Lambda_e\) choices of the smaller labels together. Intersect the corresponding clubs of ordinals closed under their \(H_e\)'s, then take \(\delta_e\) in that intersection and \(S_e\). Thus in the actual tuple all four functions satisfy \(H_e[\delta_e]\subseteq\delta_e\).

Fix the resulting tuple. For each proper initial segment \(U^e_\delta\restriction j\), \(j<\sigma\), take a code \(\gamma_j<\delta=\delta_e\) from its list, then choose
\(\beta_j\in U^e_\delta\) above \(H_e(\gamma_j)\). The scale gives

\[
 f^e_{\beta_j}(r)> b_{\gamma_j}(r)
 \quad\text{for all }r\ge r_j
\]

for some \(r_j<\alpha\). Since \(\sigma>\rho=\operatorname{cf}\alpha\) is regular, there is an unbounded set of \(j\)'s for which one common cutoff suffices. Take a common cutoff \(r_*\) for all four roles. Consequently, for every finite plan on \(U^e_\delta\) and **every** rank \(r\ge r_*\), a label in \(U^e_\delta\) can be chosen making \(h_{r,e}\) injective on all the current incoming arguments at rank \(r\) for that plan. Indeed all its nonzero labels belong to a sufficiently long initial segment with good index \(j\).

We spell out why this local assertion gives separation. Fix \(i\in D\) above the cutoff and two distinct \(z,z'\in X_i\). Start with the zero plan. Follow the two evaluations together, prescribing only finitely many nodes so that their outputs differ. At a selected successor call with unequal incoming arguments, those arguments are already determined by earlier choices. The full current plan, with unspecified nodes at 0, shows these arguments belong to the relevant \(A_{\gamma_j}(r)\). Set the current node to the promoting label \(\beta_j\) just obtained. It preserves inequality under the local map. Continue down its child. At a selected limit call, choose one symbol where the two encodings differ, and recursively arrange inequality of its two outputs at \(d\) by choices in the first child. Those choices also operate on every other symbol. Equality or inequality at those other symbols is immaterial, since the chosen symbol alone forces the two packed values to differ. Freeze the first child, and recursively arrange inequality after the post-packing call in the disjoint second child. The two selected inputs in that second child are now fixed.

This is a well-founded induction on the upper index \(t\) of a selected call. An identity requires no work, a successor requires one enlargement and one lower call, and a limit requires two lower calls in succession. Thus it makes finitely many prescriptions even if the full evaluation involves many symbols. Changes within a chosen subtree cannot modify its selected incoming arguments, which depend only on its ancestors and previously frozen disjoint subtrees. When a subplan acts on several parallel symbols, just one of them was selected for that subtask. The unselected symbols have no obligations. This proves that one of the parallel plans distinguishes \(z,z'\). Since the final vector retains every plan, \(F_i^{e,\delta_e}\) is injective on \(X_i\) simultaneously for all pairs.

Finally choose any such \(i\). On three visible \(W_i\)-stacks, lift them by the respective fixed maps, run the proposed strategy on \(W\), and apply the missing role's map to its announced positions, preserving the colors. The positions are distinct by injectivity on \(X_i\), and a player's entire announcement succeeds on the restricted deal exactly when it succeeds on the lifted deal. The finite-list bound on \(W_i\) gives the same bound for the proposed list on \(W\), as claimed.

## Scope

The proof needs actual local maps, the position packing estimates, and actual strictly increasing cofinal scales modulo the bounded ideal in the final universe. Distinct ordinary cofinalities without scales are not used as substitutes. The lemma does not construct the forcing extension realizing these data.
