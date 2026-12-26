# Three players never suffice, and a constraint on the scale method

These arguments address the four-player game of the December 17 notes. They give a uniform three-player lower bound and a limitation on direct generalizations of the scale construction. The four-player consistency question is separate.

## Projection of a closed cover

For \(y\in 2^S\), write \([y]\) for its full fiber in \(2^L\). If \(\kappa\) is infinite, at most \(\kappa\) closed sets \(C_t\subseteq 2^L\) cover a set \(B\) depending on at most \(\kappa\) coordinates, then there is \(S\subseteq L\) of size at most \(\kappa\) containing those coordinates such that
\[
 C'_t=\{y\in 2^S:[y]\subseteq C_t\}
\]
still cover the projection of \(B\). Each \(C'_t\) is closed by intersecting sections.

Start \(S_0\) with the prescribed coordinates. At step \(n\), for each \(t\) and finite partial assignment \(p\) in \(S_n\), consider all nonempty finite partial assignments \(q\) off \(S_n\) for which \([p\cup q]\cap C_t=\varnothing\). If there is no family of more than \(\kappa\) such \(q\)'s with pairwise disjoint domains, put all the coordinates of a maximal disjoint family into \(S_{n+1}\). Keep all earlier coordinates. Let \(S=\bigcup_n S_n\). The size bound follows by counting.

Suppose \(y\in 2^S\) belongs to the projection of \(B\) but to no \(C'_t\). For each \(t\), some extension of \(y\) avoids \(C_t\). Take a finite witness \(p\cup q\), where \(p\subseteq y\) and \(q\) is off \(S\). If \(q\) is empty, every extension of \(y\) already avoids \(C_t\). Otherwise choose \(n\) with \(\operatorname{dom}(p)\subseteq S_n\). A maximal disjoint family as in the construction could not have been added for \(p,t\), as \(q\) misses all of \(S\). Thus there are more than \(\kappa\) pairwise disjoint possible outside assignments at step \(n\). Recursively over at most \(\kappa\) indices, choose one avoiding \(S\) and all coordinates already chosen. All choices extend simultaneously to a point of \(B\) outside every \(C_t\), a contradiction.

## An asymmetric two-space inequality

Use fair product probability. Let \(X=2^K\), \(Y=2^L\). Each of a family of distinct tests \(F_t\subset X\) specifies a pattern up to complement on exactly \(m\ge2\) distinct coordinates, with probability \(q=2^{1-m}\). Let \(B\subseteq Y\) be countably supported Borel and covered by closed \(C_t\subseteq Y\). Suppose for every \(x\in X\) some clopen \(E\subseteq Y\) satisfies
\[
 \mu(E\cap B)\le d,\qquad
 \bigcup_{t:\ x\notin F_t}(C_t\cap B)\subseteq E.
\]
Then
\[
 (1-q)\mu(B)\le d.
\]
No regularity of the choice of \(E\) as a function of \(x\) is required.

Induct on the number of tests. Apply the projection lemma with \(\kappa=\max(\aleph_0,|\{t\}|)\), retaining the coordinates of \(B\). Replace \(Y\) by \(2^S\), each \(C_t\) by \(C'_t\), and use the universal fiber of each \(E\), a clopen set of cost no greater than the original. Thus there are at most \(\kappa\) clopens to consider. In the finite or countable case, partition \(B\) measurably by first covering index, with cell measures \(b_t\). For every \(x\) the sum of \(b_t\) over failed tests is at most \(d\). Integrating over \(x\) gives the inequality.

Now let \(\kappa\) be uncountable. For a clopen \(E\) of cost at most \(d\), put \(N_E=\{t:C_t\cap B\not\subseteq E\}\). Call \(E\) small when \(|N_E|<\kappa\). Any partial assignment on fewer than \(\kappa\) coordinates of \(X\) extends to an \(x\) excluding all nonsmall \(E\) from witnessing the hypothesis. Indeed, in a recursion of length at most \(\kappa\), choose for each such \(E\) a \(t\in N_E\) with a fresh coordinate in its support. Fewer than \(\kappa\) distinct tests lie wholly in the previously assigned coordinates. One fresh coordinate suffices to violate a specified shape, by first setting the other bits arbitrarily if necessary. This works for singular \(\kappa\) too. In particular there are small \(E\)'s.

Fix \(\epsilon>0\). Choose finitely many small \(E_i\) such that \(R=B\cap\bigcap_i E_i\) has measure \(r\) within \(\epsilon\) of the infimum over all such finite intersections. Every small \(E\) has \(\mu(R\setminus E)\le\epsilon\). The set \(B'=B\setminus R\) is covered by the \(C_t\) with \(t\in T'=\bigcup_i N_{E_i}\), a set of size below \(\kappa\). Any \(x\) on the supports of \(T'\) extends to exclude all nonsmall \(E\) by the preceding paragraph. Use a witnessing small \(E\) for the extension. It covers all the relevant failed classes in \(B'\) at cost at most \(d-r+\epsilon\) there. Induction yields
\[
 (1-q)(\mu(B)-r)\le d-r+\epsilon,
\]
and letting \(\epsilon\) tend to zero proves the claim.

## Application to hats

Suppose three players \(A,B,C\) can guarantee one exact \(m\)-guess for all deals, where \(m\ge3\). Fix \(A\)'s stack \(a\). Let \(B\)'s stack be \(x\), and \(C\)'s stack \(y\). Allow all four combinations of complementing \(a\) and \(x\). Player \(C\)'s exact successes on those combinations give a union \(E_x\) of four clopen cylinders in \(Y\), of measure at most \(4\cdot2^{-m}\). Whenever \(y\notin E_x\), players \(A\) and \(B\) together must cover all four combinations. Each can cover at most two, by pairing deals that flip only their own stack. Hence \(B\) must succeed on one of the two deals with \(a\) unflipped. Equivalently \(x\) satisfies the shape test \(F_{t(y)}\) given by \(B\)'s announcement on seeing \(a,y\).

Use \(C_t=\overline{\{y:t(y)=t\}}\) for the distinct shape tests. If \(x\notin F_t\), the whole \(C_t\) is contained in \(E_x\) by closedness. The inequality with the full \(Y\) as base gives \(1-2^{1-m}\le4\cdot2^{-m}\), contradicting \(2^m>6\). This proof applies to arbitrary stack lengths and uses no measurability of the strategies.

## Necessary common cofinality for a fixed narrow-slalom approach

Let \(\lambda\) be infinite regular. Suppose that for every \(\alpha<\lambda\) there is a sequence \(S^\alpha_n\subset D_n\) of size \(<w_n\) such that every \(x\in\prod_nD_n\) belongs eventually to \(S^\alpha_n\) for every sufficiently large \(\alpha\). For any regular infinite \(\theta_n\) between \(w_n\) and \(|D_n|\), choose injections \(j_n:\theta_n\to D_n\), and put
\[
 g_\alpha(n)=\sup\{\xi+1:\xi<\theta_n,\ j_n(\xi)\in S^\alpha_n\}<\theta_n.
\]
Every element of \(\prod_n\theta_n\) is strictly eventually dominated by every sufficiently late \(g_\alpha\), by applying the hypothesis to its coordinatewise image. Recursively choose a cofinal subsequence of length \(\lambda\) increasing modulo finite, using regularity at each stage to exceed all the earlier thresholds. This is a scale. In particular a failure of common true cofinality obstructs this fixed system of narrow slaloms. It does not obstruct variable supports or general strategies.

## Passing arbitrary inner limits by coding descending trees

This is a combinatorial supplement to the four-distinct-cofinalities route. It replaces all interior limit hashes with fixed injections. It does not construct the forcing needed to supply the hypotheses.

Let \(\rho\) be infinite regular, and let \((K_\ell:\ell<\rho)\) be nondecreasing infinite cardinals. Put \(K=\coprod_{\ell<\rho}K_\ell\). Assume for each nonzero limit \(\eta<\rho\)
\[
 K_\eta\le\left|\coprod_{\ell<\eta}K_\ell\right|^\rho.
\]
For instance this holds when \(\kappa_\eta=\sup_{\ell<\eta}K_\ell\) is strong limit, \(\operatorname{cf}\kappa_\eta\le\rho\), and \(K_\eta\le 2^{\kappa_\eta}\). Indeed a subset of \(\kappa_\eta\) is coded by its restrictions to a cofinal sequence of initial segments, each of whose powersets has size below \(\kappa_\eta\). Fix witnessing injections \(c_\eta\) from \(K_\eta\) into this power.

Fix a target \(j<\rho\) with \(K_j^\rho=K_j\) and a width \(w\ge\rho\). For each \(\ell\in[j,\rho)\) let \(h_{\ell,r}:K_{\ell+1}\to K_\ell\) be available maps indexed by labels \(r\). The following local selection hypothesis may be relativized to a model \(H\) containing the data. For every \(X\in H\), \(X\subseteq K_{\ell+1}\), \(|X|\le w\), there is an \(r\in D_\ell\subseteq H\) for which \(h_{\ell,r}\restriction X\) is injective. For example, if the labels run through a regular \(T_\ell>w\), each pair of distinct inputs collides on only a bounded set of labels, and \(D_\ell\) is cofinal in \(H\cap T_\ell\) for an elementary \(H\), use in \(H\) the supremum of the collision bounds of the pairs in \(X\).

If \(H\prec H_\chi\) contains \(\rho+1\) pointwise, is closed under sequences of length at most \(\rho\), and contains the fixed coding maps, then each \(X\in H\), \(X\subseteq K\), \(|X|\le w\), admits an injective compression into \(K_j\) from a uniform menu of profiles of at most \(\rho\) labels in the \(D_\ell\). Every profile and compressed map belongs to \(H\). If \(|D_\ell|\le\theta\) and \(\theta^\rho=\theta\), the menu size is at most \(\theta\). The menu itself need not belong to \(H\).

For the proof, use separate roots for each \(\ell<\rho\), and the following tree for each root. At a node labelled \(\eta\le j\), use the fixed inclusion into \(K_j\). At a successor node \(\eta=\ell+1>j\), use a single chosen map \(h_{\ell,r}\) and then the child map at \(\ell\). At a limit node \(\eta>j\), apply \(c_\eta\) and, for each component, retain the originating lower-block tag \(b<\eta\) and use the child map for block \(b\) on its tagged value. Encode the resulting \(\rho\)-tuple of pairs in \(K_j\). One child per tag suffices, shared by all components of that tag. At the roots retain the root tag too. Fix all coding injections in advance. The forest has at most \(\rho\) nodes, since nodes are indexed by finite strictly descending sequences of ordinals below \(\rho\). It is well founded even if the finite path lengths are unbounded. Thus the maps are defined by well-founded recursion.

To choose the profile, first split \(X\) by root. At each successor, select a label making the hash injective on the arriving set and pass its image to the child. At a limit, send to each child the union of all components of its tag in the codes of the arriving values. Every arriving set still has size at most \(w\), as multiplication by \(\rho\) does not increase \(w\). Every arriving set belongs to \(H\), inductively on finite path length, since the chosen ancestor labels belong to \(H\). All labels can therefore be selected. Injectivity on arriving values follows by well-founded induction. In the limit case two distinct codes differ at a component, whose tag is preserved or whose child images differ. The full profile belongs to \(H\) by closure.

For four players put such menus at every sufficiently late target \(j\), with one family of sizes bounded by \(\theta_i\) for each player \(i<4\). A whole sequence of profiles for all these targets still has at most \(\theta_i^\rho=\theta_i\) possibilities. When selecting for the highest remaining player, one must handle all possibilities of the unselected smaller profiles. The union of the corresponding tests is in \(H\) if the smaller menus, or a code covering them with the requisite sizes, are in \(H\). Closure under \(\rho\)-sequences alone does not put those menus in \(H\). It suffices instead for each local successor to take a common bound on fewer than \(\operatorname{cf}(\sup(H\cap T_{\ell,i}))=\theta_i\) many bounds in \(H\), one per arriving test set. The same profile then preserves injectivity separately on every arriving test, which is exactly what the reduction needs.

## Scale check for the permanent-vector construction

The finite plans in the separate global transfer argument supersede the preceding inner-limit construction. In particular they do not require that the cardinality of the index set be its cofinality. Here are checks for the forcing of the four cofinal scales. They use the strong Prikry and guide quotient lemmas of the construction.

Fix an active ceiling \(\alpha\) of limit index, with \(B=b_\alpha>\lambda=\bar\kappa_\alpha\) and \(\Theta=B^{+8}\). Work in its lower segment. For \(i<\alpha\) above the current support, use the common domain \(d^*=N\cap\Theta\) from the elementary submodel sweep. For an object \(\mu\) at \(i\) over \(\nu\), let \(L\) be the projected lower forcing with parameter \(b=s_i(\nu)\). The projected lower start \(t_0(\mu)\) includes the new permanent top vector. Write \(r_0(\mu)\) for the prescribed rectangle. Write \(u_\mu\) for the upper tuple with \(f_i\) overwritten at \(\mu\) and with the normal address fixed, omitting the active rectangle. Set \(T=b^{+8}\) and \(\tau=b^{+e}\).

### Decisions and transport

For each \(t\) extending \(t_0\), with arbitrary finite extra lower support, keep the maximal antichain of improved rectangles on the common domain. Each member \(s\) has a recorded lower extension \(t_s\) of \(t\) and \(\gamma_s<\tau\). The tuple \((t_s,s,u_\mu)\) forces \(\dot g(i)=\gamma_s\). In obtaining the tuple by the strong Prikry property, the test on the upper forcing quantifies over a lower extension of \(t\) and an extension of the transported trial rectangle. The test is dense because these components can be reinserted, then an extension deciding \(\dot g(i)\) can be projected back to the upper forcing. There are at most \(T\) lower choices, at most \(\tau\) values, and at most \(\kappa_i\) rectangles pulled back to the fixed domain of the strengthened tuple. All subsequent critical points are greater than \(\kappa_i\). A homogeneous fully compatible tree therefore gives a single triple of witnesses. By predensity it really forces the recorded value.

Take all pairs \((t_s,s)\), allowing stronger pairs. They are dense below \((t_0,r_0)\) in \(L\times\mathcal D_b(d^*)\). For any input \((t,r)\), choose an entry in the antichain for this \(t\) compatible with \(r\), and strengthen \(r\) to include it. Two compatible records give identical values, by reinsertion with the common upper tuple. Thus these data specify an ordinary name for an ordinal below \(\tau\).

The name still controls actual extensions that activate higher points or add new rows. Suppose \((\widehat t,\widehat r)\) forces the name to be below \(\beta<\tau\). Consider any extension \(v\) of \((\widehat t,\widehat r,u_\mu)\) in the original forcing. The higher activations transport \(d^*\) by an injection \(J\) into the active \(f_i\)-domain of \(v\). They leave the lower part strictly below \(i\) unchanged. Restrict the active rectangle of \(v\) to \(J[d^*]\), retaining the lengths, and pull it back by \(J\). Together with the actual lower \(t'\) of \(v\) the pulled-back pair in lower-first order extends \((\widehat t,\widehat r)\). Choose a stronger deciding pair \((t'',s)\). Replace the actual lower part by \(t''\). The transported \(J_*s\) and the full rectangle of \(v\) have a common extension on its current domain by completeness for subrows. No enlargement of the active domain is needed. The upper components already extend the original common tuple. This gives an extension of \(v\) forcing the recorded value, below \(\beta\). Since \(v\) was arbitrary, the bound holds in the full forcing.

### Choosing a bound and lifting it at the seed

Project the lower top vector and the active rectangle to their components with indices at least \(e\). Retention of obsolete entries in a permanent vector is important here. Every high strengthening lifts by changing just the designated components. In the high extension, the quotient is \(\tau\)-cc. Indeed the lower quotient has the asserted chain condition by the guide argument, while the low active rectangles are \(\tau\)-Knaster by the same tagged-row delta system. For \(e=2\) there are no low active rectangles and the lower quotient has the stronger \(\bar\kappa_i^{++}\)-cc. The high product is \(<\tau\)-closed. The possible values on a maximal antichain deciding the name in the quotient are bounded below \(\tau\). Strengthen the high condition to decide such a strict bound. In particular, below each initial pair the set of high components giving a bound is dense in the corresponding high cone.

At the seed, first strengthen the lower high coordinates to the actual earlier high guide vector, which belongs to \(M_i\) by the small representative codes. In \(M_i\) the set of high active rectangles for which there exist a further high lower guide and a strict bound is dense below the old high seed rectangle. Take an internal maximal antichain refining this set. An external high guide at \(i\) can be extended to meet this antichain by regular embedding on the internal rows. This ordering of the two choices avoids needing a projection of an arbitrary external guide onto all the rows of \(j_i d^*\). Retain the witnessed strengthened earlier guides and the chosen high active rectangle. Fill the earlier low guide coordinates with their actual values and the active low rectangle coordinates with the old ones. The earlier ordinary data remain unchanged. This yields (after representing and thinning) the required lower and active bound at the objects, to which the preceding transport argument applies. Subsequent strengthened permanent guides preserve the bound and need no changes to frozen lower levels.

### Reading the threads

For a column \(\xi<\Theta\), fix a generic condition placing it in all the domains above its finite support. To read the value at such \(i\), extend within the generic to activate \(i\), and evaluate \(\xi\) through the newly active \(f\)'s in descending index order, ending at \(f_i\). An activation at a higher index overwrites precisely the old lower row labels by the object values and transports the lower domains by this same row injection. Consequently the result on old rows does not change on inserting another higher point, and direct extensions preserve it. Different starting conditions for the same column agree on a tail by taking a common generic extension. For a comparison \(\xi<\zeta<B^{+e}\), the requirement that an object contain both columns and give increasing values below \(b^{+e}\) holds at every relevant seed. Thinning at every index above the finite support yields eventual strict increase. This argument works also at \(e=8\).

For domination, each chosen bound has seed value below \(B^{+e}\). Since \(|\alpha|\le\lambda<B\), choose \(\xi<B^{+e}\) strictly above all of them. After adjoining this column and upward thinning, every object on the remaining tail gives a value at \(\xi\) strictly above its bound. Predensity of the one-point branches at each selected index and the invariance of the readings prove strict eventual domination. The comparison with a different generic starting condition changes at most a bounded set of indices, even when \(|\alpha|=\lambda\).
