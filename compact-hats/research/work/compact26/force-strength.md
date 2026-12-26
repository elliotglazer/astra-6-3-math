# Forcing GCH at the exact successor rank

**Claim.** Over ZFC, the consistency strengths of “there is a \((\kappa+\omega+3)\)-strong cardinal \(\kappa\)” with and without GCH are equal. Addition is ordinal. Strength here means a set-derived elementary embedding with critical point \(\kappa\), \(j(\kappa)>\kappa+\omega+3\) and \(V_{\kappa+\omega+3}\subseteq M\). This is a direct forcing argument. The converse implication is immediate.

## The relevant sizes

Put \(\alpha=\kappa+\omega+3\), \(B_i=|V_{\kappa+i}|=\beth_{\kappa+i}\) for \(i\le\omega+2\), \(L=B_{\omega+2}\), and \(S=V_\alpha\). All these are ground objects. In particular \(B_0=\kappa\).

By the seed-hull reduction use a witness \(j:V\to M\) such that every element of \(M\) is \(j(f)(a)\) with \(a\in S^n\), \(n<\omega\), \(f:V_\kappa^n\to V\). Indeed, take the indicated hull for the given witness and collapse. It is elementary by pointwise choice of witnesses, contains each member of \(S\) by projection and fixes them under collapse by transitivity of \(S\). It contains \(\alpha\) as the ordinal computed from the seed \(\kappa\). The embedding and its restrictions come from a set extender.

The models agree on \(V_{\kappa+\omega+2}\) and **every subset** of it. A pairing bijection in \(M\) on that infinite set lets \(M\) recover *every* ground binary relation on it. Comparing well-orders gives agreement on its cardinal \(L\), hence on \(\mathcal P(L)\), \(L^+\), and the \(B_i\) above. There is no assumption of agreement on the cardinality of \(\mathcal P(L)\).

Also \({}^{\kappa}M\subseteq M\) in \(V\). In a sequence of the representations above the image functions are available by applying \(j\) to the sequence of representing functions and restricting to \(\kappa\). A \(\kappa\)-sequence of finite tuples of seeds can be coded by a subset of \(V_{\kappa+\omega+2}\) using a pairing in \(M\), since each seed is a subset of this rank. This permits evaluation of the whole sequence in \(M\).

## The set iteration

Use the following uniform iteration \(P_\gamma\) of length \(\gamma\). At index \(\xi\) in the current extension set \(\mu=\aleph_\xi\) and force with sequences from the **set** \(\mathcal P(\mu)\) of length below \(\mu^+\), ordered by end extension. Thus the forcing is \(\le\mu\)-closed and the generic sequence enumerates the whole set. Use direct limits at ground strongly inaccessible indices and inverse limits at all other limit indices. Fix the usual bounded sets of representative names at successors, with all mixtures allowed. Equivalent presentations are identified. Using the set of subsets rather than a ground cardinal measuring it is important at the final stage.

For any ground inaccessible \(\eta\), each \(P_\xi\) for \(\xi<\eta\) has a presentation in \(V_\eta\) of size \(<\eta\), by the ordinary size recursion. In particular \(\eta\) is still inaccessible after any such initial segment. A tail after a stage treating \(\mu\) is \(\le \mu^+\)-closed. At a direct-limit index \(\eta\) above the cut, the union of at most \(\mu^+\) bounded supports below \(\eta\) remains bounded, since in the extension at the cut \(\eta\) is still inaccessible and \(\mu^+<\eta\). At the other coordinates take lower bounds in the successive extensions. Thus the cardinals already treated and their successors are preserved, and GCH holds at every cardinal treated.

At \(\kappa\), \(P_\kappa\subseteq V_\kappa\) has size at most \(\kappa\) and is \(\kappa\)-cc by Mahloness. For an alleged antichain of length \(\kappa\), on stationarily many inaccessible indices the supports of the corresponding conditions below the index are bounded there. Press down the bound and then the common initial part. An earlier condition on this stationary set is supported below a later index, so those two conditions are compatible. Together with the tail closure this preserves strong inaccessibility of \(\kappa\) and forces GCH below \(\kappa\). The same initial iteration occurs at the start of \(j(P_\kappa)\), since \(j\) fixes every bounded stage.


## Why the two models allow the same generic through the last relevant stage

Let \(W_i=V[G_{\kappa+i}]\) and set \(\mu_i=\aleph_{\kappa+i}^{W_i}\) for \(i\le\omega+2\). The cardinals \(\mu_i\) once computed persist. We verify that \(P_{\kappa+i}\) has a common dense presentation of size at most \(L\) in \(V\) and \(M\), and that
\[
             \mu_i\le B_i,\qquad |B_i|^{W_i}=\mu_i .
\]
At each such step, agreement on the previous presentation of size at most \(L\) gives agreement on *all* subsets of the ordinal \(L\) in the two generic extensions. Indeed nice names are coded by subsets of \(L\) via an enumeration in \(M\). Consequently the extensions also compute the same cardinals up to and including the successor of \(|L|\), by coding well-orders. For \(\mu_i\le L\) each condition of the next forcing can itself be coded by a subset of \(L\), using a well-order of a subset of \(L\) of order type below \(\mu_i^+\), decorated by subsets of \(\mu_i\). Thus this next iterand is exactly the same ordered set in the two extensions. In comparing names below, their codes can be decoded by these absolute procedures, with a default empty condition for invalid codes.

For finite \(i=n\) one can use presentations of \(P_{\kappa+n}\) of size \(\le B_n\). The base is \(P_\kappa\). Given the assertion at \(n\), the old \(B_n^+\) remains a cardinal at that point by the size bound, so \(\mu_{n+1}\le B_n^+\le B_{n+1}\). Since \(|B_n|=\mu_n\) in \(W_n\), the old \(\mathcal P(B_n)\) injects there into \(\mathcal P(\mu_n)\). The collapse gives \(|B_{n+1}|=\mu_{n+1}\) in \(W_{n+1}\). For the next presentation use **all** nice names for condition codes on \(B_n\) as in the preceding paragraph. There are at most \(2^{B_n}=B_{n+1}\) of them. They allow representation below each given stem without any strengthening of the stem, by mixing with the default and then using a nice name. These presentations therefore work together at the inverse limit. At \(\omega\) the full countable tuples are common to \(M,V\), and the size bound is
\[
       \prod_{n<\omega} B_{n+1}\ \le\ 2^{B_\omega}=B_{\omega+1}.
\]
Also \(\mu_\omega=\sup_n\mu_n\le B_\omega\), and \(|B_\omega|^{W_\omega}=\mu_\omega\).

Two checks at the singular step avoid any assumption of SCH.

* In \(W_\omega\) there is no cofinal map from \(\mu_\omega\) to the old \(B_\omega^+\). Each restriction to \(\mu_n\) already belongs to \(W_n\) by closure and has bounded range there by the size bound \(B_n\). The sequence of the resulting countably many bounds belongs to \(W_0\) by closure, and is bounded there. Thus \(\mu_{\omega+1}\le B_\omega^+\le B_{\omega+1}\).
* In \(W_\omega\), \(|\mathcal P(\mu_\omega)|\le |B_{\omega+1}|\). Code any subset by a sequence of indices for the nice names of its restrictions to \(\mu_n\) at step \(n\), each index below \(B_{n+1}\). Each such sequence is already in \(W_0\), where the forcing over the ground had size \(\kappa\). The possible names for these countable lists of ordinals below \(B_\omega\) number at most \((B_\omega^\kappa)^{\aleph_0}\cdot 2^\kappa\le 2^{B_\omega}\), by listing deciding antichains with their values. These bounds apply in \(M\) as well.

It follows that the iterand at \(\omega\), of size \(2^{\mu_\omega}\) there, has a name in \(M\) for an enumeration by \(B_{\omega+1}\) (repetitions allowed). This enumeration is still onto in the ambient extension by agreement on codes. Taking conditions given by single indices yields a common **dense** presentation of \(P_{\kappa+\omega+1}\) of size \(\le B_{\omega+1}\), since an index can be decided by strengthening the earlier part. As before \(\mathcal P(B_\omega)^V\) injects into the set enumerated by the collapse, so \(|B_{\omega+1}|^{W_{\omega+1}}=\mu_{\omega+1}\).

The next successor repeats the finite argument and gives the common presentation of size \(\le L\) up to \(P_{\kappa+\omega+2}\), and \(\Lambda:=\mu_{\omega+2}\le L\) with \(|L|^{W_{\omega+2}}=\Lambda\). The last iterand at \(\Lambda\) is common by the coding argument, even though we make no small-size claim about the resulting \(P_\alpha\). It preserves \(\mathcal P(\Lambda)\) by closure and collapses the size of the old seed set \(S\) to at most \(\Lambda^+\) *inside the target*, since \(S\) is bijective there in the ground with its power set of \(L\).

Thus, writing \(G=G_\alpha\), we have a common initial generic and
\[
 W=V[G],\qquad M_1=M[G]\subset W,\qquad
 V_\alpha^W\subseteq M_1,\qquad |S|^{M_1}\le\Lambda^+ .
\]
For the rank inclusion, GCH below \(\Lambda\) and inaccessibility of \(\kappa\) give \(|V_{\kappa+\omega+2}|=\Lambda\) in both models. They agree on \(\mathcal P(\Lambda)\), so induction through these ranks with enumerations in \(M_1\) gives agreement through \(V_\alpha\).


## Grouping the dense sets and lifting

In \(W\), \(M_1\) is closed under \(\kappa\)-sequences. For \(G_\kappa\) this follows by taking deciding antichains of size at most \(\kappa\) for \(\kappa\)-lists of ground names from \(M\), and using the ground closure. The rest of the iteration is \(\le\kappa\)-closed. Given a \(\kappa\)-sequence of elements of \(M_1\), choose a sequence of their tail names in \(M[G_\kappa]\). This is a sequence of ground objects for the tail, hence belongs to \(V[G_\kappa]\), and then to \(M[G_\kappa]\) by the first step.

In \(M_1\) let \(Q\) be the remaining tail of \(j(P_\kappa)\), starting at index \(\alpha\). It is \(\le\Lambda^+\)-closed internally, since its first stage treats \(\Lambda^+\). We use the ordinary presentation as a tail iteration, of size at most \(j(\kappa)\) in \(M_1\) by the direct limit at that inaccessible index.

Every dense open subset of \(Q\) is in \(H_{j(\kappa)^+}^{M_1}\) with bounded representative names for tail conditions. Its code as a pointed well-founded relation on a subset of \(j(\kappa)\) has a nice \(P_\alpha^M\)-name in \(H_{j(\kappa)^+}^M\), since the initial forcing in \(M\) has hereditary size below \(j(\kappa)\). Such a name has the form \(j(f)(a)\), where
\[
       f:V_\kappa^n\longrightarrow H_{\kappa^+},\qquad a\in S^n .
\]
Indeed, replace any values outside \(H_{\kappa^+}\) by a default. For fixed \(f\), in \(M_1\) evaluate those names among \(j(f)(a)\) for \(a\in S^n\) that decode to dense open subsets of \(Q\) and intersect these dense opens. This is a dense open subset by \(|S|^{M_1}\le\Lambda^+\) and the internal closure.

There are at most \((2^\kappa)^V\) functions \(f\) to consider, a family of size at most \(\kappa^+\) in \(W\) by the collapse at \(\kappa\). Meet these grouped dense sets in \(W\) by a descending recursion of length \(\kappa^+\). At every proper limit a cofinal subsequence of the previous conditions of length at most \(\kappa\) is in \(M_1\), so the lower bound exists. This gives \(H\in W\) generic for \(Q\) over \(M_1\). Since \(j\) fixes each condition in \(P_\kappa\) the lifting criterion gives
\[
              j_0: V[G_\kappa]\longrightarrow M[G*H].
\]

Write \(R\) for the segment of the source iteration from \(\kappa\) through \(\kappa+\omega+2\), and \(K\) for its generic, so \(W=V[G_\kappa][K]\). The filter generated by \(j_0''K\) is generic for \(j_0(R)\) over \(M[G*H]\). Indeed every element of this target still has a representation \(j_0(f)(a)\) with \(a\in S^n\) and \(f\) in the source of \(j_0\) with domain the *ground set* \((V_\kappa^V)^n\). For this, represent a \(j(P_\kappa)\)-name by \(j(g)(a)\) and evaluate the \(P_\kappa\)-names \(g(u)\) using \(G_\kappa\), replacing other entries by a default. When representing a dense open subset of \(j_0(R)\), we may similarly assume every \(f(u)\) is dense open in \(R\). Intersect these at most \(\kappa\) many sets in the source. The result is dense since \(R\) is \(\le\kappa\)-closed. An element of \(K\) in this intersection has image in the prescribed dense set. This proves the second lift
\[
          j_1:W\longrightarrow M[G*H][K^*].
\]
The target contains \(V_\alpha^W\) already in \(M_1\). The lifts are definable from the extender and set generics, so in \(W\) one may derive a set extender from \(j_1\).

## The global tail

Over \(W\) complete GCH by a fresh class iteration, treating the remaining aleph indices starting at \(\alpha\) by the same sequence collapses and taking inverse limits at every set limit. Every later tail has the closure of its first iterand. This is a progressively closed iteration, so ZFC is preserved by the class forcing theorem for such iterations, and no sequence of ordinals of length at most \(\Lambda^+\) is added. For the relevant theorem see [Reitz, *The Ground Axiom*, Appendix A, Lemma 94 and Theorem 95](https://arxiv.org/pdf/math/0609064#page=147). The use of Gödel–Bernays theory with global choice for this class forcing step is conservative for the set consistency statement.

For completeness take the extender at the second lift with generators \(V_\alpha^W\) and function domains the finite powers of \(V_\kappa^W\). The old extender remains a witness. No new subsets or countable lists of subsets of those domains are added, so its measures and coherence persist. An ill-founded descent in its ultrapower would yield a countable sequence of ordinal-valued functions on these domains with finite lists of seeds, which is already old. The part of the ultrapower below the image of \(V_\kappa^W\) is unchanged, since there are no new functions on these domains into \(V_\kappa^W\), and functions representing elements there can be taken to have this range. This preserves the rank inclusion and image bound. The rank \(V_\alpha\) itself is unchanged since it had size \(\Lambda^+\). Hence the resulting model has ZFC, global GCH and the desired strength.

