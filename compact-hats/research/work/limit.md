# A first-limit model for the four-player hats problem

The aim here is a relative consistency result at the first strong limit above \(\omega\). This argument by itself leaves the global question open. It uses an outer model for selecting four countable lists of labels. The lists are each in the inner model in which we play. The collections of all possible lists and the associated external cofinal sequences need not be in that inner model.

## 1. Hypotheses and statement

Assume GCH and a \((\kappa,\Theta)\)-extender \(E\), where \(\Theta=\kappa^{+13}\), giving a well-founded iteration, with \(j:V\to M\), \(j(\kappa)>\Theta\), \(M^\kappa\subseteq M\), \(H_\Theta\subseteq M\), and every \(x\in M\) of the form \(j(f)(a)\) for a finite tuple \(a\) from \(\Theta\), \(f\) on the corresponding finite power of \(\kappa\). We require the correct successors of \(\kappa\) through \(\Theta\) in \(M\). The embedding and iterations are given by set extenders in the ground universe. Denote the iterates by \(M_n\), \(n\le\omega\), with \(M_0=V\), embeddings \(j_{n,m}\), \(j_n=j_{0,n}\), and \(\kappa_n=j_n(\kappa)\). Put \(\Lambda=\kappa_\omega=\sup_{n<\omega}\kappa_n\). These hypotheses can also be taken directly as large-cardinal assumptions.

There is an inner model of a set-forcing extension satisfying ZFC where \(\Lambda=\beth_\omega\) and **no four-player strategy wins at \(\Lambda\)**. We use the December 17 four-player notes (unpublished), in particular their elementary mask induction. The preliminaries on extender iterations and the guiding collapse follow the method of [Hayut, *Prikry type forcings and the Bukovský–Dehornoy phenomena*, §§3.1–3.3](https://arxiv.org/pdf/2308.05553).

Set
\[
 T_i=\kappa^{+(2+i)}\quad(0\le i<4),\quad K=\kappa^{+11},\quad
 T_{n,i}=j_n(T_i),\quad K_n=j_n(K),\quad \delta=\aleph_5 .
\]
For finite \(n\), the successors displayed below \(j_n(\Theta)\) are correct from \(M_n\) to \(M_{n+1}\), by the strength hypothesis. Their ordinal values persist through all later finite iterates since \(\kappa_{n+1}>j_n(\Theta)\). All are below \(\Lambda\).

## 2. An external injection whose small restrictions are internal

Let \(\rho=(\Theta^+)^M\). There is in \(V\) an injection
\[
 b:j(K)\to\rho
\]
such that for every \(S\in M\) contained in \(j(K)\) with \(|S|^M\le\Theta\), one has \(b\restriction S\in M\).

First obtain an \(M\)-generic for \(\operatorname{Col}(\rho,<j\kappa)^M\) in \(V\). Here \(\operatorname{Col}\) is the usual Lévy collapse making every ordinal in the interval of size at most \(\rho\). For completeness, factor \(j=k\circ i\) via the normal measure ultrapower \(i:V\to U\). In \(U\) use the analogous collapse to \((\kappa^{+14})^U\) below \(i(\kappa)\). Since \(i(\kappa)\) is inaccessible in \(U\), the collapse is \(i(\kappa)\)-cc there and all maximal antichains are coded in \(V_{i(\kappa)}^U\). There are only \(\kappa^+\) of them externally by GCH and the normal ultrapower representation. The collapse is closed for descending sequences of length at most \(\kappa\) externally, so diagonalization gives a generic in \(V\). For any dense open set in \(M\) for the target collapse there is a list in \(U\) of length \((\kappa^{+13})^U\) whose \(k\)-image includes that set. Indeed, write it as \(j(f)(a)\) and use the finite power of the indicated ordinal as the domain of the list, evaluating \(i(f)\) there and totalizing by the whole forcing when needed. The intersection of the dense open entries is dense in \(U\). The upward closure of the image of the generic therefore meets every dense set in \(M\), as in Hayut's Lemma 52.

Also \(\operatorname{cf}^V(j\kappa)=\kappa^+\). The lower bound is closure of \(M\). For the upper bound consider the \(\kappa^+\) many functions \(\kappa^{<\omega}\to\kappa\), allowing fixed arity. For each such \(f\), the values of \(j(f)\) on tuples below \(\Theta\) are bounded below \(j\kappa\) by regularity there in \(M\). These bounds together are cofinal.

Take a cofinal sequence of endpoints in \(j\kappa\) of length \(\kappa^+\) in \(V\). Map each \(x<j\kappa\) to the pair consisting of the least index of an endpoint above \(x\) and the image of \(x\) under an injection of that endpoint into \(\rho\) in the collapse extension of \(M\). Encode the pair in \(\rho\) by an injection fixed in \(M\). Any \(M\)-set \(S\) of size at most \(\Theta\) is bounded in \(j\kappa\), so only at most \(\kappa\) initial endpoints are needed. Those endpoints form a list in \(M\). The restrictions of the corresponding injections to the pieces of \(S\) are in \(M\) by \(<\rho\)-closure of the collapse in \(M\). The list of restrictions lies in \(M\) by \(\kappa\)-closure in \(V\). This gives the asserted injection at \(j\kappa\).

For the successor step let \(\mu=\kappa^{+s}\), \(s=1,\ldots,11\), and suppose the injection has been obtained at \(j(\mu^-)\). For each \(\xi<\mu\) fix in \(M\) an injection \(e_\xi:j(\xi)\to j(\mu^-)\). For \(x<j(\mu)\), take the least \(\xi(x)<\mu\) with \(x<j(\xi(x))\), which exists since \(\mu\) is regular above \(\kappa\) and \(j\) has width \(\kappa\). Code \(\xi(x)\) and the previous injection applied to \(e_{\xi(x)}(x)\) together in \(\rho\) using a pairing in \(M\).

To check locality, any \(M\)-set \(S\subseteq j(\mu)\) of \(M\)-size at most \(\Theta<j\kappa\) is included in \(j(Y)\) for some ground \(Y\subseteq\mu\) of size at most \(\kappa\). Write \(S=j(f)(a)\), arrange the values of \(f\) to be subsets of \(\mu\) of size \(<\kappa\) by totalization, and take their union. Among elements of \(j(Y)\) there are at most \(\kappa\) values of \(\xi(x)\). In fact, the cut of \(x\) in \(j''Y\) determines \(\xi(x)\): if \(x<j(\zeta)\le y\) with \(y\in j(Y)\), then \(j(\min(Y\setminus\zeta))\) also separates them. A well-ordered set of size \(\kappa\) has only \(\kappa\) initial segments. The list of these indices, their \(j\)-images and the associated \(e_\xi\)'s is in \(M\) by closure. In \(M\) one can now partition \(S\) into those pieces and take their images. Apply the locality hypothesis to the previous injection on the resulting union of images, which still has \(M\)-size at most \(\Theta\). This proves the successor step and gives \(b\).

## 3. The external forcing

For a regular \(T\) and row set \(L\), let \(D(T,L)\) have conditions \((A,\beta,s)\) with \(|A|<T\), \(A\subseteq L\), \(\beta<T\), \(s:A\times\beta\to T\). An extension enlarges the data and at each new column gives different values to every two of the old rows. It is \(<T\)-closed and \(T^+\)-Knaster if \(T^{<T}=T\). For the latter, thin to common \(\beta\), apply the delta-system lemma to \(A\), and thin the restrictions on the root to be identical. Restriction to any subset of the rows is a projection. A prescribed extension of the restriction can be lifted by using unused colors on the remaining old rows for the new columns. The generic matrix satisfies
\[
 \forall u\ne v\in L\quad \{r<T:h_r(u)=h_r(v)\}\text{ is bounded in }T .
\]

Use the following product in \(V\), with countably many independent copies of \(B\) and full support externally:
\[
 \begin{split}
 C&=\operatorname{Fn}_{\le\kappa}(\Theta,\kappa^{<\omega}),\\
 B&=\prod_{i<4}D(T_i,\rho)\times\operatorname{Fn}_{<K}(\rho,K),\\
 Q_{-1}&=\operatorname{Fn}_{<\omega}(\delta,2),\qquad Q_0=\operatorname{Fn}_{<\delta}(K,\delta),\\
 P&=Q_{-1}\times Q_0\times C\times B^\omega.
 \end{split}
\]
The factors other than \(Q_{-1}\) are countably closed. This exterior product preserves the regulars \(T_i\) and \((T_i)^\omega=T_i\). Indeed, before each closure level \(T_i\), the lower product is \(T_i\)-cc by simultaneous delta systems, while the higher part is \(<T_i\)-closed. In the delta-system argument one can use a single tagged union of the domains at the lower levels, of size strictly below \(T_i^-\). Each root assignment and tuple of heights has only \(T_i^-\) possibilities by GCH and the color bounds. Force with the closed part first, which preserves the lower chain condition since an antichain of size \(T_i\) can instead be excluded by the same delta-system argument in that extension. The last ccc forcing is of size \(\delta<\kappa\) and its countable names for sequences in \(T_i\) are coded in at most \(T_i\) ways. The same estimates apply internally at each finite iterate with the moved parameters.

For clarity, if \(C\) has value set \(\kappa^{<\omega}\), its conditions assign entire finite words, with extensions adding new arguments only. Appending to a word occurs only in the surgery between universes below.


## 4. Simultaneous generics along the iteration

Let \(V^*\) be the extension by \(P\). Its generic filters for \(C\) and the sequence of \(B\)'s will be used as follows.

### Moving the tail

At stage \(n\) keep a joint \(M_n\)-generic \((C_n^*, B_{n,n}^*, B_{n,n+1}^*,\ldots)\) for \(j_n(C)\times j_n(B)^{[n,\omega)}\). At zero these are the original filters. Use \(B_{n,n}^*\) for the local step below and move the remaining product through \(k=j_{n,n+1}\). For the \(B\)-parts take the image-generated filter. For the \(C\)-part, for each \(p\in C_n^*\), start with \(k(p)\) and append the ordinal \(\alpha\) at the end of the word assigned at \(k(\alpha)\) for each \(\alpha\in\operatorname{dom}p\). Use the filter generated by these simultaneous modified images.

Here is a proof of joint genericity. The unmodified image-generated filter is generic because every dense open set in the image model is in the image of a family of at most \(\kappa_n\) dense open sets by the width of \(k\) (take all values of a representing function, totalizing). The domain forcing is closed for sequences of length at most \(\kappa_n\), so one can meet the entire family in one condition. In \(M_{n+1}\) any dense open set has a dense open refinement robust under arbitrary changes to the values of at most \(\kappa_n\) previously assigned \(C\)-cells. To see this, use \(\kappa_n^+\) rounds. In each round enumerate all edits of the assigned domain at the start of the round. There are at most \(\kappa_{n+1}\) possibilities. For each edit, modify the current condition on those old cells, extend to the original dense set, and return the old cells to their old values, retaining all new information in both factors. At limits take unions. The entire construction uses the closure through length \(\kappa_{n+1}\) in the image model. Any final edit has all its cells by the start of some round. Robustness is downward closed. The actual append changes at most \(\kappa_n\) cells and belongs to \(M_{n+1}\) by closure. This proves genericity, including the dependence between the Cohen and table components.

### Reindexing one interval

The copy \(B_{n,n}^*\) gives a generic over \(M_{n+1}\) for
\[
 R_n\times Q_{n+1},\qquad
 R_n=\prod_{i<4}D(T_{n,i},K_{n+1}),\qquad
 Q_{n+1}=\operatorname{Fn}_{<K_n}(K_{n+1},K_n),
\]
by reindexing all rows with the injection \(j_n(b):K_{n+1}\to j_n(\rho)\). In this formula the product on the right is computed in \(M_{n+1}\).

It suffices to prove this at \(n=0\). A maximal antichain in the \(M\)-product has cardinality at most \(K\) there by the product chain condition. Its row support \(S\) has \(M\)-size at most \(K\). By Section 2 the reindexing map restricted to \(S\) belongs to \(M\). Every condition on the image of this support computed in \(V\) comes from \(M\), since the image set has an \(M\)-enumeration of length at most \(K<\Theta\), all heights and colors are below \(\Theta\), and \(H_\Theta\subseteq M\). Restricting the \(V\)-generic to these rows therefore meets the reindexed antichain. This holds simultaneously for all antichains. More explicitly, a table condition is admitted when the final functions realize its cells and keep its old rows distinct on all columns past its height. This describes the generic filter on each small support, as witnessed by the dense sets that include all its specified rows and go past its specified height. Directedness on arbitrary pairs follows by using the union of their supports. This also handles the partial-functions component.

### Ambient models

Write \(H_n\) for the resulting local filters on \(R_n\times Q_{n+1}\). Over \(M_n\), the finite past
\[
 Q_{-1}, Q_0, H_0,\ldots,H_{n-1}
\]
is jointly generic and remains jointly generic with the stage-\(n\) tail. Indeed the past is unchanged as a poset at subsequent finite steps, since conditions are small sets of ordinals and the next ultrapower has closure through the old critical point. In the inductive step the newly reindexed \(H_n\) is generic over \(M_{n+1}\) by the preceding paragraph. Over \(M_{n+1}\) the earlier factors are still generic by inclusion of the dense-set families. The previous finite factors are \(\kappa_n\)-cc (at zero use the small base factors), while this new factor is \(<T_{n,0}\)-closed. Hence they are mutually generic by Easton's lemma. The enlarged finite past is \(\kappa_{n+1}\)-cc, while the jointly generic modified tail for stage \(n+1\) is \(\le\kappa_{n+1}\)-closed. Another application of Easton's lemma gives the claim. These chain conditions follow from the simultaneous delta-system argument, with largest relevant old support below \(\kappa_n\) even if the row set has size \(K_n>\kappa_n\).

Let \(U_n\) be this full generic extension of \(M_n\) by the finite past and the stage-\(n\) tail. The ordinals \(\kappa_n,T_{n,i},K_n\) remain regular cardinals in \(U_n\) by the chain condition and closure splits of Section 3. All the later filters \(H_m\) for \(m\ge n\) can be reconstructed there, by iterating \(j_n(E)\) in the ground \(M_n\) and using \(j_n(b)\) for subsequent reindexing. Formally, all the restrictions of the embedding maps needed for this countable recursion are coded together by a set in \(M_n\). This argument does not require the full support product of the \(R_n\)'s to be generic over the direct limit.

## 5. An inner model and the needed countable lists

In the notation of Hayut's Theorem 42 form the set of ordinals coding
\[
 G=\bigcup_{m<\omega}\ \bigcup_{p\in C_m^*}j_{m,\omega}(p)
\]
where on each argument the finite words are joined by end extension. Earlier data persist through the modifications, so each \(U_n\) contains \(G\): it suffices to use the tail \(m\ge n\). In particular, for each \(\eta<\Theta\) the \(G\)-word at \(j_\omega(\eta)\) consists of the original finite word at \(\eta\) followed by \(\langle j_\ell(\eta):\ell<\omega\rangle\).

Let \(A\) be a single set of ordinals coding \(G\), the local generic functions in all \(H_m\), the two base functions, the cardinal and level sequences just used, and a well-ordered code for \(V_\xi^{M_\omega}\) of sufficiently large fixed rank \(\xi\). Use elementary ordinal tuple codes. One may take \(\xi>j_\omega(\Theta)+\omega\) and increase it to include any further ground parameters below. The well-order and membership code come from \(M_\omega\). The injections used in Section 6 are canonical ordinal pairings, hence need no further parameters. All these data belong to every \(U_n\). Define \(N=L[A]\); it is a model of ZFC contained in every \(U_n\). All designated cardinals regular in one of these ambient models remain regular cardinals in \(N\).

We shall need a special instance of the countable closure calculation in Hayut's Lemma 43. For any sequence in the exterior \(V^*\) of pairs \((n_t,\eta_t)\), \(t<\omega\), \(n_t<\omega\), \(\eta_t<\Theta\), the list
\[
 \langle j_{n_t}(\eta_t):t<\omega\rangle
\]
belongs to \(N\). Without the base ccc factor, the sequence \((n_t,\eta_t)\) is in \(V\) by countable closure. The list of pairs \((n_t,j_\omega(\eta_t))\) lies in \(M_\omega\) by elementarity and the fixed length \(\omega\). The list of the prefix lengths of their original finite words is a real in \(V\), hence in \(M_\omega\). Reading at the indicated offsets in \(G\) gives the desired list in \(N\). With the base ccc factor present, take countable labelled antichains in \(Q_{-1}\) for the possible pairs. The countable list of all the alternatives and conditions is in the model before that ccc factor. The same argument puts all the resulting images in \(N\), and the conditions have unchanged codes there since \(\delta<\kappa\). Evaluate using the base generic in \(N\). This proves precisely the closure needed for the label selection.

For \(\eta< T_i\), the external ordinals \(j_n(\eta)\) are cofinal in \(T_{n,i}\) since \(j_n\) has width \(\kappa\) and \(T_i\) is regular above \(\kappa\) (Hayut's Lemma 41). They have order type \(T_i\), which stays regular in \(V^*\). A bounded set of ordinals in \(T_{n,i}\) therefore excludes fewer than \(T_i\) of these candidates.


## 6. Families of candidate stacks in the inner model

Write \(K_{-1}=\delta\), let \(g_m\) be the union of the generic for \(Q_m\), and use the usual ordinal pairing on each \(K_m\) (first order by the larger ordinal, then lexicographically). Put \(e^m_a(u)=\langle a,u\rangle\), so that these injections have pairwise disjoint ranges as \(a\) varies. The following families belong to \(N\):
\[
 W_{-1}=\{g_{-1}\circ e^{-1}_a:a<\aleph_4\},\qquad
 W_m=\{w\circ g_m\circ e^m_a:w\in W_{m-1},\ a<\kappa_m\}
 \quad(m\ge0).
\]

Say \(W\) has property \(D\) if, for every nonempty finite list of strategies on \(W\), one deal of four members of \(W\) has average number of successful players at most \(1/2\). We verify \(D\) for \(W_m\) in \(U_m\), and therefore in \(N\). The quantification over strategies in \(N\) is narrower, while all the possible witnessing deals are unchanged.

Here is a version of the successive mask argument needed for these families. Let \(\gamma\) be a regular cardinal with \(\gamma^{<\gamma}=\gamma\). Let \(P'\) be \(\gamma\)-cc, forcing that an enumerated family \(W\) on \(\gamma\) has \(D\), with a fixed indexing set of size \(<\gamma\). Force independently with \(Q=\operatorname{Fn}_{<\gamma}(L,\gamma)\), for a cardinal \(L\), and fix at least \(\gamma^{+4}\) disjoint injections \(e_a:L\to L\). Then \(\{w\circ g\circ e_a:w\in W,\ a\text{ a label}\}\) has \(D\), where \(g\) is the union in \(Q\). All cardinal parameters in these hypotheses are ground values.

To prove this, suppose a pair of conditions forces a contrary list of length \(l\). For each ordered triple of distinct visible labels read every output on maximal antichains, including every possible choice of the three visible indices. The product is \(\gamma^+\)-cc, since \(Q\) is \(\gamma^+\)-Knaster. For this triple there are at most \(\gamma\) labels touched by the \(Q\)-supports of the readings and the original condition together. Unite these sets over all permutations and missing players as well. The free set lemma of Section 4 of the December 17 notes gives four labels, one per player, such that every reading for player \(i\) is supported off the assigned copy \(e_{a_i}[L]\). These four copies also miss the starting condition.

A single output name can be reduced to a \(P'\)-name by strengthening only the \(Q\)-part. At each step choose a \(P'\)-condition below the starting condition incompatible with all previous choices, if one exists, and strengthen it and the current \(Q\)-part to decide the output. Take unions at limits. The recursion stops before \(\gamma\) by the chain condition. Its maximal lower antichain gives the required name. The same reduction for \(<\gamma\) outputs follows by closure.

Fix an integer \(J>24l\). Consider one top condition for each of the \(J^4\) possible mask tuples. Maintain common values off the four copies. On copy \(i\), give each newly touched position a distinct default address under a partial injection \(b_i:L\rightharpoonup\gamma\), with an optional exceptional value for one mask of \(i\). Visit the mask tuples successively. At the tuple \(s\), reduce all the relevant names to \(P'\)-names, including all possible visible indices. Newly touched cells off the copies are included in all remaining and past conditions. Each newly touched cell on copy \(i\) is assigned its just chosen value as an overwrite for mask \(s_i\), and a fresh default address for all other masks. Fewer than \(\gamma\) addresses per copy are needed altogether. At the end assign fresh default addresses with no overwrites to any still unassigned positions in any lower reading. There are \(<\gamma\) such positions. For each output and fixed visible masks, the lower names for the different hidden masks are forced equal, by projecting each decision to its common top restriction off the hidden copy.

In the lower extension, select one index per member of \(W\). Each original strategy and tuple gives a strategy on \(W\) by taking the corresponding lower outputs and mapping the queried positions through the relevant \(b_i\). The positions remain distinct, and the lower outputs are independent of the hidden mask. Property \(D\) gives four underlying stacks with average score \(\le 1/2\) over all strategies and tuples using default addresses. For any one guess, with other masks fixed, at most three hidden masks overwrite any of its queried positions. Thus the actual average is at most \(1/2+12/J<1/2+1/(2l)\). At some tuple the score is at most \(1/2\), since each tuple score is a multiple of \(1/l\). Strengthen the lower condition to fix the witness indices and tuple, and combine it with the corresponding top condition. This proves the assertion.

Now work in \(M_m\), adjoining the full stage-\(m\) tail first. Its closure through \(\kappa_m\) preserves the short sequences, regulars and small power calculations used next. Force in order with the finite past components. The family \(W_{-1}\) has \(D\) immediately after the ccc factor by the finite mask argument of Section 4 of the December 17 notes. That argument uses only the indicated \(\aleph_4\) many candidate copies, discarding the finitely many touched by the initial condition. At stage zero apply the preceding successive mask argument with \(\gamma=\delta\), \(L=K_0\), and \(P'=Q_{-1}\).

For \(0\le k<m\), the product through \(Q_k\) is \(\kappa_k\)-cc by the same delta systems as in Section 4 above. Adding \(R_k\) at this point introduces no sequences of \(\le\kappa_k\) ordinals over that extension, by Easton's lemma since \(R_k\) was \(<T_{k,0}\)-closed. In particular it adds no lists of strategies on \(W_k\), which has size \(\le\kappa_k\). The product through \(R_k\) is \(K_k\)-cc, since all the row supports and the root assignments are below \(K_k\), with largest closure level \(T_{k,3}<K_k\). Apply the successive mask argument with \(\gamma=K_k,\ L=K_{k+1}\) and this product as \(P'\). There are \(\kappa_{k+1}\ge K_k^{+4}\) labels. The indexing set of \(W_k\) has size \(\le\kappa_k<K_k\). This completes the finite induction in \(U_m\).

## 7. Passing to the first strong limit

In \(N\), partition \(\Lambda\) into the intervals \([0,K_0)\), \([K_{m-1},K_m)\) for \(m>0\), identified by their indices \(m\). For player \(i\), consider a possible compression of \(\Lambda\) to \(K_0\). On interval \(m\), regard a position as an ordinal below \(K_m\), and apply successively the maps
\[
 h^{r_{m,k}}_{k,i}:K_{k+1}\to T_{k,i}\subset K_k,
 \qquad k=m-1,m-2,\ldots,0,
\]
from the matrices in \(H_k\), with independently chosen labels \(r_{m,k}\in j_k''T_i\). For \(m=0\) use the identity. Encode the interval tag and the final output together by the fixed pairing into \(K_0\). Call the resulting map \(F_i\). Each choice of this countable list of labels gives a map in \(N\) by Section 5. There are at most \(T_i^\omega=T_i\) such choices in the exterior.

Fix a nonempty finite list of proposed strategies in \(N\) for the full game at \(\Lambda\). Choose the players' maps in decreasing order of \(i\). When choosing \(F_i\), all maps of larger players have been fixed. For each possible tuple of smaller players' maps, let \(X\) be the set of positions the strategies ask player \(i\) to announce on all visible triples \(w_b\circ F_b\) with \(w_b\in W_0,\ b\ne i\). Each such \(X\) separately belongs to \(N\) and has size \(\le\kappa_0\) there. There are \(<T_i\) such sets in the exterior, as all unfixed players have strictly smaller label cardinalities.

For each interval \(m\), choose the labels in order from \(m-1\) down to zero. For a current step \(k\), the images arriving from any one test \(X\) belong to \(N\) and still have size \(\le\kappa_0\) in \(N\). By the matrix property and regularity of \(T_{k,i}\) in \(N\), the set of labels failing to be injective on these images is bounded in \(T_{k,i}\). It therefore excludes \(<T_i\) of the external candidate labels. The union over the separate tests excludes \(<T_i\) candidates by exterior regularity. Pick a remaining label. This gives a single \(F_i\) injective on each test separately, and that map is in \(N\). Continue to the next player.

Finally, lift each visible stack of \(W_0\) by its fixed map, apply the strategy, and compress the missing player's announced positions by their own map, retaining the colors. These are legal strategies in \(N\) on \(W_0\), since the positions remain distinct. Their scores on the lower deal equal the original scores on its lifts. Thus some deal has score at most \(1/2\). In particular no single strategy wins.

## 8. Locating the cardinal

For the lower inequalities, the finite Cohen function gives \(\delta\) distinct reals on disjoint countable blocks. The function \(g_0\) gives \(K_0\) distinct subsets of \(\delta\), by partitioning \(K_0\) into disjoint copies of \(\delta\) and using a fixed binary projection of its values. Likewise \(g_{m+1}\) gives \(K_{m+1}\) distinct subsets of \(K_m\). In each case the separation of two copies is a dense requirement in the corresponding local forcing, and the actual separating functions belong to \(N\). Use the canonical pairing injections for all these copies. Therefore \(\beth_\omega\ge\Lambda\) there.

For the opposite inequality consider \(U_{m+1}\), adjoining the stage-\((m+1)\) tail first. It adds no sequences of length \(K_m\) and preserves \(K_{m+1}\) and \(K_{m+1}^+\) by the closure and chain condition estimates. The finite past product has ground size \(\le K_{m+1}\), is \(K_m^+\)-cc, and has at most \(K_{m+1}^{K_m}=K_{m+1}\) nice names for subsets of \(K_m\) by the ground GCH calculation. These short codes are unchanged by the tail. Hence \(2^{K_m}\le K_{m+1}\) in this ambient extension. In particular there is no injection of the ground \(K_{m+1}^+\) into that power set in \(N\). Since this ordinal is below \(\Lambda\), all the relevant power sets have cardinality \(<\Lambda\) in \(N\). The supremum of the designated \(N\)-cardinals \(K_m\) is the cardinal \(\Lambda\). This proves \(\Lambda=\beth_\omega\) in \(N\).

This proof only concerns a fixed first limit. A global countermodel requires a separate construction through all the higher limits.
