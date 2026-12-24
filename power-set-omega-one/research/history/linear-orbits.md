# Recovering the power-set operation in a symmetric model

**Superseded by [the TeX manuscript](main.tex).** This is the initial construction record. The manuscript replaces the branch-name sealing in §2 with a simpler argument. For two branches in a projected tree their left quotient is eventually constant below every level of cofinality \(\mu\), by construction. If it did not stabilize globally, a \(\mu\)-sequence of successive disagreements would have a supremum of cofinality \(\mu\) below \(\kappa\), a contradiction. Lift the quotient from a level past its stabilization point and extend by the corresponding constant. Consequently only antichains need be sealed by diamond, and the defining tree criterion quantifies over ground structural data alone. In §7 the required \(\tau\) is always an infinite **limit** ordinal, as explicitly imposed at the outset in the manuscript.

**Research draft, 18 December 2026. Independent verification pending.** The proposal below gives a construction over L. Each of the no-false-positive arguments is part of the proposal. In particular, simply imposing the Morris surjections would leave two separate gaps.

**Target.** Relative to Con(ZF), there is a model of ZF in which the function \(\alpha\mapsto V_\alpha\) has a \(\Sigma_1\) graph with parameter \(\Omega=\omega_2\). The power-set relation is then \(\Delta_1(\Omega)\), equivalently \(\Delta_1(\{\Omega\})\).

The construction uses Karagila's [Morris model](https://arxiv.org/pdf/1811.10977) as a starting point. The local forcings below are different. They use one tree with projections and a forcing of eventually independent linear maps. Ordinary set-sized symmetric forcing suffices for the local arguments. A direct product argument for the class union is included.

## 1. Plan and the ground scales

Work in L. Use the continuous strictly increasing sequence
\[
 \theta_0=\omega_2,\quad
 \mu_j=(\beth_{j+\omega}(\theta_j))^+,\quad
 \kappa_j=\mu_j^+,\quad
 \theta_{j+1}=\kappa_j.
\]
Here \(\beth_0(\tau)=\tau\), and at a limit take the supremum. By GCH, \(\mu_j^{<\mu_j}=\mu_j\). We use Jensen's diamond on \(E^{\kappa_j}_{\mu_j}\) in L. All choices of trees or supporting ground constructions use the canonical constructible ordering. One may use the least objects with the properties specified by the local recursions below.

At stage \(j\), abbreviate \(\theta_j,\mu_j,\kappa_j\) by \(\theta,\mu,\kappa\). The forcing has a dense presentation \(T\times Q\) of size \(\kappa\), where \(T\) is a \(\kappa\)-Suslin tree and \(|Q|=\theta\). Its symmetric model has the following two features.

* A countable sequence of countable sets \(X_n\), each separately presented by a subset of \(\kappa\times\kappa\) whose proper initial squares are in L. A family of sections of the \(X_n\)'s maps onto \(\theta\).
* A presentation of all finite orbits of the generator names by existentially certified sets. One part uses a tree with a single orbit of branches for each of its finite projections. The other uses coherent sections of vector spaces over adjacent pairs of rows. The latter are forced to be exhaustive by an elementary closure condition, eventual independence, and the support of the proposed certificate itself.

The first feature forces lower bounds on any proposed sequence of heights. The second recovers the actual rank once a sufficiently tall constructible level is available. We never need a candidate to compute its own cardinal successors correctly.

## 2. The row structure and its tree

Let \(W,H\) be two copies of the countably infinite-dimensional vector space over \(\mathbb F_2\), on fixed countable presentations. The standard diagram has spaces
\[
 X_n^0=W,\qquad Z^0_{i,n}=W\oplus W\oplus H
       \longrightarrow X_n^0\oplus X_{n+1}^0,\qquad i<\theta,\ n<\omega ,
\]
with the indicated coordinate projections. Its structural group \(G\) consists of arbitrary \(A_n\in GL(W)\) on the rows and on the other spaces the maps
\[
 (u,v,z)\longmapsto
 (A_nu,A_{n+1}v,B_{i,n}z+L_{i,n}(u,v)),
\]
where \(B_{i,n}\in GL(H)\) and the linear maps \(L_{i,n}:W\oplus W\to H\) are independently arbitrary. Let \(G_r\) denote the group on rows \(n<r\) and spaces with \(n+1<r\). The restrictions \(G\to G_r\) are onto. We have \(|G|\le 2^\theta<\mu\).

**Tree lemma.** There is a normal splitting \(\kappa\)-Suslin tree \(T\subseteq G^{<\kappa}\) with the following properties. Let \(T_r\) be its coordinatewise projection to \(G_r^{<\kappa}\). Let \(\Gamma\) be the group of all eventually constant words of length \(\kappa\) in \(G\) whose coordinatewise left multiplications preserve \(T\) level by level. Write \(\Gamma_r\) for its image on \(G_r^\kappa\), and \(\pi\) for eventual value on any of these groups.

1. Given \(s,t\in T_\alpha\) on the same level (here the subscript \(\alpha\) denotes height), the word \(ts^{-1}\) on \(\alpha\), continued by *any* constant value afterward, belongs to \(\Gamma\).
2. If \(c\) is \(T\)-generic, all cofinal branches through the projected tree \(T_r\) in \(L[c]\) are exactly \(\Gamma_r c_r\), where \(c_r\) is the projection of \(c\). The action on these branches is free. The same result holds for the full tree.

To avoid confusing height and projection in the proof, write \(T(\alpha)\) for a level. At successors take all one-coordinate extensions. At limits of cofinality less than \(\mu\), take all branches through the preceding tree, of which there are at most \(\mu\) by \(\mu^{<\mu}=\mu\). At a limit \(\alpha\) of cofinality \(\mu\), consider the group \(D_\alpha\) of eventually constant words of length \(\alpha\) preserving all earlier levels. This group has size at most \(\mu\). Indeed, an initial segment through the beginning of the final constant piece is determined by its effect on a single node of that length, and the remaining value is in \(G\). Choose a cofinal path \(d\) through the earlier tree meeting the dense requirements below. Put
\[
 T(\alpha)=D_\alpha d.
\]
At every level all left quotients of two nodes preserve the level and all preceding levels. This follows by induction, using the displayed orbit at a sealing level and the full set of branches at a short-cofinality limit. Moreover, the left quotient continued by any constant preserves all future levels, by the same induction. In particular the orbit at a sealing level extends every earlier node. This proves normality and part 1.

For the sealing details, guess separate tasks by diamond. A maximal antichain correctly guessed on the segment below \(\alpha\) is sealed by having \(d\) meet all translates of its downward closure. This ensures every member of \(D_\alpha d\) extends a member of that antichain. For the other task guess a name for a branch through a projected tree \(T_r\) and a condition \(s\) forcing it to be different from every \(\gamma c_r\), \(\gamma\in\Gamma_r\). The full tree is allowed as an additional projection. Record the name by antichains deciding the successive nodes. Below \(s\), require \(d\) to meet the dense sets deciding the nodes through \(\alpha\) and witnessing disagreement with \(\delta_r c_r\) for every \(\delta\in D_\alpha\). These are dense in the appropriate cone on a club of correct guesses. More explicitly, in the final tree close \(\alpha\) under witnesses to these dense requirements for all conditions of height below \(\alpha\), all node indices below \(\alpha\), and all words specified by a pair of nodes below \(\alpha\) and a constant tail. Every \(\delta\in D_\alpha\) has this last form, by applying its initial segment to a node. Its continuation to \(\kappa\) is an automorphism by part 1. The guessed name may include the decision relations themselves. The tree and the relevant relations can be coded by ordinals below \(\kappa\) so that initial segments are correct on a club, using level enumerations of length at most \(\mu\).

There are at most \(\mu\) dense requirements in either case. They can be met along a cofinal path by the closure at limits of cofinality less than \(\mu\). For the branch task use \(d\) extending \(s\). The node \(d\) at level \(\alpha\) now forces that the guessed branch through the projection has an \(\alpha\)-prefix different from every \(\delta_r d_r\). Those exhaust the projected level at \(\alpha\), a contradiction. This suffices to kill a condition forcing an extraneous branch. Freeness follows from coordinatewise group multiplication. This proves the lemma.

A forcing of size \(<\kappa\) cannot add a branch to a ground tree of height the regular cardinal \(\kappa\). In fact below any condition forcing such a branch, some one strengthening decides nodes at unboundedly many levels. Here \(T\) is \(<\kappa\)-distributive, since a level above the heights of fewer than \(\kappa\) maximal antichains decides all their requirements. Consequently adjoining other small forcing factors after \(T\) preserves the single-orbit assertion. The projections themselves need no separate chain-condition proof.

For each row and each adjacent space use the homogeneous associated spaces of the branches. For \(X_n\) use \(r=n+1\); for \(Z_{i,n}\) use \(r=n+2\). An element in the relevant standard space \(w\) in the frame \(b\in[T_r]\) is the class of \((b,w)\) under
\[
     (b,w)\sim(\gamma b,\pi(\gamma)w),\qquad \gamma\in\Gamma_r.
\]
Each frame identifies the whole standard space with the associated space. Operations and projections are independent of the choice of frame, using restriction of branches for the projections. The space \(X_n\) is countable and each of its elements can be viewed as a set of pairs \((b,w)\). All these pairs for a row can be listed in a single array of length \(\kappa\) in the frame \(c_{n+1}\), by a ground enumeration of \(\Gamma_{n+1}\) with repetitions. Every initial square of the array of branch bits is constructible because \(c_{n+1}\restriction\xi\in L\) for \(\xi<\kappa\). Section 7 gives a precise coding convention.

## 3. The forcing of linear sections

For \(i<\theta\) let \(V_i\) be independent copies of \(W\), and put \(U=\bigoplus_{i<\theta}V_i\). In this section \(V_i\) denotes a vector space. Use finite-dimensional block subspaces \(D=\bigoplus_i D_i\) of \(U\), where \(D_i\le V_i\). A condition of \(Q\) specifies \(D\), a length \(m<\omega\), and linear maps
\[
 e_n:D\longrightarrow W\quad(n<m),\qquad
 d_{i,n}:D_i\longrightarrow H\quad(n+1<m).
\]
Extensions increase \(D,m\), keep old entries, and require \(e_n\) to be injective on the *old* \(D\) at every newly entered row \(n\ge m_{\rm old}\). There is no further restriction on the \(d\)'s. Any finite list of vectors can be put into \(D\), and the length can be extended arbitrarily. The union determines the maps on all the spaces, and \(e_n\) is eventually injective on each fixed finite-dimensional subspace. Given two conditions of equal length with agreeing data on the intersection of their domains, the linear maps amalgamate on the sum. With unequal lengths, also require the longer maps on the intersection to respect the injectivity promise of the shorter one. New values on a complementary finite-dimensional subspace can then be chosen freely to complete that promise.

Use the following automorphisms of the Boolean completion of \(T\times Q\).

* A word \(\delta\in\Gamma\) acts on \(T\) by left multiplication and on the maps by \(\pi(\delta)\) on the standard diagram. This sends \(e_n\) to \(A_ne_n\) and \(d_{i,n}\) to \(B_{i,n}d_{i,n}+L_{i,n}(e_n,e_{n+1})\) on \(D_i\).
* An element \(h\in\prod_i GL(V_i)\) changes the domain by \(h\) and the maps by precomposition with \(h^{-1}\).
* One may translate all entries by a ground array of linear maps of the indicated types, zero outside finitely many rows. This is an order isomorphism on the dense suborder of sufficiently long conditions, hence acts on the completion. In particular it need not preserve the injectivity promises of conditions shorter than its support.

Translations are normalized by the first two actions, which commute with each other. Use the group they generate. A basic subgroup \(K(r,E)\) fixes the first \(r\) projected rows of the tree word identically (the projection to \(G_r^\kappa\) is the identity), fixes the finite block subspace \(E\) pointwise in the change of domain, and has translations zero on \(E\). This description is independent of the order convention for the three components once the domain component fixes \(E\). The subgroups generate a normal filter. Indeed a conjugate by a change of domain replaces \(E\) by its image. Conjugation by a row word respects these subgroups. For conjugation by a translation, increase \(r\) to cover all its entries including any adjacent endpoints. The resulting subgroup still has zero conjugated offset on \(E\). Finite intersections are handled by increasing \(r\) and taking sums of the \(E\)'s.

Write \(c_r\) for the projected generic frame. For \(v\in V_i\) define a section
\[
 z_{i,v}(n)=[c_{n+2},(e_n(v),e_{n+1}(v),d_{i,n}(v))]\in Z_{i,n}.
\]
It is coherent, in the sense that the second projection at \(n\) equals the first at \(n+1\). Under automorphisms of the forcing acting on names, \(c_r\) is sent to \(\delta_r^{-1}c_r\), and the change of frame cancels the row action on the section. The domain action sends \(z_{i,v}\) to \(z_{i,hv}\), and a translation changes only finitely many values. Consequently the pointwise stabilizer of the tuple consisting of \(c_r\) and the sections of a block basis of \(E\) is \(K(r,E)\), when equality of names is taken with Boolean value one. The frame action is free, distinct vectors give eventually distinct displayed sections, and a nonzero offset on a fixed vector changes its value. These also show that any two translates of the tuple are either forced equal or forced distinct. All the frames, their associated spaces and individual sections have hereditarily symmetric names, using the displayed supports and the supports of the finite row entries. For names fixed only modulo forced equality one can take their orbit union over the stabilizing subgroup to obtain syntactically fixed names. Equivalently, use Boolean-valued names with invariant Boolean membership coefficients.

The local forcing is weakly homogeneous. For two conditions, move the finite domain of one off the other by a change of domain in each block. Move its tree stem to compatibility with the other stem by a word of \(\Gamma\). The maps on disjoint subspaces can then be amalgamated, extending the shorter maps to meet their future injectivity promise.

## 4. The product and preservation

Use the finite-support product of the ground Boolean forcings, with the direct sum of the local groups. The filter is generated by finitely many local supports, with the whole local group elsewhere. Write \(P_{<a}\) for a prefix, \(M_a\) for its symmetric model, and \(U_a=L[G_{<a}]\) for its full set-forcing extension. In size estimates for a prefix use the dense product of the raw \(T\times Q\)'s, of size at most \(\theta_a\) for infinite bounds, with the trivial case understood. The systems are independent. The notation \(M\) will denote the class union. All the symmetry arguments for a particular name can first be made in an arbitrary set product covering that name.

**Support reduction.** Suppose a Boolean assertion is invariant under \(K(r,E)\) on one factor. In deciding that assertion by a condition whose \(Q\)-domain contains \(E\), one can restrict the \(Q\)-domain to \(E\), leaving the other factors and the tree stem untouched. Otherwise extend the restricted condition to decide the other way and move the original extra domain off this extension, fixing \(E\). The resulting two conditions are compatible by the amalgamation rule. A domain can always first be enlarged to include \(E\). On a factor with no support one may discard the entire condition, by weak homogeneity. These reductions work coordinate by coordinate for finitely many factors. On an arbitrary product, a name for a set of ground elements with a finite set of supporting factors thus has its actual value in the full extension by those factors alone. This last assertion concerns the factors supporting the name, including any nontrivial row or vector supports.

**Short sequences in a tail.** In a set product, give all factors below \(a\) their full extensions and keep symmetry only at factors \(j\ge a\). Then no new ordinal sequences of ground length \(\rho<\kappa_a\) occur in this hybrid model over \(U_a\). In fact each such sequence is already in \(U_a\). Here and below one can make the assertion conditional on a condition forcing the stated type of the name, or take the Boolean coefficients for each possible value on a sufficiently large ground range.

To prove this, first restrict to finitely many supporting tail factors by the preceding argument. It suffices to consider the membership decisions for a sequence of ordinals, or more generally an arbitrary subset of a ground set. Take a condition in the generic with all relevant domains containing their \(E_j\)'s and all lengths \(m_j\ge r_j+1\). Below its given \(Q\)-parts, two decisions with compatible prefix and tree parts can never conflict. Indeed, by support reduction restrict both \(Q\)-parts to \(E_j\). At row \(n\ge m_j\) their maps \(e_n\) restricted to \(E_j\) are injective. On all overlapping new rows use \(A_n\) to match one injective map to the other. For the \(d_{i,n}\)'s still to be matched, beginning with \(n=m_j-1\), the map \((e_n,e_{n+1})\) on \((E_j)_i\) is injective, because the second map is injective there. Thus the free shears \(L_{i,n}\) match every such entry. Leave earlier diagram coordinates unchanged. The resulting element of \(G\) is trivial on the diagram through \(r_j\). Apply a tree word equal to the identity through the two tree stems, with this eventual value. It fixes the requisite projection at every height. The two mapped restrictions are compatible, including the shorter condition's future injectivity. This proves the assertion about decisions.

It follows that the sequence belongs to the extension by the prefix and just those finitely many trees. For example the name for its graph there may use every projection of a condition deciding a value below the fixed \(Q\)-parts. Compatible projections cannot conflict, and the original generic supplies the correct decisions. The trees in increasing order add no such sequences. For \(T_j\), the preceding factors in this calculation have a ground dense set of size \(<\kappa_j\). Any potential antichain in the tree after the small forcing is covered by the union of fewer than \(\kappa_j\) ground antichains, obtained by fixing the deciding conditions. They have bounded heights. Therefore the tree remains \(<\kappa_j\)-distributive there. This proves the short-sequence assertion. The argument applies also to sequences of arbitrary elements of a fixed \(U_a\)-set, after choosing its wellordering in \(U_a\). Formally the hybrid model has the trivial symmetry requirement on the prefix. In particular, the wellordering and the coded sequence are both available there.

Taking \(a=0\) gives no new sequences of ground length \(<\kappa_0\) of ordinals. Thus the first two uncountable initial ordinals have their ground meanings, and in particular \(\Omega=\omega_2^M\).

The single-orbit tree lemma is valid for all frames in \(M\). At factor \(j\), the forcing below \(j\) and \(Q_j\) together have dense size \(<\kappa_j\). Commute these factors past \(T_j\) and use the small-forcing observation in Section 2. The remaining symmetric tail after \(j\) cannot add a branch through \(T_{j,r}\) by the short-sequence assertion at \(j+1\). Conversely all the translates of \(c_{j,r}\) are individually present and their orbit set is symmetric.

**Rank preservation.** For each ordinal \(a\) we have
\[
                   V_a^M=V_a^{M_a}.
\]
In \(U_a\), the size of \(V_a^{U_a}\) is bounded by the size of a ground set of names of rank \(<a\), hence by a ground ordinal below \(\kappa_a\). To see the bound, recursively form all Boolean names over the prefix, taking a power set of pairs with the Boolean algebra at a successor step and unions at limits. The algebra has size at most \(2^{\theta_a}\) in L, and \(a\le\theta_a\). The bound \(\beth_{a+\omega}(\theta_a)\) suffices. Every low-rank element has a name on this list, by replacing any name for an actual subset of a rank by its Boolean membership coefficients on the preceding list. Induction and the short-sequence assertion now imply that the hybrid model has no new sets of rank \(<a\) over \(U_a\).

We explain the intersection step with the prefix symmetric model. Suppose \(x=\dot x^G\) is symmetric in a bigger set product, lies in \(U_a\), and all its elements are in \(M_a\) of rank below the given bound. Some condition \((p,s)\) in the generic forces that \(\dot x\) equals a prefix name. For each low-rank hereditarily symmetric prefix name \(\dot y\), use the Boolean coefficient in the prefix given by the join of the \(q\)'s with
\[
                  (q,s)\Vdash\dot y\in\dot x .
\]
Taken over the invariant set of low-rank prefix names, these coefficients give a symmetric prefix name, since \(s\) is a tail condition and the prefix subgroup supporting \(\dot x\) preserves the definition. Its value at the actual generic is precisely \(x\). For the forward inclusion use \(s\) in the tail generic. For the reverse inclusion decide membership in the prefix name below \(p\), then use the same \(s\). The low-rank list of hereditarily symmetric names suffices by the same Boolean replacement argument, since it is invariant. Induction gives the displayed equality. The same proof works for every bigger set product.

## 5. Recognizing the sections exactly

Call a sequence \(z(n)\in Z_{i,n}\) coherent when its neighboring projections agree at every row. Its base path \(x(n)\in X_n\) is the first projection at row \(n\). Write \(z=^*z'\) for equality except at finitely many coordinates.

**Lemma.** In \(M\), every coherent section for \(i\) equals \(z_{i,v}\) modulo finitely many changes for a unique \(v\in V_i\).

Fix a supporting pair \((r,E)\) for a section name at this factor. Work below a condition forcing it to be a section and enlarge \(E,r\) if useful. In the generic take a condition with domain containing \(E\) of length \(m>r\). For every \(n\ge m\) the generic \(e_n\) is injective on \(E\). Decide the value of the section at \(n\) by a condition of length \(>n+1\), relative to the frame \(c_{n+2}\), say at the coordinate \((u,v,h)\). Restrict its domain to \(E\) by support reduction, since the displayed coordinate name is fixed by domain changes. Any \(g\in G\) supported at this \(Z_{i,n}\) and fixing the displayed entries on \(E_i\) can be used as the eventual value of a tree word beginning after the deciding stem. This fixes the reduced condition and the section name. The decided coordinate must therefore be fixed by all such \(g\).

For clarity, the fixed vectors in \(W\oplus W\oplus H\) of the shears and kernel automorphisms fixing the graph on \(E_i\) are exactly
\[
 \{(e_n(w),e_{n+1}(w),d_{i,n}(w)):w\in E_i\}.
\]
Outside the base projection of that graph a shear can change the value while vanishing on the graph. Over a base point of the graph, subtract the corresponding graph vector. A nonzero vertical difference can be moved by \(GL(H)\), compensating by a shear on the graph. This proves the claim. It follows that at each sufficiently late \(n\) our section agrees with \(z_{i,w_n}(n)\) for a \(w_n\in E_i\). Coherence and the injectivity at \(n+1\) imply \(w_n=w_{n+1}\). Uniqueness follows from eventual injectivity on each finite subspace. This proves the lemma.

The adjacency requirement is useful here. A sequence through independent rows alone could switch between two authentic vectors on an arbitrary set of integers.

**Exhaustion test.** Suppose \(D_i\) in \(M\) consists of coherent sections for the indicated spaces and satisfies all of the following.

1. It is closed under vector addition and under any coherent change on a finite initial interval.
2. For each \(k<\omega\) it contains \(k\) sections whose base vectors are linearly independent at every sufficiently late row.

Then \(D_i\) is the set of *all* coherent sections for \(i\).

Use a support \((r,E)\) of the proposed \(D_i\), at the relevant factor. By the lemma, condition 2 for \(k>\dim E_i\), and closure under finite changes, \(D_i\) contains a genuine \(z_{i,v}\) for \(v\notin E_i\). Every \(z_{i,w}\) with \(w\notin E_i\) must then belong to \(D_i\). Indeed, otherwise take a condition forcing the closure, the positive and the negative membership statements. Enlarge its domain \(D\) to contain \(E,v,w\). In \(GL(V_i)\) choose a map fixing \(E_i\), taking \(v\) to \(w\), and taking the rest of a complement of \(E_i+\langle v\rangle\) in \(D_i^{\rm dom}=D\cap V_i\) off \(D_i^{\rm dom}\) modulo \(E_i+\langle w\rangle\). On all other blocks one can use the identity. Thus the common part of the two domains in this block is exactly \(E_i+\langle w\rangle\). Translate the finitely many displayed entries on \(w\) so that both conditions agree on the common part. This is possible by linear extension, with zero offsets on \(E\) and outside the original prefix. No tree action is needed. The translated condition is compatible with the original one and forces a finite variant of \(z_{i,w}\) to be in \(D_i\). This contradicts the forced closure and negative membership. Finally every vector in \(E_i\) is the sum of two outside it. The lemma and closure give the conclusion.

All the tests used here are bounded once the row structures, proposed families and ordinary finite-tuple sets have been supplied. For finite modifications it is enough to test every finite compatible prefix, keeping a specified old tail.

For later use, if \(i\ne i'\), two coherent sections for these indices cannot have the same eventually nonzero base path. Otherwise the lemma gives two nonzero vectors in different direct summands whose images agree eventually, contradicting eventual injectivity on their span. Hence the set of eventually nonzero base paths of all these sections maps onto \(\theta\) by sending each to its unique index \(i\).

## 6. Reading invariant names from these sets

We give the details because certifying the individual sections alone would not show that a transitive candidate contains the symmetric rank. Fix a set product prefix. On one supporting factor a support \(F=(r,E)\) has the generating tuple
\[
                    a_F=(c_r,(z_{i,v}:v\text{ in a chosen block basis of }E)).
\]
For an empty projection \(r=0\) omit the frame. A product support has the finite collection of these tuples. The sets of all frames and of all coherent sections on each factor are assumed given.

**Orbit description.** The set of evaluations of all group translates of \(a_F\) consists of any allowed \(r\)-frame, together with any sections for the indicated block indices whose base vectors are jointly independent at every sufficiently late row. For multiple factors take the indicated finite product. In one direction this follows from the action on names. Conversely each chosen section is a finite modification of some \(z_{i,v'}\) by Section 5. The \(v'\)'s are independent in their respective blocks. A simultaneous change of domain realizes these basis assignments. The chosen frame is realized independently by a tree word. All remaining finite differences can be supplied by translations, extending the offsets linearly from this finite basis. To be explicit about the ground nature of these translations, the finitely many row coordinates of the offsets in the actual frames belong to fixed countable ground vector spaces, so the finite array can be extended using ground basis choices. The assertion about the orbit concerns existence of a ground automorphism for each actual finite tuple and does not require choosing a ground map simultaneously for all tuples.

For a larger support \(F'\) containing \(F\) (longer prefix, larger block subspaces), projection between their orbit sets is given by restricting frames and evaluating linear combinations of the larger section tuple. The translates preserve these linear identities exactly, including at the early rows. As noted in Section 3, coincidence of two tuple evaluations implies that the translating maps differ by an element of the pointwise stabilizer. In particular, for any name with support \(F\) its translated value is determined by the translated tuple.

**Reading a Boolean value.** Suppose a ground Boolean coefficient \(b\) is fixed by the support subgroup for \(F\). Form the ground set of raw conditions \(p\le b\) with no active factors outside the support and, at each support factor, with domain precisely \(E\), length \(m\ge r+1\), and tree stem \(s\). Trivial supported factors can be filled in first. Support reduction shows that whenever \(b\) is true, one of these conditions is in the generic. Here the comparison \(p\le b\) is in the regular open completion of the set product.

Test such a condition on a tuple \(a\) in the orbit of \(a_F\) by the following bounded conditions on each factor.

1. The specified frame extends the projection of \(s\) to \(G_r\).
2. Some allowed \(m\)-frame extending that \(r\)-frame expresses all the displayed base paths at \(n<m\), and sections at \(n+1<m\), by precisely the maps \(e_n,d_{i,n}\) of \(p\) on the indicated basis.
3. At every \(n\ge m\) the base vectors of the tuple are independent.

Let \(R_b(a)\) say that some such \(p\) passes. Then for every ground automorphism \(\sigma\),
\[
             R_b((\sigma a_F)^G)\quad\Longleftrightarrow\quad
                         \sigma b\in G .
\]
For the identity, one direction follows from the generic condition described above. For the converse suppose \(p\) passes on the actual tuple and a generic condition forces \(\neg b\). Extend the latter in the generic to lengths at least those of \(p\), then apply support reduction. Call the resulting condition \(q\). The actual frames and the frames witnessing test 2 differ by elements of the projected groups with identity projection on the first \(r\) rows. Their eventual values therefore supply elements of \(G\), trivial on \(G_r\), sending the displayed maps of \(p\) to those of \(q\) throughout the shorter prefix. In more detail, the projected difference word is in \(\Gamma_m\), its projection to \(G_r\) is identically the identity by freeness, and its eventual value lifts to the full diagram. The two stems have compatible \(r\)-projections by test 1. Extend the shorter part of the target stem if necessary, or take \(q\)'s stem at least as long as \(s\) from the outset. Use the left quotient of the stems through the height of \(s\), with the required eventual constant thereafter. This is a word in \(\Gamma\) trivial on the entire \(r\)-projection. It sends \(p\) to compatibility with \(q\), since test 3 supplies the remaining injectivity promise. This contradicts the invariance of \(b\). The general case follows by replacing the generic by \(\sigma^{-1}G\). The frame sets and all coherent-section sets used in the test do not change.

**Name evaluation.** Take a ground invariant low-rank name list \(\mathcal N\), closed under children, formed as in Section 4 by using only hereditarily symmetric names. Choose supports \(F_x\) for names \(x\in\mathcal N\) in the ground. For each pair \(x,y\) with \(y\) an immediate child of \(x\), take a joint support \(F_{xy}\) by maxima of row bounds and sums of the subspaces. Let \(b_{xy}=\|y\in x\|\), calculated in the full ground Boolean algebra. The joint support fixes this coefficient. Use the orbit sets just described, with their projections, in the recursion
\[
 J(x,a)=\{J(y,u\restriction F_y):
 y\text{ is a child of }x,\ u\in O_{F_{xy}},\
 u\restriction F_x=a,\ R_{b_{xy}}(u)\}.
\]
The tuple \(a\) ranges over the full orbit \(O_{F_x}\). This recursion is on name rank. It computes the actual value of \(\sigma x\) whenever \(a=(\sigma a_{F_x})^G\). Indeed, every joint tuple has a simultaneous ground translate. On that translate the preceding Boolean test is exact, and its parent value is the same by stabilizer agreement. Conversely, every actual member of the translated name has some translated child realizing it, using that same translate of the joint tuple. This proves the assertion inductively.

The union of the ranges for all the names on the list is thus exactly the relevant rank segment. Each translated name has the rank bound, and the identity translates suffice for surjectivity. No set consisting of the distinguished generic frames in all the rows is required. The actual tuple is used only in the verification of the recursion.

## 7. A height certificate that works at singular limits

Here is one precise coding convention for the rows. For an infinite ordinal \(\tau\), a code is a subset of \(\tau\times\tau\) with
\[
                  C\cap(\xi\times\xi)\in L\qquad(\xi<\tau).
\]
For each column \(a<\tau\), use that column as a subset \(C_a\) of \(\tau\). A row consists of countably many sets of pairs \((C_a,k)\), \(k<\omega\), with their membership in the respective sets specified by an additional ground relation on \(\omega\times\tau\times\omega\). More precisely a row is the range of
\[
      \ell\longmapsto \{(C_a,k):(\ell,a,k)\in R\},\qquad \ell<\omega,
      \quad R\in L .
\]
The decoding convention involves only bounded operations. Every row must have at least one such presentation. No sequence of presentations is demanded. Equivalently, existentially supply a set of presentations together with the assertion that each row has some presentation in the set. Constructibility of every required object is certified by a common sufficiently high level of L.

At the real stage \(\tau=\kappa_j\), code a branch through a projection by a subset of \(\kappa_j\) using a fixed ground bijection for positions and values. For any \(\xi<\kappa_j\) all positions seen below the code bound \(\xi\) are bounded in \(\kappa_j\) by regularity. Use the columns for the \(\Gamma_{n+1}\)-translates of a single frame \(c_{n+1}\). Every required initial square belongs to L because the corresponding initial segment of the frame belongs to L. The ground incidence relation is given by the eventual action on the fixed countable presentation of \(W\). If the objects in the associated spaces were first defined with actual branches in place of their ordinal codes, apply this injective recoding of pairs throughout the row and the base paths. These recoded rows and the surjection of Section 5 witness the following test at the true height.

For ordinals \(t<\tau\), let \(H(t,\tau)\) say that there exist a sequence \((A_n:n<\omega)\) of rows with presentations as above at \(\tau\), a set \(B\) of sections through them, and a function \(B\to t\) onto. We require only that each member of \(B\) be a section. We do not quantify over a full product as a set. The test is \(\Sigma_1\).

**Lower bound.** In \(M\), if \(t\ge\theta_j\) and \(H(t,\tau)\), then \(\tau\ge\kappa_j\).

Suppose \(\tau<\kappa_j\). It suffices to obtain a contradiction to the existence of a surjection onto \(\theta_j\), by composing the given map with a ground ordinal retraction. First choose a bounded prefix \(U_a\) in which each *individual row* belongs, with a uniform \(a\) for all the rows. At \(j=0\) take \(a=0\). At a successor \(j\) take \(a=j\). Section 4 gives these assertions since the codes are ordinal sets of length of cardinality less than \(\kappa_j\), and each incidence relation is constructible. At \(j=0\), the continuum in \(U_0=L\) is \(<\theta_0\). At \(j=k+1\), the continuum in \(U_j\) is \(<\theta_j=\kappa_k\), which remains a cardinal there. Indeed, \(P_{<k}\times Q_k\) has dense ground size at most \(\theta_k\), so by counting nice names it leaves at most \(2^{\theta_k}<\kappa_k\) reals, and \(T_k\) adds none over it.

Now suppose \(j\) is a nonzero limit and \(\lambda=\theta_j=\sup_{k<j}\kappa_k\). Let \(\rho=\operatorname{cf}^L(\tau)\).

* If \(\rho<\lambda\), fix a ground cofinal sequence in \(\tau\) of length \(\rho\). For a limit \(\tau\), the code is determined by the sequence of the constructible initial squares at these bounds. Encode this sequence by \(\rho\) ground ordinals. Choose a successor \(a<j\) with \(\rho<\kappa_a\). Section 4 places every such sequence in \(U_a\), uniformly in the code. To avoid an endpoint in this argument, **require \(\tau\) to be a limit ordinal in the test \(H\)**. All the actual heights are limit ordinals.
* If \(\rho\ge\lambda\), the code is already in \(L\). By support reduction an ordinal set in the symmetric product lies in the extension by finitely many factors. Since \(\tau<\kappa_j\), we can first remove all factors at or above \(j\) by the short-sequence assertion. For precision about combining these statements, the projection to the finitely many supporting factors is independent of the prefix \(P_{<j}\) over their common factors. Their full extensions intersect in the extension by those common factors, by the product intersection lemma. Thus the code belongs to an extension by a forcing of ground size \(<\lambda\). For every \(\xi<\tau\) a condition in that generic decides the initial square to be a ground object. By cofinality some fixed condition does this unboundedly often. The union of the ground decisions of that condition recovers the entire code in L. Equivalently one can apply the usual small-forcing argument for fresh subsets to the ground tree of squares. In this case take \(a=0\).

In the cofinality argument, the small forcing preserves the regular cardinal \(\rho\) when \(\rho\) is infinite and larger than its size, so the unbounded repetition assertion holds in the small extension. For the case \(\rho<\lambda\), choose \(a\) a successor as stated so the preceding continuum estimate is available, now bounded by \(\kappa_{a-1}<\lambda\).

In all cases pass to the hybrid model with full prefix \(U_a\). There is a fixed set in \(U_a\) containing all potential row values there, by their rank bound or by the coding convention. Its wellordering gives ordinal codes for the rows. The short-sequence assertion puts the whole row sequence in \(U_a\), and likewise every individual section. Each row is countable in \(U_a\), either by its presentation or by the same assertion for an enumeration. Hence in \(U_a\) the full product of these rows has size at most the continuum. At \(a=0\) this is at most \(\omega_1\); at a successor \(a\) it is at most a ground ordinal strictly below \(\kappa_{a-1}\). In particular the whole list of potential sections has length \(<\kappa_a\) in ground ordinals. Encode the proposed surjection, extended by a dummy value off \(B\), by its values on this wellordered list. The short-sequence assertion puts that function in \(U_a\) too. This is impossible since the list has cardinality below a preserved cardinal at most \(\theta_j\), namely \(\omega_2\) or \(\kappa_{a-1}\). The lower bound follows.

The key point at a countable limit is the *same* bound \(a\) for all the separate presentations, obtained from the cofinality of the proposed height. Sums of earlier Morris examples by themselves would defeat the lower bound.

It follows by induction that any continuous increasing sequence \((t_j:j\le a+1)\) starting at \(\Omega\) and satisfying \(H(t_j,t_{j+1})\) at every step has \(t_j\ge\theta_j\) throughout. The true sequence works. In particular \(L_{t_{a+1}}\) contains \(H_{\kappa_a}^L=L_{\kappa_a}\).

## 8. The class union satisfies ZF

For completeness the product admits a direct forcing argument. This also describes how to use the construction as a relative consistency proof without assuming a transitive model.

Every set name and every condition of the class product belongs to a prefix. Interpret the hereditarily symmetric names by a class generic meeting all ground-definable dense classes with set parameters. Such a generic can be constructed externally over a countable ground model. On each prefix its restriction is set generic. The resulting class of values is the increasing union of the prefix symmetric models. The name convention for the product makes a prefix name hereditarily symmetric in any longer product, and restriction of the support groups shows the converse for names living on a prefix.

For any fixed formula define the symmetric forcing relation recursively. Atomic equality and membership are evaluated in a set product covering the names and condition. These are independent of the chosen bound. Use the usual conjunction and negation clauses, and force an existential formula if below every extension there is a further extension forcing the matrix of some hereditarily symmetric name. This is a first-order definition in the ground for each fixed formula, since names and conditions are sets and membership in the ground product system is definable. The usual truth lemma follows by induction using the corresponding definable dense classes, and the symmetry lemma follows from the group actions. This argument can instead be phrased in the Boolean quotient of names for an externally ill-founded ground.

If all parameters of a formula are prefix names, its forcing truth is decided entirely on that prefix. In fact, if \((p,s)\) forces it, any extension of \(p\) with any tail condition is compatible with a translate of \((p,s)\) fixing all parameters. The forcing relation is regular by its recursive clauses. Hence \(p\) itself forces the formula.

Separation on a prefix set with prefix parameters can therefore be performed with a prefix name, using the forcing coefficients just described for the individual immediate children. The chosen name is symmetric by the symmetry lemma. For Collection let \(\dot x\) and all parameters be on the prefix \(P_{<a}\). For each immediate child \(\dot y\) of \(\dot x\) and each \(p\in P_{<a}\), if there exists a condition with prefix exactly \(p\) forcing both membership and a matrix \(\varphi(\dot y,\dot z)\) for some hereditarily symmetric name \(\dot z\), choose one such condition and name by the canonical ground wellordering. There is a ground set bound on the ranks of these names. Whenever the existential instance holds for an actual member, use the truth lemma to get a witnessing condition and take its prefix \(p\). The selected condition for that pair can be moved by tail automorphisms into compatibility with any tail below \(p\), preserving the membership and parameters. The moved name has the same rank bound. Thus it is dense below \(p\) to have a witness within that bound. This proves Collection with a rank segment as collecting set, since the rank segments are sets of the union by Section 4. The argument applies to each instance without a truth predicate for the class.

Pairing, Union, Infinity, Extensionality and Foundation follow from the transitive prefix construction, and Power Set from stabilization. Separation and Collection give Replacement. Over an arbitrary countable ground model the same arguments are formalized on each set prefix, including the internal rank inductions, and on the external generic quotient for each standard axiom instance. In particular there is no induction externally along the ordinals of an ill-founded ground. For Foundation of the union, a nonempty set and all its members already belong to a common prefix, where Foundation holds. Since Con(ZF) gives a countable model of ZFC+\(V=L\) by constructibility and completeness, this proves the required consistency reduction for the construction.

## 9. The positive definition

Here is a uniform \(\Sigma_1\) certificate for \(Y=V_a\), with \(a\) an ordinal. Require the following set data.

1. A height sequence through \(a+1\) as in Section 7, starting with \(\Omega\), with nonzero limit ordinals at successor positions. Supply all its witnesses, allowing a set of alternatives under bounded existential quantifiers where choice is unavailable. Supply the true constructible hierarchy through the heights used to witness the initial-square and incidence conditions, and through \(t_{a+1}\).
2. Inside \(L_{t_{a+1}}\), compute the canonical ground system strictly before \(a\), its set forcing algebra, the invariant list \(\mathcal N_a\) of all hereditarily symmetric names of rank \(<a\) formed by the recursion in Section 4, their chosen supports and the joint supports, and the Boolean data for Section 6. The algorithm uses fixed ordinary first-order formulas relativized to this one supplied set.
3. At each stage before \(a\), and for every finite projection, give a nonempty set of actual cofinal branches closed under the appropriate \(\Gamma_r\) action. Construct the associated rows and adjacent spaces by Section 2 from those sets. For each indicated label supply a family \(D_i\) satisfying the exhaustion test of Section 5. Require the defining equivalences for all operations, incidences, and projections. A frame is never required to be chosen simultaneously for all the rows.
4. Using these sets form exactly the finite orbit sets of Section 6. Supply the Boolean tests and the table satisfying the recursion there. Require \(Y\) to be the range of this table on the specified name list.

We spell out the absoluteness needed for step 2. Use the least constructible tree satisfying the tree lemma, explicitly including homogeneity, normal splitting and the \(\kappa_j\)-Suslin condition. The assertions on forced branch orbits for the full tree and projections can be tested with Boolean names for subsets of the sets of nodes, using the ordinary Boolean clauses with bounded quantifiers over the nodes, groups and ordinals in question. A purported counterexample branch always has such a name, by its membership coefficients. Thus no quantification over arbitrary forcing extensions is used in this selection. The tree and the candidate sets of nodes, all words, all potential antichains, projected groups, and these Boolean computations lie in \(H^L_{\kappa_a}\) when \(j<a\). Indeed each local raw parameter has cardinality at most \(\theta_a\) up to a fixed finite number of power sets, and the supports and algebra of the prefix are bounded the same way. The list of names and the tables of ground data for rank \(a\) have hereditary size at most \(\beth_{a+\omega}(\theta_a)<\kappa_a\) in L. Coefficients for atomic Boolean formulas on this list are computed by recursion on the names. When choosing canonical supports or bases one works in the same bounded sets. The cardinal and power-set calculations defining all \(\theta_j,\mu_j,\kappa_j\) for \(j<a\) are correct inside \(L_{t_{a+1}}\): all needed constructible subsets and comparison functions are present by the bound and constructible condensation. Thus the ground algorithm in any passing certificate returns the actual system, regardless of any errors of that constructible level about its own upper cardinals. If \(a=0\) the empty list gives the empty rank.

The remaining requirements are bounded after supplying sets for ordinary coding operations. For example a declared finite-tuple set on a given set must contain the empty tuple and be closed under appending every entry, and each listed object must be a finite tuple of entries. These tests force equality with the full finite-tuple set. The corresponding tests for a finite collection of sorts use the tagged union. Restrictions and finite linear identities then have bounded formulas. A purported cofinal branch is checked directly against the ground tree at all its levels. The constructible hierarchy through a supplied ordinal has a \(\Sigma_1\) definition by giving the entire recursion and the set satisfaction tables at its levels, verifying both directions of the definable-subset clause using all formula codes and finite parameter tuples. Large existential witnesses under a bounded universal quantifier can be collected into a single set in ZF. No occurrence of a claimed full power set of a newly added set is used in these tests.

All actual witnesses exist in \(M\), by Sections 2–8 and the true ground scales. Conversely Section 7 forces the tall ground level. The single-orbit lemma and closure under the group force the listed frames to be exactly the actual ones. Section 5 forces the listed section families to be exactly the actual ones. The Boolean computation in Section 6 therefore gives precisely \(V_a^{M_a}=V_a^M\). This is the no-false-positive implication.

Finally a total single-valued \(\Sigma_1\) graph also has a \(\Pi_1\) definition, by ruling out a different value. For power set use a certified rank \(Y=V_a\) with \(y\in Y\) and check
\[
          (\forall z\in x)\ z\subseteq y
       \quad\land\quad
          (\forall z\in Y)\ (z\subseteq y\ \longrightarrow\ z\in x).
\]
All subsets of \(y\) belong to \(Y\). This gives the positive definition of \(x=\mathcal P(y)\), whose ordinary negative test already has an existential witness. One can replace \(\Omega\) by its singleton by bounded extraction of its unique member, and conversely the singleton can be supplied as an existentially witnessed pairing. Section 4 verifies that the parameter is the true \(\omega_2\) of the model.
