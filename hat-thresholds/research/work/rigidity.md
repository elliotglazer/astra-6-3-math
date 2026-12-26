# Three players cannot guarantee two correct hats

**Theorem (ZFC).** For every set \(K\) of size at least two, three players seeing both other stacks cannot guarantee one fully correct announcement of two distinct binary hats. This also excludes every larger number of hats per announcement, by truncation. The strategy functions are arbitrary.

## A rigidity lemma

Let \(X=2^I\), \(Y=2^J\), with their compact product topologies and regular fair product probabilities. For each \(x\in X\) let \(H_x:Y\to\mathbb R\) be continuous of integral zero. For each \(y\in Y\) let \(U_y:X\to\mathbb R\) be of the form
\[
 U_y(x)=\tfrac12\bigl(s_1\chi_{e_1}(x)+s_2\chi_{e_2}(x)\bigr),
 \quad s_j\in\{-1,1\},\qquad
 \chi_e(x)=(-1)^{\sum_{v\in e}x(v)},
\]
where each \(e_j\) is a nonempty finite subset of \(I\). Repetitions are allowed. Suppose
\[
                   H_x(y)\le U_y(x)\qquad(x\in X,\ y\in Y).
\]
Then equality holds for every \(x,y\). No continuity or measurability is assumed in either indexing variable.

**Proof.** Index the distinct polynomials \(U_y\) as \(U_t\), choosing one representation for each. In particular a zero polynomial gets only one index. Let
\[
 C_t=\overline{\{y:U_y=U_t\}}.
\]
By continuity \(H_x(y)\le U_t(x)\) for every \(y\in C_t\), for every \(x\).

Choose countably many \(t_j\) for which \(\mu(\bigcup_j C_{t_j})=1-r\) is maximal among countable subfamilies. This is possible by uniting a sequence of choices approaching the supremum. A finite family is allowed, and include the zero polynomial if present. Set
\[
 D_j=C_{t_j}\setminus\bigcup_{k<j} C_{t_k},\quad
 p_j=\mu(D_j),\quad
 S=\bigcup_j(e_{t_j,1}\cup e_{t_j,2}).
\]
Every \(C_t\) meets the residual set outside \(\bigcup_j C_{t_j}\) in measure zero. Replace this residual set by a Borel subset \(R\) of measure \(r\) depending on countably many coordinates. Indeed each closed set has a countably supported Borel superset of the same measure, by taking countably many clopen supersets approaching its measure using regularity and compactness.

We will use the following claim.

> Every assignment of \(x\) on a countable subset of \(I\) extends to one with \(H_x\le0\) on a fixed union of compact subsets of \(R\) of total measure \(r\).

Here are details. Consider positive-measure compact \(P\subseteq R\) depending on countably many coordinates and having positive measure in every nonempty relatively open set. Every positive-measure countably supported Borel subset of \(R\) contains such a \(P\). Project to the countable support, take a positive compact subset and pass to the support of its restricted measure, which has full restricted measure by second countability. Pull back to \(Y\).

Let \(\lambda(P)\) be the least size of a cover of \(P\) by the \(C_t\), necessarily uncountable. Restrict to \(P\)'s minimizing \(\lambda(P)\) among sets of the same kind inside themselves. Such a set exists in every positive countably supported Borel subset of \(R\), by minimization. Take a maximal disjoint collection of these sets. It is countable by positivity, and covers \(R\) up to a null set since the remainder is again countably supported Borel. For each selected \(P\), every nonempty relatively basic clopen subset of \(P\) has the same covering number as \(P\).

For a selected \(P\) fix a cover by \(\lambda=\lambda(P)\) of the \(C_t\). There is \(J'\subseteq J\) of size at most \(\lambda\), containing a countable support of \(P\), such that every fiber of the projection of \(P\) onto \(J'\) lies in one member of this cover.

To verify this projection fact, start with the countable support \(J_0\). For every finite binary assignment \(p\) on \(J_n\) and each selected \(t\), consider finite assignments \(q\) off \(J_n\) with nonempty domain and \([p\cup q]\cap C_t=\varnothing\), where brackets denote basic cylinders. Choose a maximal family of these \(q\)'s with pairwise disjoint domains. Whenever the family has size at most \(\lambda\), add all its domains to \(J_{n+1}\), retaining \(J_n\). Put \(J'=\bigcup_n J_n\), of size at most \(\lambda\). If a fiber is contained in no selected \(C_t\), for each \(t\) take a basic neighborhood meeting the fiber and disjoint from \(C_t\). Split its defining assignment into \(p\) on \(J'\) and \(q\) off \(J'\). At a stage containing the finite domain of \(p\), either \(q\) is empty or the corresponding maximal family has size greater than \(\lambda\). Otherwise maximality would be contradicted by \(q\), whose domain misses \(J'\). Recursively over the cover choose the empty assignment when possible or an alternative \(q\) avoiding \(J'\) and all earlier domains. These assignments with the prescribed projected point give a point of the fiber missed by the cover.

For each projected point select one \(t\) whose \(C_t\) contains its whole fiber. Inside every nonempty relatively basic clopen subset of the image there are at least \(\lambda\) distinct selected polynomials. Otherwise the inverse patch would have a smaller cover. There are at most \(\lambda\) such patches. We impose one requirement per patch, asking that one selected polynomial there take value \(\le0\).

Number the requirements for each \(P\) by ordinals below \(\lambda(P)\). Process indices in increasing order, handling the at most countably many requirements at each index in turn. At an index \(\xi<\lambda(P)\) there are at most \(\max(\aleph_0,|\xi|)<\lambda(P)\) previously assigned coordinates, counting the prescribed ones. Fewer than \(\lambda(P)\) polynomials can have their chosen representations supported wholly there. Take one in the patch with a fresh coordinate. Assign bits as necessary to make the signed character containing it equal to \(-1\). The other signed character is at most \(1\), so this meets the requirement permanently.

Complete \(x\) arbitrarily. Every relative basic open set of \(P\) projects onto a relatively open set, since \(J'\) contains a support of \(P\). It therefore meets a fiber in some \(C_t\) for which \(U_t(x)\le0\). By continuity \(H_x\le0\) on \(P\). This proves the claim.

Apply the claim with arbitrary prescribed bits on \(S\). Integrating \(H_x\) gives
\[
                      0\le\sum_j p_j U_{t_j}(x).
\]
The right side depends only on those bits and is continuous by uniform convergence. Its integral in the fair bits is zero. It is therefore identically zero.

If \(r>0\), choose \(y\) in a selected \(P\). Since the zero polynomial was included in the countable family if present, \(U_y\ne0\). It is centered and continuous, so there is a finite assignment giving \(U_y(x)<0\). Use the claim to extend this assignment together with any compatible bits on \(S\). Then \(H_x(y)<0\) while \(H_x\le0\) on the selected compact sets. The strict inequality holds in a relative neighborhood of positive measure in \(P\). Integrating now gives \(0<\sum_jp_j U_{t_j}(x)\), a contradiction. Thus \(r=0\).

For every \(x\), equality of the integrals forces \(H_x=U_{t_j}(x)\) almost everywhere on each \(D_j\). It follows by continuity that this equality holds on the support \(P_j\) of the measure restricted to \(D_j\), **for all \(x\)**. These supports have union of full measure and all depend on a common countable set of coordinates \(J_*\subseteq J\). Indeed, up to a null set each \(D_j\) is Borel on countably many coordinates by the clopen approximations above. Its measure support is the inverse image of the support of that projected restricted measure, by the product form of the probability.

Every \(y\in Y\) is the limit of a sequence \(y_k\in\bigcup_j P_j\). Keep all coordinates off \(J_*\) fixed at \(y\) and use density on the countable projection. Take \(y_k\in P_{j_k}\). For every \(x\),
\[
             H_x(y)=\lim_k U_{t_{j_k}}(x).
\]
These bounded polynomials converge in \(L^2(X)\) by dominated convergence. Distinct such polynomials have \(L^2\)-distance at least \(1/2\), since their coefficients in the orthonormal character system lie in \(\tfrac12\mathbb Z\). They are consequently eventually the same polynomial. So \(x\mapsto H_x(y)\) is a centered continuous polynomial. It lies below \(U_y\), also centered and continuous, hence equals it everywhere. This proves the lemma.

## Application

Suppose a strategy for players \(A,B,C\) guarantees a win. Let their stacks be \(a,x,y\) respectively. Fix \(y\) and consider the four deals
\[
                  (a,x,y),\quad(a,\bar x,y),\quad
                  (a,x,\bar y),\quad(a,\bar x,\bar y),
\]
where bars denote bitwise complement. Write \(N_A,N_B,N_C\) for the numbers of successes by each player among these four deals.

For fixed \(x,y\), \(N_A\) is a continuous function of \(a\) with integral \(4/4=1\), since each exact two-hat announcement is a cylinder of measure \(1/4\). For fixed \(a,y\), the contribution to \(N_B\) with \(y\) unflipped is the indicator that \(x\) has the prescribed parity on the two positions announced by \(B\) on seeing \(a,y\). Exactly one of \(x,\bar x\) gives the prescribed two bits if the parity agrees, and neither otherwise. The same applies for flipped \(y\) with its possibly different announcement. Thus \(N_B-1\) is a sum of two signed edge characters divided by two. Finally \(N_C\le2\) by pairing deals that differ only by complementing \(y\).

The guarantee implies \(N_A+N_B+N_C\ge4\), so
\[
                    H_x(a)=1-N_A\ \le\ N_B-1=U_a(x).
\]
The lemma forces equality at every \(a,x\). As \(y\) was arbitrary, \(N_A+N_B=2\) and \(N_C=2\) for every \(a,x,y\). This is impossible. Fix \(a,x\), and choose \(y\) of the opposite parity on the pair announced by \(C\) on seeing them. Then \(C\) fails on both deals with \(x\) unflipped and has \(N_C\le1\).
