# Two auxiliary obstructions

The first result treats an exact threshold in the auxiliary collision game. The second records a necessary condition on a winning strategy in the original game. Neither one by itself settles the four-player problem.

## A binary obstruction to forcing a monochromatic pair

Let \(A,B\) be arbitrary sets with at least two points. Given any functions
\[
 e:2^B\longrightarrow[A]^2,\qquad f:2^A\longrightarrow[B]^2,
\]
there are \(x\in2^A,y\in2^B\) with \(x\) nonconstant on \(e(y)\) and \(y\) nonconstant on \(f(x)\). In fact one can replace the condition that \(y\) be constant on \(f(x)\) by membership in **any** closed \(H_x\subseteq2^B\) of regular Haar measure at most \(1/2\). The conclusion then asks for \(x\) nonconstant on \(e(y)\) and \(y\notin H_x\). No regularity is assumed of the players' functions.

Here is a proof including the required projection argument. Suppose that no such \(x,y\) exist. For \(a\in[A]^2\) write
\[
 C_a=\overline{\{y:e(y)=a\}}.
\]
Whenever \(x\) separates the endpoints of \(a\), the closed set \(H_x\) contains \(C_a\).

Choose a countable sequence of distinct edges \(a_j\) whose closed sets cover the largest possible measure \(1-r\) attainable by a countable subfamily. A finite family is allowed. This maximum exists by taking a union of countably many families approaching the supremum. Write \(D_j=C_{a_j}\setminus\bigcup_{k<j}C_{a_k}\), \(p_j=\mu(D_j)\), and let \(S\) consist of the endpoints of these edges. Every closed \(C_a\) has measure zero outside \(\bigcup_j C_{a_j}\).

First suppose \(r>0\). There is a Borel set of measure \(r\) disjoint from \(\bigcup_j C_{a_j}\) whose membership depends on countably many coordinates. Indeed, enclose each \(C_{a_j}\) in a countable intersection of clopen supersets of the same measure as \(C_{a_j}\). Compactness and outer regularity supply these supersets. Take the complement of the countable union of the enclosures.

Inside this residual set consider positive-measure compact subsets \(P\) depending on countably many coordinates and having strictly positive measure on every nonempty relatively open subset. Such a \(P\) exists in any positive Borel subset depending on countably many coordinates. Project to those coordinates, take a compact subset of positive measure, pass to the support of the restricted measure there, and pull back. The support has full restricted measure since the projected space has a countable base. Write \(\lambda(P)\) for the least size of a subcover of \(P\) by the \(C_a\). This is uncountable since every \(C_a\cap P\) has measure zero.

Restrict to such \(P\) for which \(\lambda(P)\) is minimal among the values on the same kind of subsets inside \(P\). There is one in every positive countably supported residual Borel set by minimization. A maximal disjoint family of them is countable by positivity and covers the residual set up to a null set, since the remaining portion is again a countably supported Borel set. Select finitely many \(P\)'s with total measure greater than \(r/2\). In each \(P\) every nonempty relatively clopen patch has the same covering number as \(P\).

### Projection fact

For each selected \(P\) take a subcover \(C_a\) indexed by \(\lambda=\lambda(P)\) edges. There is \(J\subseteq B\) of size at most \(\lambda\), containing a countable support of \(P\), such that every fiber of the projection \(P\to2^J\) over its image is contained in one member of this subcover.

To see this, begin with a countable support \(J_0\). Given \(J_n\), for each finite binary assignment \(p\) on \(J_n\) and each chosen edge \(a\), consider the finite assignments \(q\) on \(B\setminus J_n\) with \([p\cup q]\cap C_a=\varnothing\), where brackets denote a basic cylinder. Choose a maximal family of these \(q\)'s with disjoint nonempty domains. For every such family of size at most \(\lambda\) add all its domains to \(J_{n+1}\), retaining \(J_n\). The union \(J\) after countably many steps has size at most \(\lambda\).

If a fiber is contained in none of the chosen \(C_a\), for each \(a\) choose a basic neighborhood disjoint from it meeting the fiber. Split the assignment into \(p\) on \(J\) and \(q\) off \(J\). Take \(n\) with the finite domain of \(p\) in \(J_n\). If \(q\) is nonempty the corresponding maximal family at that stage has size greater than \(\lambda\), by disjointness from \(J\) and maximality. Thus for every \(a\) one can use the empty assignment when possible or choose an alternative \(q\) avoiding \(J\) and all domains previously used in this recursion. Combining these assignments with the prescribed point on \(J\) gives a point of the fiber outside the subcover. This proves the fact.

### Completing the proof

Fix arbitrary bits \(x\) on \(S\). For each \(P\), associate to each point in its projected image one chosen edge whose closed set contains the entire fiber. In every nonempty relatively basic clopen patch of that image, at least \(\lambda(P)\) distinct edges occur. Otherwise their closed sets would cover the inverse patch in \(P\) with too few members. Process the selected regions in nondecreasing order of \(\lambda(P)\), merging those with equal cardinal. For each cardinal \(\lambda\) there are at most \(\lambda\) requirements, one per projected basic patch, since only finitely many regions were selected. Enumerate these in an initial ordinal of size at most \(\lambda\). At each step fewer than \(\lambda\) vertices have been assigned, including the countably many in \(S\). Choose one of the indicated edges with a fresh endpoint and assign bits making its endpoints different. Extend arbitrarily to all of \(A\).

Each selected \(P\) now lies in \(H_x\). Indeed every nonempty relative basic open set in \(P\) projects onto a relatively open set, since a support of \(P\) was included in \(J\). It consequently meets a fiber contained in some \(C_a\subseteq H_x\) for an edge just separated. Use closedness of \(H_x\).

For every assignment on \(S\) we have therefore shown
\[
 \sum_{P\ \mathrm{selected}}\mu(P)
 +\sum_j p_j\,\mathbf1[x\text{ separates }a_j]\le \tfrac12.
\]
The pieces are disjoint. Averaging over independent fair bits on \(S\) gives a left hand side strictly larger than \(r/2+(1-r)/2=1/2\), a contradiction.

If \(r=0\), then simply \(\sum_j p_j\,\mathbf1[x\text{ separates }a_j]\le1/2\) for every \(x\). The sum has expectation \(1/2\). Its variance is \(\sum_j p_j^2/4>0\), since indicators of separation on distinct edges are pairwise independent even when edges meet. This final contradiction proves the assertion.

## A necessary collision-cover property in the four-player game

Let \(W\subseteq2^T\) be infinite and have the finite-list average bound \(1/2\) for four roles. A winning strategy at \(K\) implies the following. There are three players choosing sets of at most \(|W|\) positions on seeing two other functions \(F_b:K\to T\). For every triple of functions at least one player's own function fails to be injective on that player's selected set.

Indeed, take all positions that the original strategy would query of a given player when the other two stacks are \(w_b\circ F_b\) for \(w_b\in W\), and the fourth stack is constant 0 or constant 1. If all three own functions are injective on their sets, these three players can be simulated on \(W\), once for each constant. Add a dummy fourth player on \(W\) announcing a fixed triple of distinct positions with each of the eight patterns in turn. The resulting list of sixteen strategies has a deal with average score at most \(1/2\). The dummy contributes exactly \(1/8\), so the first three have average score at most \(3/8\). Their lifted stacks at \(K\) are independent of the fourth constant. The real fourth player therefore makes a fixed guess, correct on at most one of the two constants. The resulting average score is at most \(3/8+1/2=7/8\), contradicting the guarantee.

This argument also works for a finite list of candidate winning strategies if a strict average bound above \(7/8\) is hypothesized for every deal. The size of the selected sets is unchanged.
