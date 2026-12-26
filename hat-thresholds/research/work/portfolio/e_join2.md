# Local matching and the large-repeat transition

Let the $N$ actors carry tags of size at most two in a universe of $D$ labels. Call a label private if it occurs on only one tag. Greedily match an actor when both labels are as yet uncovered. In $A$ write $b_{i,A}$ for the number of matched actors with $i$ private labels, and $f_A,s_A$ for the numbers of unmatched actors with zero and one private label. Write $B=A^c$, $U_B$ for all labels in $B$, and $g_A=|A|-D+|U_B|$.

## Local matching

Put $U_B$ in the center. On $A$ erase all labels in $U_B$ and match again, in the induced global order. Use stars for these new counts. The number of private labels on each actor in $A$ is unchanged. We have
$$
 b_A^*\le b_A,\quad b_{0,A}^*\le b_{0,A},\quad b_{2,A}^*=b_{2,A},
 \qquad \Delta_A:=2(b_{0,A}-b_{0,A}^*)+b_{1,A}-b_{1,A}^*\ge0.
$$
Map every local match that was globally matched to itself. A new local match was prevented globally by an earlier global match sharing an endpoint $u$. This match belongs to $A$ because $u$ is absent in $B$. Assign the new local match to that earlier one. This blocker was not matched locally, since $u$ remained free for the later local match. Its other endpoint was either external or already locally covered. Neither can serve as an endpoint of a later local match. Thus every blocker receives at most one assignment. If the new match has no private endpoint, its shared endpoint $u$ is nonprivate. The other endpoint of the blocker is also nonprivate because it is external or already used locally. This proves injectivity even on the zero-private subfamily. Two-private matches are automatic in both scans. Adding the inequalities for $b_A-b_{2,A}$ and $b_{0,A}$ proves the bound on $\Delta_A$.

Let $E_A$ count globally matched labels owned in $A$ and witnessed in $B$. Let $c_A$ count unmatched repeated labels confined to $A$. The analogous local count satisfies $c_A^*=c_A+\Delta_A-E_A$ by counting repeated labels confined to $A$ in either scan. Moreover $f_A^*-f_A=b_{0,A}-b_{0,A}^*\ge0$ and $s_A^*-s_A=b_{1,A}-b_{1,A}^*$. Thus the common-column rule with exterior center gives at least
$$
 f_A/2-8\quad\text{on zero-private actors},\qquad
 f_A/2+s_A/4+(\Delta_A+E_A-c_A)/8-10\quad\text{in total}.
$$
Giving zero-private scores coefficient $u$ and one-private scores coefficient $v$, $0\le v\le u$, gives at least $u f_A/2+v s_A/4+v(\Delta_A+E_A-c_A)/8-10u$. Also $g_A=f_A-b_A+E_A-c_A-h$ by counting all labels absent from $B$, with $h$ the globally missing count.

## Thinning out one-crossing obstructions

Call a globally matched actor in $B$ a one-crossing obstruction if it has no private labels and precisely one of its endpoints occurs exactly once in $B$. The other endpoint occurs at least twice in $B$. Writing $L_1(B)$ for the number of such matches and $e_B$ for the number of distinct repeated labels in $B$, we have
$$
 L_1(B)\le e_B\le 2|B|-|U_B|=|B|-g_A+N-D.
$$
The first inequality uses disjointness of the matched tags.

For $B$, take a family of $O(\log d)$ equiprobable balanced half-subsets $B'$ of $B$, each paired with its complement, separating every actor pair with probability at least $2/5$. Independent uniform balanced halves and the union bound suffice for $N=O(d)$. Each actor is retained with probability $1/2$. Fix two witnesses for every repeated label in $B$. At least one is retained with probability at least $1/2+1/5$. Thus for $A'=(B')^c$,
$$
 \mathbb E g_{A'}\ge \tfrac12 (g_A+N-D)+\tfrac15 e_B.
$$

Suppose $g_A\ge t$, $L_1(B)\ge(9/10) g_A$ and $|N-D|\le t/100$. Some child has $g_{A'}\ge(27/40)g_A$. In particular it clears the next threshold $t'=3t/5$ with linear room if $t$ is linear. The threshold divided by $|B|$ increases by a factor tending to $6/5$. Start at fixed $t/|B|>0$ with $|B|$ linear in $d$, and stop when the ratio is at least $3/5$. It takes only a fixed number of levels, each with linear thresholds. At the last level the count bounds exclude $L_1(B)\ge(9/10)g_A$. All cuts can be listed beforehand, with at most a fixed power of $\log d$ cuts in total when starting with this many.

The same argument applies to any fixed lower ratio $L_1(B)\ge\alpha g_A$, $0<\alpha\le1$. Use threshold factor $1/2+\alpha/10$ and terminal ratio strictly between $1/(1+\alpha)$ and one, with $|N-D|$ small enough relative to the last threshold. This argument covers the obstruction from exactly one crossing. It needs a separate estimate for zero-private owners with two endpoints unique in $B$.
