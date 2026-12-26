# What the removed players can contribute on a small orientation cube

Consider a local model for the two-guess binary game on countable stacks. Fix the removal record, the orientations at the removed seats and all position tables. There are \(m\) survivors with signs \(a_i\in\{0,1\}\). Survivor \(i\) sees all the other signs and tries to predict its own sign. Such a point can be realized by predicting the sign twice on two positions known to be constant.

Removed seat \(j\) has a table indexed by the \(2^m\) survivor sign words. At each row it names two different positions and guesses \(00\) or \(11\). Its hidden coloring \(z_j\) gives the bits at the named positions. The tables are fixed independently of the hidden colorings. Allow every combination of the colorings, with repeated uses of one position in a table reading the same bit. A specified set \(T_j\) of survivors knows \(z_j\), and the remaining survivors have no access to it. A survivor can use any deterministic rule depending on its information.

This is an auxiliary finite question. In the full game a survivor sees the removed stack itself but can be missing information about the positions queried. Another table can also change when a hidden value is changed. Applying the results below requires checking the stated independence and visibility hypotheses.

## A sharp single-table bound

Let \(B(t)\) be the largest possible minimum number of hits among \(2^t\) such constant-word guesses, for one arbitrary binary coloring. Then
\[
\begin{array}{c|rrrrrrrr}
t &0&1&2&3&4&5&6&7\\ \hline
B(t)&0&0&0&1&3&6&14&29
\end{array}
\]

For the upper bound, let \(L=2^t\) and draw the multigraph with the \(L\) requested pairs as edges. If a coloring separates \(c\) edges, it and its complement score \(L-c\) hits together. Let \(k\) be the chromatic number of the underlying simple graph. An inclusion-minimal subgraph of chromatic number \(k\) has minimum degree at least \(k-1\), since otherwise one can delete a low-degree vertex and then put it back. Thus \(\binom{k}{2}\le L\). Split the \(k\) color classes uniformly into two groups as equal as possible. The probability of separating any edge is
\[
p(k)=\frac{\lfloor k^2/4\rfloor}{\binom{k}{2}},
\]
which is nonincreasing in integer \(k\ge2\). With \(K\) the largest integer satisfying \(\binom K2\le L\), this proves
\[
B(t)\le\left\lfloor\frac{L-\lceil Lp(K)\rceil}{2}\right\rfloor.
\]
The right side gives the displayed row.

For the matching examples use complete graphs. For even \(n=4,6,8,16\) label a balanced complete bipartite subgraph by target \(11\) and the remaining edges by \(00\). At each vertex the first label has degree one greater than the second. For \(n=9\) label the circulant of differences \(\pm1,\pm2\) by \(11\) and use \(00\) on the other edges. Here the two degrees coincide. If exactly \(u\) of the \(n\) vertices receive color one, the hit count equals
\[
\frac{\binom n2-u(n-u)}{2}+\frac{\delta(2u-n)}4,
\]
where \(\delta=1\) for even \(n\) and \(\delta=0\) for \(n=9\). In particular the minima for \(n=4,6,8,9,16\) are \(1,3,6,8,28\), respectively. Use \(K_4,K_6,K_8,K_8\sqcup K_9,K_{16}\sqcup K_4\) for \(t=3,4,5,6,7\), respectively, and pad to the required number of guesses arbitrarily.

## Paying for incomplete information

Write \(t_j=|T_j|\) and \(b(t)=B(t)/2^t\). A local guarantee \(w\) requires
\[
                     w\le\frac m2+\sum_j b(t_j).
\]
To see this, choose independent fair survivor signs. For each \(j\), freeze the signs outside \(T_j\) and choose a coloring minimizing the number of hits on the remaining \(2^{t_j}\) rows. This choice depends only on the signs outside \(T_j\). Its mean payment is at most \(b(t_j)\). The entire data visible to survivor \(i\) still depend only on signs other than \(a_i\), even if the sets \(T_j\) overlap in arbitrary ways. Each survivor therefore has mean \(1/2\). The chosen colorings are legitimate pointwise adversarial inputs, which proves the bound.

* For seven seats, four removals and a goal of two, all four tables must be known to all three survivors. A single missing incidence forces an upper bound of \(3/2+3/8=15/8\).
* For ten seats, four removals and a goal of four, even perfect information gives at most \(3+4\cdot14/64<4\).
* For ten seats with three removals and a goal of four, all three tables must have at least three informed survivors and at least two must have four or more. Two tables with only three informed survivors would give \(7/2+2/8+29/128<4\).

## The seven-seat criterion is exact in this local model

Let \(Q_3\) have coordinates \(x,y,z\). Assign its four squares \(x=0,x=1,y=0,y=1\) to the four removed seats. On three positions, the six types of guesses are the three unordered pairs with either constant target. Each coloring satisfies at least one type by the pigeonhole principle. At each removed seat put four types, once each, on the four rows of its assigned square. Put one of the remaining types on each diagonal of the opposite square, twice per type.

Fix the colorings. Each survivor direction can orient its edges of the cube, predicting the sign at the chosen endpoint of each edge. The three survivors can compute a common orientation using all visible tables. If \(c(v)\) counts removed hits at \(v\), we need indegree at least \(2-c(v)\). For any subset \(U\) this is possible precisely when
\[
                     \sum_{v\in U}c(v)\ge e(U)-|U|,
\]
where \(e(U)\) counts internal cube edges. Indeed there are \(3|U|-e(U)\) edges meeting \(U\). Apply the marriage theorem to copies of the positive demands against their incident edges. Negative demands may be ignored by testing just the subset of positive demands. Orient the unused edges arbitrarily.

For \(|U|\le5\), \(e(U)\le |U|\) by inspection of the cube, or by bipartiteness through size four and complementation for size five. For six vertices only an adjacent omitted pair requires a hit. Some assigned square misses both omitted vertices, and the opposite-square diagonal of any repeated type cannot be contained in an edge, so that seat supplies a hit in \(U\). For seven vertices two hits are required. Two assigned squares miss the omitted vertex and both corresponding seats contribute. For all eight vertices every removed seat contributes. Thus two points are achieved.

This proves the exact local criterion. The construction does not specify how a player in the original game would know whether it is a survivor or which table it should use.

## Ten seats with the smallest possible numbers of informed survivors

For three removed tables and seven survivors the lower limits on their visibility counts are jointly attainable. Let the first three survivors see all tables \(A,B,C\), and let the fourth see \(B,C\). None of the last three needs any table. This meets the necessary counts \(3,4,4\). This construction assumes the two four-element sets are identical and contain the three-element one.

Pair the last two survivors for one point. Write \(x\) for the three-bit word at the first three survivors, interpreted as an integer from \(0\) to \(7\) with the first bit least significant. Put \(l=a_4+a_5\) modulo two, and write \(p(x)\) for its three-bit parity. Survivor five targets
\(l=1+p(x)\), using the visible fourth bit. This gives the known score \(r_l(x)=p(x)+l\) modulo two.

Use these removed tables. A code \(ijt\) requests the constant bit \(t\) on the two positions \(i,j\). The first row of each table uses \(x=0\). Continue in numerical order using \(x\) as the index for \(A\), and \(x+8l\) for \(B,C\).

~~~
A   121 021 011 010 010 011 120 020
B   350 011 130 251 141 341 051 011 231 240 020 121 031 040 150 451
C   020 231 051 240 031 040 141 251 011 350 150 121 130 451 011 341
~~~

Write \(A(x),B_l(x),C_l(x)\) for the hit indicators at the specified colorings, and use a set argument for sums. In layer zero let \(f(x)\) be the planned point of survivor four, so its planned point in layer one is \(1-f(x)\). The fourth survivor can implement any such \(f\) by predicting its bit from \(x,a_5\) and the two known tables. Its choice must be independent of the coloring of \(A\).

For each pair of colorings of \(B,C\), choose the first eight-bit \(f\) for which, writing \(f_0=f,\ f_1=1-f\), both layers satisfy
\[
                 f_l(U)+r_l(U)+B_l(U)+C_l(U)
                       +\min_{z_A} A(U)\ge e(U)
                       \qquad(U\subseteq Q_3).
\]
The finite assertion that such an \(f\) always exists is checked by the standalone Python file `run_small_verify.py`. It considers all \(64^2=4096\) pairs of colorings, all 256 subsets in both layers and all eight colorings for \(A\). Each test deletes any failing choices among the 256 possible functions \(f\). Between two and 256 functions remain in each case.

The first three survivors can now compute \(f\) and the actual layer. They orient that layer of \(Q_3\) to complete the three points still required after the fixed pair. The desired indegree at \(x\) is
\[
                 3-f_l(x)-r_l(x)-A(x)-B_l(x)-C_l(x).
\]
The displayed finite inequalities are exactly the incident-edge conditions for the marriage argument above. All three survivors can choose the same orientation using a fixed ordering. Each knows which endpoint to target on its own edge without knowing its bit.

In particular, for nested sets of informed survivors, the sorted counts \(t_1\le t_2\le t_3\) permit a four-point local guarantee exactly when \(t_1\ge3\) and \(t_2\ge4\). Larger sets can ignore information. These local protocols do not prove that the removal rules and the same announcements can be used consistently across all views in the countable game.
