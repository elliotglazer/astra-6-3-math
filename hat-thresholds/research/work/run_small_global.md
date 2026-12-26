# Query graphs at the upper endpoint

Here stacks are binary and indexed by \(\omega\). A lottery is a nonempty finite list of strategies, possibly with repetitions. The query graph of a seat has vertex set \(\omega\), with an edge for each unordered pair it requests in any possible view in any list entry. A specialized graph restricts the views to the given stacks at the fixed seats. One can also hold a stack fixed up to complementation by putting both choices into the lottery.

## Global statements

Suppose a lottery on \(m\ge5\) seats guarantees mean score \(m/2-1\). At most one query graph has finite chromatic number. This holds also after fixing any stacks up to complementation, as long as at least five seats remain.

More precisely, let \(i\) have a finite coloring of its query graph. Use binary masks that assign a bit to each of its colors. For every \(z\in 2^\omega\) and every two other seats \(a,b\), some stack obtained by adding a mask to \(z\) at seat \(i\) makes the specialized graphs of **all** seats outside \(\{i,a,b\}\) have infinite chromatic number.

There is a stronger conclusion at ten seats. If the first graph can be colored with at most seven colors, then for every \(z\) some one of its at most 128 masked stacks makes **all nine** remaining query graphs have infinite chromatic number simultaneously. The same assertion holds for all \(m\ge10\), with all \(m-1\) other seats in place of nine. Thus the strong conclusion applies to the required \(G(10)\ge4\) end of the hypothetical thresholds \(8,9,10\). It does not use the other endpoint.

## Proof by two free seats

For any fixed pair \(a,b\) distinct from \(i\), take a finite probability distribution on masks at \(i\) with fair pairwise independent coordinates. This makes \(i\) contribute exactly \(1/4\) on average, given any fixed values of the other stacks. Use rational probabilities throughout. Suppose each mask \(u\) in its support allows a choice \(j(u)\notin\{i,a,b\}\) with a finite-chromatic query graph after specializing \(i\) to \(z+u\).

Independently randomize each remaining seat \(s\notin\{i,a,b\}\) as follows. Take a common finite coloring of its query graphs from those specializations with \(j(u)=s\), by taking the product of their colorings. An empty family needs only one color. Starting at any stack \(w_s\), add an independent uniform bit per color. These masks are independent across seats and of \(u\), and include the zero mask. They are invariant under complement.

For each fixed mask \(u\), its designated seat \(j(u)\) contributes exactly \(1/4\). Each other randomized seat besides \(i,j(u)\) contributes at most \(1/2\). The combined average of the randomized seats is therefore at most
\[
                 \frac14+\frac14+\frac{m-4}{2}
                    =\frac m2-\frac32 .
\]
At free stacks \(x,y\) for \(a,b\), their respective average scores satisfy
\[
                     A_y(x)+B_x(y)\ge\frac12.
\]
These are finite averages of two-bit cylinder indicators in their own arguments with fixed means \(1/4\). The two-seat rigidity lemma in the supplied *Two-guess-runs* forces equality everywhere. For convenience, its short proof is recalled below.

Consequently every randomized seat not designated at a given mask must achieve its full \(1/2\) on that branch, for every choice of offsets \(w_s\) and the two free inputs. Choose a support mask \(u_0\), a seat \(s\notin\{i,a,b,j(u_0)\}\), and one original list entry. Such a seat exists since \(m\ge5\). Fix all other realized inputs on this branch at their zero masks, retaining \(u_0\) at \(i\). Choose \(w_s\) to have the wrong parity on the two requested positions for this view. The zero mask of \(s\) and its complement both fail, and this pair has positive probability. This contradicts equality.

In particular the full uniform mask family gives the assertion with two exceptions. If another graph were finite-chromatic in all views, choose \(a,b\) avoiding that seat to get a contradiction. Specializing other seats up to independent complementations preserves the hypothesis, since each deleted seat contributes at most \(1/2\).

To eliminate the exceptions at \(m\ge10\), suppose every one of the 128 masks at \(i\) admits some other finite-chromatic seat. Use one such seat as its label. Partition the \(m-1\) available labels into nine nonempty groups and color each mask by its group. The cube lemma below supplies a fair pairwise independent distribution missing two groups. Pick the free seats \(a,b\) from those two groups and use the chosen labels as \(j(u)\) on the support. This gives precisely the contradiction just proved. Unused color coordinates of the original seven-coloring are harmless.

## The two-seat lemma

Write \(P_x(y)=1/4-B_x(y)\), \(Q_y(x)=A_y(x)-1/4\), so \(P_x(y)\le Q_y(x)\). Both families are centered under fair product measure on their own arguments. For each possible \(Q\), the set of \(y\) on which it dominates all \(P_x(y)\) is closed. Select the first possible \(Q\) from a countable enumeration to obtain a jointly Borel \(Q'_y(x)\) still dominating the \(P\)'s. Now \(x\mapsto\int Q'_y(x)\,dy\) is continuous by bounded convergence, nonnegative and of integral zero by Fubini, hence identically zero. For each \(x\), equality \(P_x(y)=Q'_y(x)\) holds for almost every \(y\). Bounded convergence now makes \(x\mapsto P_x\) continuous in \(L^1\). Distinct possible \(P_x\)'s have a uniform positive separation, since all depend on boundedly many bits and their joint set of values is finite. Thus this map is locally constant even as a map into actual continuous functions. It follows that \(y\mapsto\int P_x(y)\,dx\) is continuous and vanishes almost everywhere by Fubini and the equality with \(Q'\). It vanishes everywhere, so the original inequality is an equality for every \(x,y\) by continuity in \(x\).

## A finite coloring lemma

**Lemma.** Every coloring of \(\{0,1\}^7\) with nine colors admits a rational probability supported on at most seven of the color classes whose seven bits are fair and pairwise independent.

Suppose otherwise, and call a set of words avoidable if some such probability gives the set mass zero, imposing no restriction on the number of colors in the support. No union of two different classes is avoidable.

Any two words at distance four have different colors. Indeed take the eight words given by the seven nonzero linear forms on a uniform three-bit vector. They form a fair pairwise independent sample. By permuting coordinates and translating, these eight words can include any specified pair at distance four. A repeated color among them would leave at most seven colors.

### The two layers

Identify each parity layer with \(F=\mathbb F_2^7/\langle\mathbf1\rangle\), since each antipodal pair contains one word of each parity. Write \(g_1,\dots,g_7\) for the images of the unit vectors. Folded distance is ordinary Hamming distance minimized over the two representatives. Thus the same-color points in either layer have pairwise folded distances at most two. Indeed folded distance three in a fixed parity layer is ordinary distance four.

Every such set is contained in a ball \(B(c)=\{c,c+g_1,\ldots,c+g_7\}\) or is a translate of one of the two four-point sets
\[
 \{0,g_1,g_2,g_1+g_2\},\qquad
 \{0,g_1+g_2,g_1+g_3,g_2+g_3\},
\]
up to a permutation of the generators. To see this translate a member to zero. The remaining points are singletons or pairs of generators. All pairs must meet each other, and every singleton must belong to every pair, by the distance bound. The pairs therefore form a star or a triangle. A star with two or more edges fits in the ball centered at its common generator. One pair with both possible singletons gives the first exceptional set. A full triangle gives the second. Smaller cases fit in balls.

Call a class ordinary in a layer if it is contained in a ball there, with any one containing center chosen. There is at most one nonordinary class per layer. Otherwise two sets of size four and seven sets of size eight must exactly fill the layer, so the seven balls are disjoint. Their even representatives as centers have pairwise Hamming distance four. Convert bits to signs and prepend a \(+1\) column. The resulting seven rows of length eight are orthogonal. Their one-dimensional orthogonal complement is spanned by an eighth sign row, since the orthogonal projection onto the complement has each diagonal entry \(1/8\). Choose its first sign positive. Its remaining bits have distance four from all seven even words, hence even parity. The corresponding eighth ball completes the packing. Both exceptional sets would be contained in it, a contradiction.

### The finite checks used below

For one or two balls in each layer, the following assertions concern unions of the indicated subsets of the 128 words.

1. One even ball together with any two odd balls is avoidable.
2. Suppose two even balls have centers \(c,c'\) of folded distance three and two odd balls have centers \(d,d'\). If the union of all four balls is unavoidable, then
\[
 c+c'=d+d',\qquad \min\{\operatorname{dist}(c,d),\operatorname{dist}(c,d')\}\le1.
\]
3. Two balls of center distance two in both layers, using exactly the same pair of centers in each, are avoidable.
4. Take one ball centered at zero in each layer. Add either exceptional set or any translate and permutation of it in the even layer. Add an arbitrary ball or an arbitrary translated and permuted exceptional set in the odd layer. The entire union is avoidable.

These are finite rational certificates, detailed at the end. Translating by an even representative acts by the same translation on both folded layers. Complementation interchanges the layers. Both operations preserve pairwise independent fair distributions.

### Forcing common centers

There are \(n\in\{7,8,9\}\) classes ordinary in both layers, with centers \(c_j,d_j\) in the even and odd layers. The first check implies these centers are distinct in each layer. In a suitable layer, which we call even, their balls have total redundancy
\[
           R=8n-\left|\bigcup_j B(c_j)\right|
\]
at most eight if \(n=9\) and at most four otherwise. Indeed for \(n=8\) take a layer with an exceptional class. For \(n=7\) the two omitted classes cover at most twelve points in either layer.

Two distinct balls have intersection two when their centers are at distance one or two, and are disjoint otherwise. The number of centers close to a fixed center is at most \(R/2\), by counting extra coverage on that center's ball. Join centers whose distance is three. This graph has minimum degree at least four in each of the three cases. It is connected, since each component would require at least five vertices.

The second check shows that \(\delta=c_j+d_j\) is constant along the edges and hence everywhere on this graph. If \(\delta\) has distance at least two from zero, the same check places all the neighbors of any given \(c_j\) inside \(B(c_j+\delta)\). But four distinct centers in one ball give redundancy at least nine. Translate that ball's center to zero. All four smaller balls contain zero, and the six pairs have six distinct additional common points, namely the pairwise sums of their centers. This contradicts \(R\le8\).

Thus \(\delta=0\) or \(\delta=g_k\) for some \(k\). In the latter case apply the invertible transformation of seven bits
\[
                a'_k=a_k,\qquad a'_j=a_j+a_k\quad(j\ne k).
\]
It preserves pairwise independence and fairness, since the expectation of each nontrivial sign or pair product after transformation is the expectation of such a sign or pair product before it. It also preserves parity. On \(F\) let \(\lambda_k(c)\) denote bit \(k\) of the even representative, and put \(L(c)=c+\lambda_k(c)g_k\). The map acts on the even layer as \(L\) and on the odd layer as \(L+g_k\). Since \(L(B(0))=B(g_k)\) and \(L(g_k)=g_k\), the centers in the two layers now agree. It sends balls to balls in each layer so preserves the ordinary classes. It also preserves the distance-four relation within either layer, as is immediate for a difference of weight four.

With aligned centers, any exceptional class together with an ordinary class would be avoidable by the fourth check. Translate the ordinary center to zero and interchange layers if necessary. Hence all nine classes are ordinary in both layers. Their nine distinct centers must avoid distance two by the third check.

Finally in the graph on \(F\) joining pairs of points of distance two, the degree is 21 and the least eigenvalue is \(-3\). Indeed the characters are indexed by even-weight subsets of the seven generators. For an index of size \(r\), the adjacency eigenvalue is \(((7-2r)^2-7)/2\). For the indicator of an independent set of size \(s\), subtracting its mean and applying the least eigenvalue gives
\[
                 0\ge 21s^2/64-3(s-s^2/64),
\]
whence \(s\le8\). This contradicts the nine centers and proves the lemma.

### Integer certificate and coverage of the cases

The two files `run_small_cover_check.py` and `run_small_cover_witnesses.json` suffice to verify the finite checks using standard Python. The latter lists 28 rational distributions as integer multiplicities. The checker tests the seven single-coordinate and 21 two-coordinate sign sums of each by exact integer arithmetic. Vanishing of those sums is equivalent to fair pairwise independence. For each required forbidden set it checks that some certified distribution has disjoint support.

To encode \(F\), choose the representative with seventh bit zero and store its first six bits as an integer. The seven generators are \(1,2,4,8,16,32,63\). An index below 64 denotes the even representative of this folded point. Adding 64 denotes its odd representative.

For checks 1 and 2 translate one even center to zero and send the other to zero or to \(g_1+g_2+g_3\), respectively. Try all unordered pairs of odd centers allowing repetitions, modulo permutations within the two blocks of generators preserving the displayed even center. In check 2 skip only the alternatives allowed by its conclusion. Check 3 needs only the pair \(0,g_1+g_2\). Together these give 119 tests.

For check 4, an exceptional square uses a translate of the span of the first two generators. Its translate may be represented on the other five generators, using at most two by complementing and toggling the first two. Thus its possible weights there are \(0,1,2\). For the other exceptional shape the span consists of even subsets of the first three generators. Complement if necessary to make the translation even on the first three, then clear them. This leaves weights \(0,1,2,3,4\) on the other four generators. For each of these eight representatives, the checker tries every odd ball and all 896 odd exceptional sets up to the permutations within the three blocks of the original generators, the offset and the rest. This gives 785 further tests.

## Removing the chromatic cutoff for larger teams

For \(m\ge66\) the strong conclusion holds for **every** finite chromatic number at the first seat. This version does not require finite case checks.

Indeed, let \(q\) be the number of colors used for its query graph and suppose that each of the \(2^q\) masks admits a choice \(j(u)\) of a finite-chromatic seat among the other \(m-1\) players. Under the uniform distribution, the two least frequent labels together occupy a set \(S\) of measure at most \(2/(m-1)\le2/65\). A rational fair pairwise independent distribution exists on the complement of \(S\), as shown next. Those two labels can again serve as the two free seats.

In sign coordinates on any binary cube, let \(V(x)\) have as its coordinates all single signs and all products of two distinct signs. The desired distribution exists if zero lies in the convex hull of \(V(x)\) outside \(S\). The finite linear system has rational coefficients, so a feasible solution can be chosen rational by choosing one of minimal support and using affine independence. Otherwise strict separation gives a nonzero centered multilinear polynomial \(f\) of degree at most two which is strictly negative outside \(S\). Normalize its variance to one under uniform signs.

Then \(\mathbb E f^4\le15\). To prove this, homogenize the linear terms by multiplying them by one extra independent sign. This does not change the distribution, by simultaneous reversal of all the original signs. Now replace all signs one at a time by independent standard Gaussians. Conditional on all other variables the current expression is \(a+bX\), and its fourth moment increases by \(2b^4\) at each replacement while the second moment stays unchanged. The final centered Gaussian quadratic can be written \(\sum_i \lambda_i(Z_i^2-1)\) by orthogonal diagonalization. Here \(2\sum_i\lambda_i^2=1\), and independence gives fourth moment \(3+48\sum_i\lambda_i^4\le15\) by the standard normal moments.

Put \(a=\mathbb E f_+^2\) and \(r=\mathbb E f_+=\mathbb E f_-\). Hölder's inequality separately on the positive and negative parts and Cauchy–Schwarz give
\[
 15r^2\ge a^3+(1-a)^3,\qquad
 r^2\le a\Pr(f>0).
\]
Consequently
\[
 \Pr(f>0)\ge\frac{3a+1/a-3}{15}
       \ge\frac{2\sqrt3-3}{15}>\frac2{65},
\]
contradicting the bound on \(S\).

The same proof yields a quantitative statement for every \(m\ge5\). Fix \(i\) and any two free seats. At least a fraction \((2\sqrt3-3)/15\) of the uniform masks at \(i\) make every other specialized graph outside these three seats infinite-chromatic. Indeed, the complement of that set cannot support a pairwise independent distribution by the two-free-seat proof. This holds on every translate by a starting stack \(z\).

## Four free seats and the exceptional stack set

One can go down to four free seats with an explicit exceptional set. Begin with the same optimal lottery on \(m\ge5\) seats, fix all but five stacks arbitrarily up to complementation, and choose one of those five seats \(i\). Write \(G_i\) for its query graph at this stage. At \(i\) take **all** requests \((u,v,c,d)\) that can occur as the remaining four stacks vary, including every orientation of the already fixed stacks and every lottery entry. Put
\[
       E_i=\{z\in2^\omega:\ z(u)+z(v)=c+d\pmod2
                         \text{ for every such request}\}.
\]

After fixing seat \(i\) up to complementation at any \(z\notin E_i\), at most one of the four remaining query graphs has finite chromatic number. In fact, if two graphs have finite chromatic number, every one of the \(m-4\) fixed seats must satisfy **all** its corresponding parity equations. Also the original lottery has mean score exactly \(m/2-1\) at every deal of these four free seats and every orientation of the fixed ones.

To prove this, independently give the two finite-chromatic seats uniform color masks on arbitrary offsets. They each contribute \(1/4\). The remaining two free seats give at least \(1/2\) together since all the fixed seats contribute at most \(1/2\) each. As before, rigidity forces equality at every pair of free arguments. This forces the upper bound for each fixed seat to be attained on every orientation pair and every lottery entry. Since the offsets at the masked seats are arbitrary and the zero masks have positive mass, this applies at every possible view. Each fixed seat therefore gets its parity right. Likewise an average of finitely many scores each at least \(m/2-1\) equals that lower bound only if every score does.

The set \(E_i\) is closed and is either empty or an affine subspace over \(\mathbb F_2\). Its fair product measure is at most \(2^{-r}\) for every forest of \(r\) edges in \(G_i\), by choosing a root per component and then reading the forced bits along the forest. In particular it has measure at most \(1/2\). If \(G_i\) has infinitely many edges it contains arbitrarily large finite forests, so \(E_i\) is null and nowhere dense. This holds for at least four of the five possible choices of \(i\). The exceptional set itself is measurable regardless of how the strategies select their requests.

## The seven-color support conclusion is sharp

In the cube lemma one cannot replace seven supported color classes by six. Use as centers the eight words obtained by the seven nonzero linear forms on a three-bit vector. Their folded distances are three, so the eight balls partition the 64 folded points. Give both representatives the color of their ball, and split one color into two to get nine nonempty classes.

Every fair pairwise independent distribution must meet at least seven of the original eight balls. Indeed translate any two centers to zero and to a three-element set \(D\), and let \(J\) be the remaining four coordinates. Up to complementation, a word constant on \(J\) is at folded distance at most one from a center, since the nearer of the two choices on \(D\) differs in at most one place. Thus outside the two balls the sign sum \(T\) on \(J\) has absolute value at most two. Pairwise independence gives \(\mathbb E T^2=4\), forcing \(|T|=2\) everywhere on a support avoiding both balls. Now a word constant on \(D\) would differ from a center in at most one position of \(J\), after possibly complementing the word. Hence the sign sum on \(D\) has absolute value one throughout this support, contradicting its second moment three. This proves sharpness.
