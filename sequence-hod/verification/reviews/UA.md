# UA. Stage elementarity and the lower bound for the diagram

## Verdict and scope

I read Lower.tex in full and checked the transfer through the finite test family, the interval argument, the tail measure and the application of the forced-measure construction. I wrote ChA, which supplies part of the positive construction of a presentation. The lower bound starts directly with the rank sentence. It does not require that construction.

**I find ChLow:main valid in ZF with dependent choice using the stage coding specified in ChLow:stages.** The finite list in L:formula can implement that coding. I recommend making the form of its history and finite set operations explicit there. No additional elementarity scheme is needed. I use D:parameter and D:choice as established results and check their applications here. The conclusion is a transitive set model of ZFC with unboundedly many measurables. It makes no assertion of measurability of the constructed height in the ambient universe.

The following SHA-256 digests identify the texts used.

| File | SHA-256 |
| --- | --- |
| ChEnd.tex | 464fa39f9c220af72c314b66152f76c0110bbb0ab55144429e367d56e37f4898 |
| ChStart.tex | 5e443bf3d34c9cb5daa676d274c984472a5bc9086bd78f837236045271dfbe97 |
| Chang.tex | 92c8648522454e3282ccde757e6d9f811a9b66efa9fb32d0de2ffb42036283f9 |
| D.tex | 90ed77758aee39b212983fa7ba18b24b191bacff9437a8bb286107c524737b3a |
| Diagram.tex | 69894341aff1da5888eec60897873040489f8497f69162091cb6222ffff2f936 |
| Intro.tex | 914b5226079bfc3e4bcfbb109879e48fba9b8f3a21613f103da193127db3e8b9 |
| Lower.tex | d17761840418686512081807e72e2a17c5174efbbf10d5ed29850064825adb73 |

## The passage to the transitive class

In Lower, lines 16–36, the first use of L:guard is for an ambient full rank. The guard makes its height $\eta$ limit and identifies $\omega$. For each nonzero ordinal at most the candidate $\Omega$ all functions on $\omega$ into it have rank below $\eta$, by the bound on graph codes. Thus $\Omega$ is the true $\omega_1$. The same bound, using $\max(\Omega,\operatorname{rank}(p))$ plus finitely many steps, gives the small lists, names, comparison data and functions on $\omega$ into the set $M$ of the tuple $p$. The remaining tests are literal relativizations to the same $M$. Hence $U$ sees $P_0(p)$. The argument also works when $\eta$ has countable cofinality, since each test here ranges over data with a fixed bound.

I checked the choice requirements in L:compress, L:bounded and L:closure. Countable choice suffices to enumerate a countable union of countable ranges. Closing this wellordered set adds at most one point at each cut. Each successor position in a constituent list still has successor position in the joint enumeration, since its value cannot be approached by a countable increasing sequence. The joint list therefore has the required small preimages. If a set quotient has a nonempty subset with no minimal member, dependent choice gives a descent there, and countable choice supplies representatives. Joint compression would give a descent in the transitive $M$. The predecessor replacement using clause 4 and the compatible set collapses then work by ZF recursion.

For a sequence of members of the collapsed class $N$, first use Collection in $U$ to obtain a set of available names and then countable choice to select the sequence of names. The map from $M$ formed using the common compression preserves the function and entry tests of $\Phi$. Clause 1 supplies the sequence of the small values in $M$, so the original sequence belongs to $N$. The distinguished increasing sequence of ordinals is unbounded by its set restrictions. Hence $N$ is transitive with all ordinals and ordinal streams. K:stages, lines 41–65 of Chang, obtains reflection for each fixed finite family using bounds on least witness stages, without making simultaneous choices of the witnesses. This suffices for the inner model $C\models\mathrm{ZF}$. For $C\subseteq N$ one needs the stage assertion in the finite family, checked next.

## Exact coding for the finite language

I use the following explicit reading of Diagram, lines 124–165, as in Lower, lines 60–72. Write the stage sentence in the form

$$
   \forall \xi\ \bigl(\operatorname{Ord}(\xi)\ \rightarrow\
                  \exists H\,\operatorname{Hist}(\xi,H)\bigr).
$$

Use a graph on $\xi+1$, recording the stage and satisfaction table at every $\alpha\le\xi$, including the last. Stream spaces may be further fields or required by the successor clauses. The expanded formula $\operatorname{Hist}(\xi,H)$ must occur as a subformula with these variables free. This ensures that the image of this particular history is itself a history. If satisfaction tables were only recorded for stages with a successor present, taking a history through $\xi+1$ would also supply the needed table at $\xi$.

Use the exact forms of Pairing and Union, with matrices

$$
 \begin{aligned}
 &\forall u\ (u\in z\leftrightarrow (u=x\lor u=y)),\\
 &\forall u\ (u\in z\leftrightarrow\exists t\in x\ (u\in t)).
 \end{aligned}
$$

Include the corresponding universally closed existence axioms as in L:formula. Subformula closure then gives preservation of each output. Transitivity ensures these outputs are genuine. With the empty set this covers Kuratowski pairs and finite sets by adjoining singletons. In particular all finite assignment graphs are available and their images are the graphs on the same finite indices with the entries mapped. A weak containment reading of Pairing or Union alone would not justify that argument. Equivalent nested pair coding of finite tuples is possible.

The history requirements give the genuine stages by induction. The stream space at $\alpha$ contains exactly the ambient streams into $\alpha$ by the closure already proved. The transitive base is read by finite membership paths. For each formula code and each finite assignment all syntactic operations and the truth clauses are correct. Induct on syntax, using the same set of potential witnesses at the existential step. At the empty domain use the recursive clauses directly, giving no witness to an existential and the empty definable subset.

The existential clause for the output subset in Diagram, lines 143–155, is important. A rule checking only the supplied subsets could omit definable ones if Separation in $N$ were unavailable. Here the existence test and the converse give equality of the next stage with the required union. At limits all smaller ordinals occur and the union is correct. Consequently every $C_\xi$ belongs to $N$ and $C\subseteq N$.

Now let $e$ have the properties in Lower, lines 43–52. At a limit index $\delta$ of uncountable cofinality a countable cofinal sequence in $e(\delta)$ would give one in $\delta$. For each entry $u$ take the least $\beta<\delta$ with $e(\beta)>u$. Continuity and the successor requirement therefore preserve lists. All joint patterns are preserved by strict increase. Equality makes the resulting map $j_e$ well defined on $N$, and L:collapse gives preservation and reflection for every test in $\Phi$. In particular zero, the natural numbers and $\omega$ are fixed. Jointly compressing a name for $\alpha<h_a$, the image name and the name for $h_a$ verifies clause 4 when $e$ fixes the initial segment through $a$. No new entry can enter that segment.

For a history $H$ through $\xi$ in $N$ we now have $\operatorname{Hist}(j_e(\xi),j_e(H))$. Membership of the ordered pair for the terminal entry in the graph gives

$$
 j_e(H)(j_e(\xi))=\langle j_e(C_\xi),j_e(S_\xi)\rangle
                   =\langle C_{j_e(\xi)},S_{j_e(\xi)}\rangle
$$

in the two-field coding. Only the indicated entries are needed in the longer coding. For a code $k$ and assignment $a$,

$$
 \langle k,a\rangle\in S_\xi
 \quad\Longleftrightarrow\quad
 \langle k,j_e(a)\rangle\in S_{j_e(\xi)}.
$$

This uses the atomic membership test in both directions. It proves full elementarity between these set stages, including formulas outside $\Phi$. The argument needs no truth predicate for $N$ or $C$. The explicit coding above specifies the choices already allowed by L:formula. The only syntax needed for this use is a transported history test, recoverable satisfaction data and preservation of the finite codes.

## Moving the intervals and stabilizing definitions

The maps in ChLow:finite may be defined in $U$ with the given sequence and bit set as parameters. For $i$ in the shifted range of $e_n$, nondecreasing order types allow the entire block to fit at the same offsets in the next one. Boundary jumps occur at successors. At the supremum the images are cofinal again. These checks also work for $g_s$, whose target block numbers lie in $\{2i,2i+1\}$.

For $n\notin s$ the pair $g_s,g_{s\cup\{n\}}$ has identical copies at all blocks except $n$. At $n$ the first copy precedes the second. Even the later copy of one block precedes the earlier copy of the next. The same holds of $e_{n+1},e_n$, since block $n+1$ goes to $n+2$ in both maps. Values outside the union are fixed. Thus the two joint patterns agree even for a name using infinitely many blocks and their supremum. The sign at bit $n$ is independent of other bits. If infinitely many signs are strict, initialize those bits to the larger side and flip them in increasing order. This produces a descending sequence of actual ordinals by set recursion in $U$. The values at each step are uniformly given by the bounded collapses. Thus the ordinal images stabilize.

The function and entry tests give $j_n(z)$ by deletion of entry $n$. In particular $j_i$ moves $z(i)$, so $z(i)>\omega$ since the natural numbers and $\omega$ are fixed. Take a stage containing $z,\omega,\lambda,r$ and $\lambda^\omega$. The target stage is at least as high since $j_n$ is increasing on the ordinals. Supremum can be tested by the bound on values and their cofinality, which are absolute here. Thus $j_n(\lambda)=\lambda$. The test for membership in the tail class quantifies over functions on $\omega$ into $\lambda$, all of which are present in both stages. Every deletion stream agrees eventually with every other deletion stream. It follows that all the $j_n(r)$ agree. This proof does not assert $j_n(r)=r$.

For Lower, lines 141–148, a uniform reading of the definition of $x\in B_r$ is useful. Use D:parameter, lines 70–87, to code its definition by a rank, formula number and finite list of ordinal parameters with the fixed object $r$. One fixed formula over $C$ decodes these data by set satisfaction. Reflect that formula and uniqueness to a stage $C_\xi$ containing the data and $x$. The target stage index and the finitely many ordinal entries stabilize. The same holds for the finite tuple code by the finite set calculation above. Together with the common image of $r$, stage elementarity now gives a common unique value for $j_n(x)$ for all sufficiently large $n$. This version avoids quantifying over truth for an arbitrary formula in the class $C$.

## The measure and the transitive model

For $f:\lambda\to\alpha$ in $B_r$ with $\alpha<\lambda$, choose $m$ with $\alpha<z(m)$. Once $n>m$ both maps fix each output of $f$ by clause 4 at $a_m$. The map $j_n$ sends $z(n)$ to $z(n+1)$, whereas $j_{n+2}$ fixes $z(n+1)$. Once the two image functions agree, evaluating them at this common argument gives $f(z(n))=f(z(n+1))$. The graph test uses a stage containing the function and its domain, and ordered pairs are preserved. Thus no injection into a smaller ordinal belongs to $B_r$, and $\lambda$ is an uncountable cardinal there.

The measure can be defined in $C$ from $r$ and $\lambda$ by testing the tail with any $y\in r$. The answer is independent of $y$, and the membership requirement on $X$ is $X\in\mathcal P^{B_r}(\lambda)$. Hence the resulting set is hereditarily ordinal definable with the fixed parameter $r$. This works even though $z$ and $r$ need not belong to $B_r$. Characteristic functions give the ultrafilter decision. For a family of length $\delta<\lambda$ in $B_r$ use the least omission function with default $\delta$. Its codomain $\delta+1$ is below the limit $\lambda$. Any eventual nondefault value contradicts tail membership for that particular index. This proves completeness, and singletons are excluded by strict increase.

D:parameter applies in $C\models\mathrm{ZF}$ with empty original parameter tuple and the set $r$. It gives $B_r=B[G]$ for $B=\mathrm{HOD}^C$. The forcing truth lemma supplies a condition for measurability of $\lambda$, which is the definition of $\lambda\in T^B$ in D, lines 37–39. Choosing the initial successor arbitrarily high proves unboundedness in the one fixed $B$, since it contains all ordinals. D:choice with the empty real gives a definable inner model $D$ of ZFC with unboundedly many measurables.

For the new sequence in Lower, lines 190–203, after choosing the next measurable in $D$ one may take the next successor index above the sum of the current index and the preceding interval length, high enough to exceed the chosen measurable in the $h$-sequence. Least choices and definability suffice in $U$. This makes the new $\lambda$ a limit of measurables of $D$. It is inaccessible in the corresponding $B_r$, and any failure of cardinality, regularity or strong limit in the choice model $D$ would be witnessed there too by the relevant function. Its external countable cofinality presents no obstruction to this internal argument.

In $D$ the usual ZFC theorem for inaccessible ranks gives set satisfaction of the recursive ZFC axioms in $V_\lambda^D$. This is a single statement about set satisfaction, so a fixed finite proof in ZFC can be relativized to $D$. The measures below $\lambda$ in $D$ and their tests belong to that rank. The transitive set and its satisfaction calculation are absolute to $U$. Thus ChLow:main gives the announced consistency consequence for $E_3(\sigma_{\rm diag})$ in Intro, lines 112–146. For the closing remark on $\sigma_{\rm str}$ only the guarded nested rank and set satisfaction argument of Chang, lines 514–544, is needed. The analogous argument in an ambient full rank gives the required transitive model, since strong cardinals there are measurable. The lower bound does not by itself determine the strength of the positive hypotheses of ChStart:main or ChEnd.
