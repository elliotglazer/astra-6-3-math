# Supplementary result. Elementary rank segments from the diagram

This note strengthens the set-model conclusion of §36 of [the manuscript](../manuscript/sequence-hod.pdf). We use the same choice model and the same shifts as in ChLow:main. Their compositions determine which ordinals can be fixed below the height of the set model.

## ChUS:main. Statement

Assume in the surrounding universe $U$ that
$$
                \mathsf{ZF}+\mathsf{DC}+R_{\sigma_{\rm diag}}
$$
holds. There is a transitive set $W$ satisfying $\mathsf{ZFC}+\mathsf{CM}$ and a strictly increasing sequence $(c_n:n<\omega)$ cofinal in its ordinal height $\lambda$ such that each $c_n$ is strongly inaccessible in $W$ and
$$
      (V_{c_n}^W,\in)\prec(W,\in)
                          \quad(n<\omega).
$$
In fact $W$ satisfies that unboundedly many of its cardinals are ineffable limits of measurable cardinals. The list property expressing ineffability is given and proved in ChUS:lists below.

The sequence, elementary inclusions and set satisfaction assertions here are in $U$. In particular the cofinal sequence is external to $W$. The elementary inclusions hold for every formula code and all finite parameter tuples from the smaller set.

## 1. The model and the shifts

Use the fixed diagram $p$ and the class $N$ of its collapsed values obtained at the start of §36, with $C=C^U\subseteq N$. The formulas of L:formula include the test of a history with its two arguments free and the matrix for exact pairing. The histories give actual construction stages $C_\xi$ with their satisfaction tables. In particular ChLow:stages gives, for each allowed reindexing $e$,
$$
             j_e(C_\xi)=C_{j_e(\xi)},\qquad
             j_e\restriction C_\xi:C_\xi\longrightarrow C_{j_e(\xi)}
                  \ \text{elementary}.
$$
The first equality concerns the value of the map on the set $C_\xi$. There is no assertion of surjectivity on its elements.

We recall the choices in ChLow:main to specify the parameters of the resulting model. Put $B=\operatorname{HOD}^C$. By ChLow:measure, $T^B$ is unbounded, where $T^B$ is the class of ordinals that some condition of a set forcing in $B$ forces to be measurable. Apply D:choice in $B$ with the empty real and the default first cardinal. Denote the resulting inner model by $D$. It satisfies $\mathsf{ZFC}+\mathsf{CM}$, where $\mathsf{CM}$ asserts unboundedly many measurables. There is a **fixed parameter-free formula** defining $D$ over $C$. Indeed $B$ has its rank-code definition over $C$, and we relativize to $B$ the uniform definition of D:choice with the indicated canonical inputs. The test for $T^B$ uses the forcing relation for one fixed assertion.

As in §36, let $h_a$ be the ordinal given by the distinguished name with list $(0,a)$ for a nonzero successor $a$. These ordinals are strictly increasing and unbounded by L:code, clause 3. Choose increasing successor indices $(a_i:i<\omega)$ with nondecreasing interval lengths and a $D$-measurable strictly between $h_{a_i}$ and $h_{a_{i+1}}$ at each step. Indeed, start with $a_0=1$. Given $a_i$, take the least $D$-measurable above $h_{a_i}$ and the least successor $a_{i+1}>a_i$ whose distinguished ordinal exceeds it and whose interval length is at least the preceding length, when there is one. The length requirement is met once the endpoint exceeds $a_i$ plus that length. Set
$$
     I_i=[a_i,a_{i+1}),\qquad z(i)=h_{a_i},\qquad
     \lambda=\sup_{i<\omega} z(i),\qquad W=V_\lambda^D .
$$
ChLow:measure applied to this sequence makes $\lambda$ measurable in $\operatorname{HOD}^C(r)$ with $r$ the set of streams in $\lambda^\omega$ eventually equal to $z$. Inaccessibility descends to $D$ as in ChLow:main. Indeed $D\subseteq B\subseteq\operatorname{HOD}^C(r)$, so any short cofinal map in $D$ or injection there from $\lambda$ into the power set of a smaller ordinal would persist in the larger model. Thus $W$ is the transitive set model of $\mathsf{ZFC}+\mathsf{CM}$ constructed there. In particular $W\in D\subseteq C$ and $W$ has height $\lambda$.

Let $e_n$ send each $I_i$ with $i\ge n$ to the initial part of $I_{i+1}$ by preserving offsets, and fix everything else. These are the reindexings of ChLow:finite. Put $j_n=j_{e_n}$. The relation $y=j_n(x)$ on $N$ is definable in $U$ uniformly in $n$ from $p$ and the sequence of indices. Take a name for $x$, apply $e_n$ to its list and evaluate the changed name. L:bounded computes each value by a set collapse and pattern invariance gives independence of the name. Thus restrictions to sets and sequences of such restrictions are available by Replacement, without a choice of names over a proper class.

## 2. ChUS:stage. One reflecting stage fixed by all the shifts

For any strictly increasing ordinal stream $s$ of $U$ we have
$$
             j_n(\sup_i s(i))=\sup_i j_n(s(i)).
$$
Indeed, $s\in C$. Take a stage containing $s$, $\omega$ and its supremum. In this transitive stage the supremum is characterized by the strict upper bound and cofinality tests on the entries. ChLow:stages carries these tests to the target stage. The function and entry tests of L:formula and fixation of the naturals give $j_n(s)(i)=j_n(s(i))$, proving the equality. Applied to $z$, this gives $j_n(\lambda)=\lambda$, since
$$
 j_n(z(i))=
 \begin{cases}
     z(i) & i<n,\\
     z(i+1) & i\ge n .
 \end{cases}
$$

Let $S$ be the satisfaction table of $(W,\in)$ using the finite tuple convention of L:formula. It belongs to $C$ by set satisfaction and is correct there by transitivity. Over $C$ there is one formula $\chi(\gamma,X,Y)$ specifying that $X$ consists of exactly the elements of $V_\gamma$ satisfying the fixed definition of $D$, and $Y$ is the satisfaction table of $(X,\in)$. Since $D$ is transitive with all ordinals, $V_\lambda^C\cap D=V_\lambda^D$. Hence over $C$ the unique pair satisfying $\chi(\lambda,X,Y)$ is $(W,S)$.

Use a fixed finite list consisting of this formula, its existence and uniqueness assertion and their subformulas in Boolean and existential syntax. We refine the reflection argument of K:stages. Start at $\xi_0$ with $\lambda,W,S\in C_{\xi_0}$. Given $\xi_i$, take $\xi_{i+1}>\xi_i$ strictly above
$$
                       \sup_{n<\omega} j_n(\xi_i)
$$
and high enough to include witnesses for all existential tests on the list that are true in $C$ on tuples from $C_{\xi_i}$. The displayed bound is a set ordinal by uniformity of the shifts. For the witness bound, use the fixed relativizations to the definable class $C$ and collect the least stages containing witnesses whenever they exist. This bounds a set of ordinals without selecting witnesses. Taking least eligible heights gives a recursion in $U$.

At $\eta=\sup_i\xi_i$, the stage $C_\eta$ reflects the whole finite list. Every finite parameter tuple there occurs at one of the chosen stages, so a true existential test in $C$ has a witness at the next stage. Induction through the list gives agreement in both directions. For every $n$, continuity on the stream $(\xi_i)$ gives $j_n(\eta)\le\eta$. The opposite inequality holds since $j_n$ is strictly increasing on ordinals. Consequently ChLow:stages gives elementary maps $C_\eta\to C_\eta$ for all $j_n$. Uniqueness in this one stage, together with fixation of $\lambda$, gives
$$
                         j_n(W)=W,\qquad j_n(S)=S .
$$

In particular
$$
                    k_n=j_n\restriction W:W\longrightarrow W
$$
is an elementary embedding in $U$. To see the simultaneous assertion for all formula codes, test whether the ordered pair of a formula number and an assignment belongs to $S$. These pairs are available in $N$ for every assignment, including when the instance is false. The number and the empty terminator are fixed, the finite nested pairs are carried to the corresponding pairs of images, and membership in $S$ is preserved and reflected by the atomic tests. This uses only the one fixed definition of a **set** satisfaction table in the reflection argument. We have not used a uniform truth predicate for $C$, $D$ or $N$.

## 3. ChUS:critical. Fixed ordinals of an individual shift

The range of $e_n$ misses $I_n$. The maps $e_{n+1}$ and $e_n$ differ only there, so
$$
                e_{n+1}\circ e_n=e_n\circ e_n .
$$
Composition acts on each represented value by composition on the list of a single name. Restricting the identity to $W$ therefore gives
$$
                k_{n+1}\circ k_n=k_n\circ k_n .
$$

Let $c_n$ be the least ordinal in $W$ moved by $k_n$. It exists since $k_n(z(n))=z(n+1)$. By clause 4 of L:code as applied in §36, $k_{n+1}$ fixes all ordinals below $z(n)$, because $e_{n+1}$ fixes the indices through $a_n$. It fixes $z(n)$ itself by its displayed name. Thus
$$
                 c_n\le z(n)<c_{n+1}.
$$
This proves strict increase and cofinality of the critical points in $\lambda$. We also get
$$
    k_{n+1}(k_n(c_n))=k_n(k_n(c_n))>k_n(c_n),
$$
where the inequality follows from $k_n(c_n)>c_n$ and strict increase. It follows that $k_n(c_n)\ge c_{n+1}>z(n)$.

For a fixed $n$, iterating this one map gives
$$
                   k_n^{m+1}(c_n)>z(n+m)\qquad(m<\omega).
$$
Here $k_n^m$ means $m$-fold composition, and the induction uses $k_n(z(i))=z(i+1)$ at every $i\ge n$. Hence the orbit of $c_n$ under $k_n$ is cofinal in $\lambda$. If an ordinal $\alpha$ with $c_n\le\alpha<\lambda$ were fixed, strict increase would bound the entire orbit by $\alpha$. This proves the precise fixed point calculation
$$
               \{\alpha<\lambda:k_n(\alpha)=\alpha\}=c_n .
$$
The composition identity is what excludes additional fixed ordinals between the critical point and the first moved distinguished value.

## 4. ChUS:segments. Inaccessibility and full elementarity

Fix $n$ and abbreviate $k=k_n$ and $c=c_n$. The cardinal calculations below are in $W$, with the map used externally. The critical point exceeds $\omega$ since $k$ fixes the naturals and $\omega$. It is a limit ordinal because the successor of any fixed ordinal is fixed. If $f:\delta\to c$ in $W$ were cofinal for some $\delta<c$, then $k(f)$ would be cofinal in $k(c)$. But its domain is $\delta$ and for each $i<\delta$,
$$
                      k(f)(i)=k(f(i))=f(i)<c .
$$
This also rules out a surjection onto $c$ from any smaller ordinal. Thus $c$ is a regular uncountable cardinal in $W$.

For $\beta<c$ the map carries $\mathcal P^W(\beta)$ to itself and fixes each member, by testing membership at each ordinal below $\beta$. If $W$ saw this power set as having size at least $c$, Choice there would give a surjection onto $c$. Its image under $k$ has the same domain and values and is required to map onto $k(c)>c$, a contradiction. Hence $c$ is strongly inaccessible in $W$.

The map $k$ fixes $V_c^W$ pointwise. For $x$ in this rank, the rank of $k(x)$ equals that of $x$ since the latter is an ordinal below $c$. By rank induction every member of either set is fixed. Preservation and reflection of membership then give $k(x)=x$.

Now let $W\models\exists y\,\varphi(y,\vec x)$ for a tuple from $V_c^W$. In $W$ there is a least rank $\alpha$ of a witness. This ordinal is uniquely specified by the formula asserting existence of a witness of that rank and absence of a witness of smaller rank. Elementarity of $k$ and fixation of $\vec x$ imply $k(\alpha)=\alpha$. ChUS:critical now gives $\alpha<c$. Thus the existential has a witness in $V_c^W$.

This test works uniformly. The formula about least rank is obtained from the code of $\varphi$ by adjoining the rank tests and quantifiers, renaming bound variables to prevent capture. Equivalently, in $U$ test each rank for witnesses by the table $S$ on the set $W$. The elementary embedding assertion of ChUS:stage applies to every resulting formula code. Induction on the codes using the witness test now gives
$$
                         V_c^W\prec W .
$$
Both structures here are sets. In particular each $V_c^W$ satisfies $\mathsf{ZFC}+\mathsf{CM}$ with the full recursive set of axioms. Its measurables are measurable in $W$ as well, by elementarity with the corresponding ordinal as parameter. Hence $c$ is a limit of measurables of $W$.

## 5. ChUS:lists. A stationary agreement property inside the model

An uncountable regular cardinal $c$ is **ineffable** if for every sequence $\vec A=(A_\xi:\xi<c)$ with $A_\xi\subseteq\xi$ there is $X\subseteq c$ such that
$$
                \{\xi<c:A_\xi=X\cap\xi\}
$$
is stationary in $c$, meaning that it meets every closed unbounded subset of $c$. We verify the property in $W$ at each $c=c_n$.

Take such a list in $W$. The set $X=k(\vec A)(c)$ belongs to $W$ and is a subset of $c$, since $c<k(c)$ and the image list satisfies the same subset condition. Form $A=\{\xi<c:A_\xi=X\cap\xi\}$ in $W$. Since $k(X)\cap c=X$ by fixation of the ordinals below $c$, one has $c\in k(A)$.

Take $E\in W$ that $W$ regards as closed unbounded in $c$. Then $k(E)$ is closed unbounded in $k(c)$ there. It contains every point of $E$ by fixation. Thus $c$ is a limit point of $k(E)$ below $k(c)$ and lies in $k(E)$. Consequently $k(A)$ and $k(E)$ intersect in $W$. Elementarity gives $A\cap E\ne\varnothing$. This proves the stationary agreement property in $W$, using no assertion about clubs of $U$ outside $W$.

For each ordinal of $W$ some $c_n$ above it witnesses the conjunction of this property and being a limit of measurables. It follows that $W$ satisfies the single assertion of unboundedly many ineffable limits of measurables.

## 6. Scope of the conclusion

The set $W$ and its smaller ranks lie in $D$. Their satisfaction relations are absolute between $D$ and $U$. The maps and the cofinal sequence, however, were constructed in $U$ using the diagram. In $D$ the height $\lambda$ is inaccessible. Neither the sequence $(c_n:n<\omega)$ nor any $k_n$ belongs to $D$, since each $k_n$ alone would give a countable cofinal sequence in $\lambda$ by iterating its least moved ordinal. In particular the elementary rank conclusion refers to satisfaction of set structures in the surrounding universe, and the stationary agreement conclusion is a statement inside $W$. Neither asserts measurability of the $c_n$ in a common model.
