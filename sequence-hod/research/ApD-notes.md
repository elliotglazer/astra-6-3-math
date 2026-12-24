# From a Chang rank to a model with measurables

These are the mathematical notes for the reverse transfer in [the paper](../manuscript/sequence-hod.pdf), ApD:reverse and ApD:subset. The target statements are those of *Coding a rank into the Chang model*, December 14, 2026 draft, §9, Theorem 9.1 and Corollary 9.5. The finite products in §9.2 and the movement and tail calculations in §10, especially Lemma 10.2, motivate the construction. The derivations below use no theorem from that draft as a premise.

## 1. What has to be uniform

Write $T_m=\mathsf{ZFC}+\mathsf{CM}$, where $\mathsf{CM}$ means unboundedly many measurable cardinals. Suppose $V\models T_m$ and $C=C^V$. A fixed transitive choice model $B$ can use

$$
T^B=\{\rho:B\models\text{some condition in a set forcing forces measurability of }\check\rho\}.
$$

This definition has a formula for the forcing relation over $B$. Different ordinals can use different orders, including orders too large to preserve earlier possible measurables. It will suffice that $T^B$ be unbounded in one $B$ which also contains our chosen base. The input to D:unanimity is a set of forcing records in this $B$, one nonempty family per position, used together in a comparison.

We obtain such a $B$ for *each* set parameter $p$ of a fixed extension $Y=C[H]$ by a set forcing $\mathbb P\in C$. Specifically, $B=\operatorname{HOD}^Y(p)$ uses $p$ as one fixed object. Its ordinal parameters are arbitrary finite lists. This convention permits the use of $p$ even if $p$ is absent from $B$. It differs from allowing all elements of the transitive closure of $p$ as individual parameters.

## 2. A calculation with finite products

Choose a normal measure $u$ on $\kappa$ in $V$. Write $I_n$ for strictly increasing tuples of length $n$ in $\kappa$. On $I_0$ use the measure of the empty tuple, and define $u_{n+1}$ by measuring the last-coordinate sections by $u$ and then the set of successful prefixes by $u_n$. Each tail constraint has full measure. Thus relative complements are tested as complements at a full set of arguments, and intersections of length less than $\kappa$ preserve fullness at both steps. The products are countably complete. For $A\subseteq I_{n+m}$, put

$$
 A_t=\{v\in I_m:t^\frown v\in A\}.
$$

Then

$$
 A\in u_{n+m}\ \Longleftrightarrow\
             \{t\in I_n:A_t\in u_m\}\in u_n.
$$

For $m=0$ the assertion is immediate. At the next step the set of successful last-coordinate prefixes in $I_{n+m}$ has section at $t$ equal to the set of successful last-coordinate prefixes for $A_t$. Apply the previous step to this set. This proves the splitting rule with its order of quantifiers.

Let $J_n:V\to U_n$ be the transitive ultrapower. Representatives of predecessors of a term may be taken to have range in the transitive closure of the range of the given representative with a default adjoined. This gives the set collapses used in K:finite. The sections calculation gives an elementary map $j_n:U_n\to U_{n+1}$ acting by projection of terms. To identify it, write $\kappa_n=J_n(\kappa)$ and $w_n=J_n(u)$. An internal function with domain $\kappa_n$ has a representative $t\mapsto h_t$ of functions on $\kappa$, setting irrelevant $h_t$ to a fixed default function. In the next ultrapower its image under the identification is the term of $(t,x)\mapsto h_t(x)$. Equality and membership modulo $w_n$ give the product tests for these two-variable terms by Łoś. Extending by defaults on disallowed concatenations gives the inverse operation on representatives. This identifies the internal ultrapower by $w_n$ with $U_{n+1}$, and constant functions identify its embedding with $j_n$. Its seed is $\kappa_n$ by normality. In particular $j_nJ_n=J_{n+1}$ and $j_n(\kappa_n)=\kappa_{n+1}>\kappa_n$.

The calculation for later critical points can be made entirely on sets. In $U_n$ take the ordered quotient of all functions on increasing $m$-tuples in $\kappa_n$ with values in $\kappa_n$ by the $m$-fold power of $w_n$. If $h,h'$ are represented by $t\mapsto h_t,t\mapsto h'_t$, with $h_t,h'_t:I_m\to\kappa$, their order is given by

$$
 \{t:\{v:h_t(v)<h'_t(v)\}\in u_m\}\in u_n.
$$

An invalid concatenation costs a null set of second tuples for each $t$. This is precisely comparison in the quotient of the functions $I_{n+m}\to\kappa$ by $u_{n+m}$. Equality has the same description, and currying again proves surjectivity. The quotient in $U_n$ has all the required representatives by the definition of the internal function set, with no claim that this model has every external function on $\kappa_n$. Its order type is absolute and is $\kappa_{n+m}$. Applying $j_n$ to this single definition in $U_n$ proves

$$
 j_n(\kappa_{n+m})=\kappa_{n+1+m}.
$$

This covers $m=0$ and shows also that $s=\langle\kappa_n:n<\omega\rangle$ is a set in $V$.

Every $U_n$ contains all ordinal streams of $V$. Represent a stream entry $\alpha$ using functions into $\alpha+1$, since $\alpha<J_n(\alpha+1)$. Choice in $V$ gives a list of such representatives. The function combining them pointwise represents the original stream because the natural numbers and $\omega$ are fixed. Thus all the stream spaces in the Chang hierarchy agree, which by K:stages identifies $C^{U_n}$ with $C$. In particular $s\in C$ and the restriction $i_n$ of $j_n$ is elementary from $C$ to itself for each fixed formula. It fixes the earlier entries of $s$ and deletes entry $n$.

For a fixed ordinal $\alpha$ take representatives $f_n:I_n\to\alpha+1$ for the same $\alpha$ in all these products. The set of $t\in I_{n+1}$ with

$$
 f_{n+1}(t)\le f_n(t\restriction n)
$$

has full measure, and one may require strict inequality whenever $j_n(\alpha)>\alpha$. This is the comparison of $\alpha$ and $j_n(\alpha)$ in $U_{n+1}$. At any prefix already chosen, keep every later test full in its remaining coordinates. By splitting off the next coordinate, the successful next entries for each test form a $u$-large set. Intersect these countably many sets and take a next entry. One gets a single increasing sequence realizing every test. Infinitely many strict comparisons would strictly decrease ordinals infinitely often. Hence every ordinal is eventually fixed.

This argument uses a succession of internal measures. The critical points need only be measurable in their respective $U_n$. An application of the conclusion of K:finite to a list of measurables of $V$ would need a different hypothesis.

## 3. Why a set forcing extension of the choice model suffices

Take $H$ generic for $\mathbb P$ over $V$. Each dense set in $C$ is dense in the same order, so this also gives $Y=C[H]$. An argument for all such $V$-generics proves the asserted forcing statement over $C$. Otherwise a condition forcing the opposite over $C$ could be included in one such generic. The forcing formula used here asserts unboundedness of $T^B$ for all $p$ using relativization and set forcing. It does not refer to the external shifts.

For a given $p\in Y$ fix a name in $C$ and choose the initial measurable above the ranks of the order and this name and any desired bound. Every $i_n$ fixes that name, the order and all its conditions by rank induction, since $i_n:C\to C$ with critical point $\kappa_n$. For each formula, transport a condition witnessing truth to the image names using elementarity for the forcing formula. It is still a member of $H$. This applies to equality and negation, giving a well-defined elementary map

$$
 i_n^+(\dot x^H)=i_n(\dot x)^H
$$

on $Y$, extending $i_n$ and fixing $p$. We use the actual extension of the original Chang model, with no assertion about the Chang model of $V[H]$.

Put $\rho=\sup_n\kappa_n$, $S=\operatorname{ran}(s)$ and

$$
 b=\{t\subseteq\rho:t\triangle S\text{ is finite}\}^Y,\qquad
 B'=\operatorname{HOD}^Y(p,b).
$$

Each lift fixes $b$ as an object, because the deletion changes the range by just one point. The fixed rank decoder evaluates the code of any $x\in B'$ from $p,b$ and finitely many ordinals. Eventually all the data of this definition are fixed. Hence $i_n^+(x)=x$ eventually.

Every $f:\rho\to\alpha<\rho$ in $B'$ is constant on a tail of the critical sequence. Indeed, for large $n$ the map $i_n^+$ fixes $f$ and all ordinals below $\alpha$, while taking $\kappa_n$ to $\kappa_{n+1}$. This precludes injections into smaller ordinals. The test for an internal $A\subseteq\rho$ that some $t\in b$ has $t\setminus A$ finite is equivalent to containment of a tail. It defines a member of $B'$ by heredity of all the internal subsets and use of $p,b$ as the only nonordinal parameters. Characteristic functions give the ultrafilter decisions, and singletons fail. For a list of length $\xi<\rho$ in $B'$ of positive sets, each point of $\rho$ is labeled by the first index omitting it or by $\xi$ if none does. The eventual constant value is $\xi$. This proves completeness for every internal list, including the empty one.

In fact the measure is normal. Given a regressive function $f$ in $B'$ on a positive set, take a tail of the sequence inside that set on which $i_n^+(f)=f$ for all corresponding $n$. Then $f(\kappa_n)<\kappa_n$ and

$$
 f(\kappa_{n+1})=i_n^+(f(\kappa_n))=f(\kappa_n).
$$

The common value is an ordinal of $B'$, so its positive fiber is there. The proof of ApD:possible only requires completeness.

D:parameter in $Y$ now writes $B'=B[G_b]$. One can take codes for nonempty sets definable from $p$ and ordinals inside the ambient set $\mathcal P^Y(\mathcal P^Y(\rho))$ containing $b$. A condition in $G_b$ forces measurability of $\check\rho$ over $B$. Thus $T^B$ is unbounded even when $Y$ has a countable sequence cofinal in each of these ordinals. To check the distinction, use D:parameter with $S$ instead of $b$. The resulting choice extension contains $S$, since all its members are ordinals. It therefore sees a countable cofinal sequence in $\rho$. Including the individual members of $b$ as allowed parameters would have lost the regularity required by the measure construction.

## 4. Building and descending the model directly

Let $X$ be a nonempty transitive set in $B$. The construction in ApD:base uses a class of ordinals $k_i$, chosen from $T^B$ above the rank of $X$ plus $\omega$ and strictly above the supremum of the successors of earlier entries. D:record supplies unbounded inaccessibles in $B$. For every set length $\tau$, use at $k_i$ for $i<\tau$ all least-rank records. Their existence uses normalization and restriction to the cone of a condition. Form the hierarchy $Q_\tau(X)$ starting at $X$ with the unary predicate for this domain and the binary predicate of unanimous positive signs. Each slot has a bounded set of predecessors in the domain, and the base rank is strictly lower. D:unanimity applies and D:hierarchy reconstructs the vector of measures inside the resulting model. The same earlier records occur in the longer lists. Truncating a longer internal vector gives the shorter answers by induction on levels and therefore the inclusions for the union $Q(X)$.

There are two bounding arguments in this union.

1. For $\gamma$ fixed, Replacement in $B$ bounds the least prefix lengths of all members of $Q(X)\cap V_\gamma^B$. Each sufficiently late prefix has this entire rank as an internal set. Reflection to these ranks for fixed lists of formulas follows by iterating bounds on least witness ranks. A sufficiently late prefix performs set satisfaction on the reflecting rank and hence supplies the required separated subset or functional image. This proves the schemes for the union. For a specified $k_i$ choose the late prefix also to include that position and to agree on the rank through $k_i+\omega$. The subsets, the measure and all lists used to test completeness occur there. Thus the union has a full measure at each $k_i$.
2. For any one set $Z$ in a prefix use one hierarchy level containing it. Descriptions of all members of $Z$ use only level ordinals up to that bound and finite syntax data, together with finitely many base parameters. A definition without parameters uses the empty list. The internal vector suffices for reconstruction in the prefix, including all needed predicate queries. This supplies a surjection from an ordinal times $X^{<\omega}$ onto each nonempty $Z$. In the outside model $B$, the same evaluation uses the length $\tau$ and the uniform family of records. Hence each object has a definition in $B$ by a single decoder with ordinal data, $X$ and individual members of $X$.

For $\beta$ fixed, let $\lambda>\beta+\omega$ have uncountable cofinality in $V$, take $X=V_\lambda^C$, and let $e$ enumerate it by the finite partial functions on $\omega$. Use $Y=C[e]$ and $p=e$. Then $X=\operatorname{ran}(e)$ and each element of $X$ equals $e(n)$ for some natural number, so $X\in B$ by transitivity of $X$. Replacing $e$ by $e\circ\pi$ for a finite permutation $\pi$ leaves both $Y$ and $B$ unchanged. The same ordinal and base data thus decode the same objects. Given a description and an old test object, the forcing top over $C$ decides the test of membership in its output. Indeed, moving the domain of one finite condition off that of another rules out opposite decisions by equivariance.

All members of $N=Q(X)$ are old. By induction on rank all members of a given $y\in N$ are old, and belong to the old rank at the ordinal rank of $y$. Use the top test of the preceding paragraph on this set, with any one description for $y$. Separation in $C$ recovers $y$. The corresponding assertion of membership in $N$ is invariant for each old object and also decided by the top. This gives one formula defining $N$ over $C$ from $\lambda$, so the same model is available in $V$. Its $\mathsf{SVC}(X)$ uses the finite-list codes in $X$. Every ambient countable list from $X$ belongs to $C$ by K:stages and to $X$ by the rank bound from $\operatorname{cf}^V(\lambda)>\omega$. C:dc applies in $V$. As $X\in N\subseteq C$, the two full ranks at $\lambda$ agree. The whole power set of the requested rank is thus preserved, and in particular every real of $V$ occurs in $N$.

For $A\subseteq\mathrm{Ord}$ in $\operatorname{HOD}^C$ no enumeration forcing is needed. Apply ApD:possible to $Y=C$ and the trivial parameter. In $B=\operatorname{HOD}^C$ use $X=\operatorname{TC}(\{A\})$. All its elements except possibly $A$ are ordinals, so the base itself has a wellorder inside $Q(X)$. The presentations above prove Choice there. This gives the claimed $W$ from ApD:subset and its ordinal definition in $C$.

## 5. A second construction with a choice cover

There is a different route from ApD:possible to both conclusions. It gives a presentation of a witnessing model by one set over a choice ground. This argument uses more of the results of the section on comparing forced measures. It does not require that the directly constructed $Q(X)$ coincide with the model below.

Take $\lambda$ as above, increasing it if needed so that $\lambda>\omega_1^V$. Again $X=V_\lambda^C$ and $e:\omega\to X$ is the generic enumeration over $C$. In $Y=C[e]$ use a real $r$ coding the two relations

$$
 i\sim j\ \Longleftrightarrow\ e(i)=e(j),\qquad
 i\,R\,j\ \Longleftrightarrow\ e(i)\in e(j).
$$

One may code each triple consisting of a tag $0$ or $1$ and two natural numbers by iterating the ordinary pairing function $(n,m)\mapsto (n+m)(n+m+1)/2+m$. Include its code in $r$ exactly for a true instance of the tagged relation. A finite permutation of the enumeration indices changes the presentation by a recursive permutation of argument pairs. The resulting reals compute each other, whether or not they differ in only finitely many bits.

Now $B=\operatorname{HOD}^Y(r)$ has unbounded $T^B$ by ApD:possible. This $B$ contains $r$, since $r$ is a real. Apply D:choice in $B$ with real $r$ and no prescribed first position. Denote its output by $E$, and write $D=\operatorname{HOD}^E$. We have

$$
 E\models T_m,\qquad D\models T_m,\qquad E=D[h]
$$

for a set forcing in $D$, by D:choice, D:small and D:minimal. Each measurable of $E$ is also measurable in $D$. The following checks identify the parameters available in the descent.

* In $E$ divide $\omega$ by $\sim$ and collapse the relation induced by $R$. In $Y$ the resulting presentation is isomorphic to membership on $X$ by the map sending $[n]$ to $e(n)$. It is well founded and extensional, hence so in $E$. The collapse computed in $E$ must be this very isomorphism by uniqueness, giving both $X$ and the graph of $e$ in $E$.
* Changing $e$ by a finite permutation gives the same $Y$ and two mutually computable reals in one $B$. Indeed the computation rules can be substituted in definitions in $Y$, so both hereditary classes $B$ agree. The construction in D:choice is uniform and invariant under these recodings in that same $B$. Therefore exactly the same $E$ is obtained in $Y$.
* $C$ satisfies $\mathsf{ZF}+\mathsf{DC}$. For a serial relation in $C$, a chain in $V$ belongs to $C$ by K:stages. Also $\omega_1^C=\omega_1^V$ by the common ordinal streams, and no countable sequence in $C$ can be cofinal in $\lambda$. Thus C:descend applies over $C$ in the pure case with the model $E$ just constructed.

This gives

$$
 N'=\operatorname{HOD}^{E}_{X\cup\{X\}}\subseteq C,\qquad
 N'\models\mathsf{ZF}+\mathsf{DC}+\mathsf{SVC}(X),\qquad
 V_\lambda^{N'}=X .
$$

Here the parameter convention allows $X$ and finitely many of its elements in each definition. In particular $D\subseteq N'$. The top test in C:descend defines $N'$ in $C$. The same invariance decides membership of old sets in $D$, which is contained in $N'$, giving a definition of $D$ there as well.

There is a direct check of measurability for every transitive intermediate model $D\subseteq L\subseteq E$ of $\mathsf{ZF}$ with the same ordinals. For a listed $\delta$ take the $D$-trace $u_\delta$ of the normal measure $U_\delta$ of $E$. By D:minimal this trace belongs to $D$ and generates $U_\delta$ in $E$. The formula

$$
 \{A\in\mathcal P^L(\delta):\exists Z\in u_\delta\ (Z\subseteq A)\}
$$

therefore defines in $L$ exactly the restriction of $U_\delta$ to its subsets. Each test sequence in $L$ is also a sequence in $E$ with the same intersection. Regressive functions have the same fibers with ordinal labels. Cardinality and uncountability pass down, so every such $L$ satisfies $\mathsf{CM}$. In particular this proves the assertion for $N'$.

One can identify the ground presentation exactly. In $E$ use A:generated to form $J=D(X)$, the least transitive inner model of $\mathsf{ZF}$ containing $D$ and $X$. Hence $J\subseteq N'$. The finite enumeration order on $X$ is identical in $J$ and $C$, and every dense set of that order in $J$ is dense in $C$. Consequently $e$ is generic over $J$. Evaluating names in $E$ gives

$$
                   D\subseteq J[e]\subseteq E .
$$

All these classes are definable in $B$ using the indicated data. Genericity over $J$ uses just its dense sets and the actual filter of finite subfunctions of $e$. In particular $J[e]$ is a transitive model of $\mathsf{ZF}$ containing $r$, since the real is recovered from $e$. Apply the final assertion of D:minimal in $B$ to obtain $E=J[e]$. For the forcing over $J$ the parameters $X$ and all its elements are old. The finite permutations make the order weakly homogeneous. In $J[e]$ rank definitions with these parameters thus give a top decision on membership of every old object, and the hereditary rank induction puts all of $N'$ in $J$. This proves

$$
               N'=D(X),\qquad E=N'[e]=D[h].
$$

The generation by $X$ is absolute to $C$ by the bounded recursions of A:generated on the same ground ranks and base. This additional description only concerns this second construction.

For the subset conclusion, take $\lambda$ large enough also to have $A\in X$, and set $W'=\operatorname{HOD}^E(A)$. This is a choice model by D:parameter. It contains $A$ because its hereditary members below $A$ are ordinals. We have $D\subseteq W'\subseteq N'$ by the parameter conventions. Thus the trace calculation gives $\mathsf{CM}$ in $W'$. For each member of $W'$, its rank description using $A$ in $E$ gives top decisions in $C$ under finite permutations of $e$. All potential elements are old since $W'\subseteq N'$. Separation on a bounding old rank now defines that member using $A,\lambda$ and ordinal data, and therefore using ordinals alone in $C$. Transitivity gives $W'\subseteq\operatorname{HOD}^C$. The whole membership test for $W'$ is likewise decided on each old object. This also gives an ordinal definition of $W'$ in $C$.

## 6. The logical consequence

For a fixed first-order sentence $\sigma$ choose the protected $\beta$ to witness $R_\sigma$ in $C$. The Chang model and either descended model agree on the domain $V_\beta$ and its membership relation, so set satisfaction agrees. Any fixed extra sentence of second-order arithmetic is interpreted on the same natural numbers and the same set of reals, since $X$ contains every real of $V$. The existence of the required $\lambda$ and the uniform definitions of the inner models give the consistency implication by relativization, one formula at a time. Equivalently, use the least witnessing $\beta$ and a specified larger ordinal of uncountable cofinality in $V$ to remove parameters in the interpretation.

The reverse transfer concerns each requested rank separately. The proof does not put the whole Chang model in a choice cover or compute its classical core. No assertion about the forward coding construction is used here.
