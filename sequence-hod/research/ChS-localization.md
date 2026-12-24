# Localizing the Chang construction at the first inaccessible

## Statement and scope

Work in a universe $W$ of $\mathsf{ZFC}$. Let $\rho$ be the first inaccessible above $\kappa$, and let $J$ be a witness at $(\kappa,\rho)$ as in Hsystem. Write $P$ for the existence of the finite diagram in L:code. The local data of ChA:local exist in $W$ and also in $V_\kappa^W$. Using the presentation theorem ChE:terms and the extraction in L:main, this gives

$$
 W\models P,\qquad V_\kappa^W\models\mathsf{ZFC}+\mathsf{CM}+P.
$$

Thus $V_\kappa^W$ itself satisfies $E_3(\sigma_{\rm diag})$. Below we give the set calculation for the local data and their reflection, specifying the inputs used from the presentation argument. Throughout, an inaccessible is strongly inaccessible.

The role of the witness is to give a bounded elementary extension of the critical rank and simultaneous tests for a family of smaller extenders. The length $\rho$ need only be used in $W$. The model serving as the source of the iterations is $M=V_\rho^W$, which has no inaccessible above $\kappa$.

## 1. Elementary inclusion from a set of terms

For $\kappa<d\le\rho$ take all pairs $(a,f)$ with $a\in[d]^n$ an increasing finite tuple and $f:[\kappa]^n\to V_\kappa^W$ in $W$. Allow arity zero. On a joint seed, test equality and membership by projecting to the two subtuples and using the component of $J$ on that seed. Let $D_d$ be the transitive collapse of the resulting quotient, and set $D=D_\rho$.

Here are the details of the construction. The projection rules allow every finite comparison to be made on one joint domain. For each formula in the language of membership the truth set on this domain is computed using satisfaction for the set structure $(V_\kappa^W,\in)$. The ultrafilter laws give the Boolean steps of Łoś's theorem. At an existential quantifier select a witness in $V_\kappa^W$ at each tuple where one exists, assigning a default elsewhere. This selection is in $W$ and is among the allowed functions. For the reverse implication project a joint seed with the extra witness coordinates back to the parameters. Thus the constant map is elementary and the quotient is extensional. A descending chain of classes would give countably many positive component tests by choosing representatives in $W$. A simultaneous assignment realizes every test at once and gives an actual descending membership chain. This proves wellfoundedness.

In the collapse the singleton identity terms are the corresponding ordinals below $d$. They are strictly ordered by the increasing tuple domains, and by normalization each predecessor is an earlier singleton. In particular the component at the singleton $\kappa$ is a normal measure, identifying $\kappa$ with the domain of singleton tuples. Indeed the seed exceeds every constant below $\kappa$, and a regressive value at this seed equals a smaller singleton, hence a constant.

Thus $\kappa$ is measurable. Each bounded subset has measure zero by $\kappa$-completeness, so $\kappa$ is regular. If $\kappa$ injected into $\mathcal P(\chi)$ for $\chi<\kappa$, deciding the $\chi$ membership bits by the measure and intersecting the chosen sets would give a large set on which the injection is constant. This proves strong limit. By inaccessibility every $x\in V_\kappa^W$ has size below $\kappa$. A term belonging to the constant for $x$ is constant on a large set, by $\kappa$-completeness applied to the fibers of its representative in $x$. Rank induction therefore identifies each constant with its original value. We obtain

$$
                 V_\kappa^W\prec D_d\qquad(\kappa<d\le\rho).
$$

In particular these set structures satisfy $\mathsf{ZFC}$. For $d\le e$ inclusion of terms induces an elementary map $k_{de}:D_d\to D_e$ by the same truth tests. These maps compose, and $k_{de}$ fixes every ordinal below $d$.

The witness test of Hbounded says precisely that $D$ contains $V_\rho^W$ pointwise and has height greater than $\rho$. In ultrapower notation $D=V_{j(\kappa)}^Q$ for the ultrapower $j:W\to Q$ by $J$. The set description follows by testing membership in the image of $V_\kappa$ and changing representatives off a large set. In the sequel the two bounded conditions on $D$ suffice. In particular $\rho\in D$ and absolute rank computation gives

$$
                    M=V_\rho^D=V_\rho^W\in D.
$$

Cardinality and regularity of $\rho$ hold in $D$ since counterexamples there would belong to $W$. For each $\chi<\rho$ the true power set and an enumeration of it of length less than $\rho$ are in the common rank $M$. So $D$ sees $\rho$ inaccessible. All tests of inaccessibility strictly below $\rho$ agree, including the witnesses to failures of cardinality, regularity or strong limit.

The measure at the singleton $\kappa$ and the tests for it belong to $M$. Thus $D$ sees $\kappa$ measurable. For each $\alpha<\kappa$ reflect from $D$ the existence of a measurable above $\alpha$, using $\kappa$ as witness and only $\alpha$ as parameter. This gives $\mathsf{CM}$ in $V_\kappa^W$. Measurability below $\kappa$ agrees in $V_\kappa^W$, $M$ and $W$ by the ranks of the measures and tests. In particular $M$ sees $\kappa$ measurable and a limit of measurables.

## 2. A single test table and the choice of cuts

For $z\in H_\rho^W=V_\rho^W$ choose any representative $[a,f]$ in $D$. For $X\subseteq V_\kappa^W$ put

$$
 U(z,X)\quad\Longleftrightarrow\quad
          \{u\in[\kappa]^{|a|}:f(u)\in X\}\in J_a.
$$

The projected equality test makes this independent of the representative. This definition works for every such $X$, including those of rank $\kappa$. In the full ultrapower it says $z\in j(X)$. The set test itself only needs the component of $J$, a bounded representative and $X$ in $W$.

At width $d$ an assignment is a function from a subset of $[\kappa,\kappa^+)$ of size at most $\kappa$ into $[\kappa,d)$. In $W$, for each cardinal $2^{2^\kappa}\le\Lambda<\rho$ and each assignment $a$ at width $\rho$, use the codes

$$
\begin{aligned}
 c_0(a;\Lambda)&=\left(\operatorname{dom}a,
    \{(z,X)\in H_{\Lambda^+}\times\mathcal P(V_\kappa):
                             U(\langle a,z\rangle,X)\}\right),\\
 c_{n+1}(a;\Lambda)&=\left(c_n(a;\Lambda),
             \{c_n(b;\Lambda): b\supseteq a
                    \text{ an assignment at width }\rho\}\right).
\end{aligned}
$$

Let $T$ be the graph taking $(\Lambda,a)$ to the sequence of these codes for $n<\omega$. Pair coding of pointed transitive closures gives $|H_{\Lambda^+}|=2^\Lambda$. With $b_0=2^{2^\Lambda}$ and $b_{n+1}=2^{b_n}$, both the number of possible depth-$n$ codes and their individual hereditary sizes are at most $b_n$. This counts subsets of the test space at depth zero and subsets of the previous code space at successor depths. If $\Lambda<d$ and $d$ is a strong limit of uncountable cofinality, then $\sup_n b_n<d$. The sequence of codes lies in $H_d$ even for assignments taking values outside $d$.

Expand $H_\rho$ by $U,T,\kappa$. Choose Skolem functions for this set structure in $W$. For each infinite cardinal $\tau<\rho$ bound the hereditary sizes of all their values on finite tuples from $H_\tau$. The bound is below $\rho$ by regularity and $|H_\tau|\le 2^\tau<\rho$. Closure under these bounds and the power set cardinal function on smaller cardinals gives a club of strong limit cardinals below $\rho$. At each such $d$ above $\kappa$, $H_d$ is the union of the smaller hereditary segments and is closed under the Skolem functions. Successively taking suprema of strictly increasing $\kappa^+$-sequences of club members above the required bounds yields cuts of cofinality $\kappa^+$ satisfying

$$
 \Lambda_\nu=\max(2^{2^\kappa},\sup_{\xi<\nu}\theta_\xi)<\theta_\nu
        \quad(\nu<\omega_1),\qquad
 \sup_{\nu<\omega_1}\theta_\nu<\theta_*<\Theta<\rho.
$$

Regularity of $\rho$ keeps all these choices below $\rho$. For every chosen $d$,

$$
            (H_d,\in,U,T,\kappa)\prec (H_\rho,\in,U,T,\kappa),
$$

using restricted predicates. The smaller structures also embed by inclusion into the expanded structure at $\Theta$. At any chosen cut, assignments of width $d$ have bounded range and belong to $H_d$ by $\operatorname{cf}(d)>\kappa$. The same bound gives closure under $\kappa$-lists. The equations defining the graph are first order over the expanded structure, including all finite depths via the sequence coordinate. Thus the restricted graph is exactly the graph obtained by running the recursion at that width with just the assignments available there.

## 3. Capturing the hereditary segments

Fix a chosen $d$, and write $k=k_{d\rho}$. For any ordinal $\chi<d$, let $\tau=|\mathcal P(\chi)|^W<d$. In $D$ there is a surjection from $\tau$ onto its true power set of $\chi$, by the common rank $M$. Since $k$ fixes $\tau$ and $\chi$, elementarity gives in $D_d$ a surjection $g$ from $\tau$ onto its internal power set of $\chi$. Now $k(g)$ is onto the true power set in $D$. For each $i<\tau$,

$$
                        k(g)(i)=k(g(i))=g(i).
$$

The last equality uses $g(i)\subseteq\chi$ and fixation of all ordinals at most $\chi$. Hence $D_d$ contains all the true subsets of $\chi$. In the same way, using $\chi\times\chi$ in place of $\chi$, it contains every binary relation on $\chi$, fixed by $k$.

Every $z\in H_d^W$ is coded by a wellfounded extensional relation on such an ordinal with a distinguished point. Its collapse in $D_d$ is the true collapse by uniqueness, and applying $k$ leaves the code unchanged. This proves

$$
                   H_d^W\subseteq D_d,\qquad
                   k\restriction H_d^W=\mathrm{id}.
$$

In particular, the test against $X\subseteq V_\kappa$ at any $z\in H_d^W$ can be computed on a representative in $D_d$ and gives exactly $U(z,X)$. For chosen $e<d$, a representative of $z\in H_e^W$ at $e$ still gives $z$ at $d$, since $k_{d\rho}k_{ed}=k_{e\rho}$ and $k_{d\rho}$ is injective.

There is also a direct verification of agreement using only the local tests. Suppose $[a,f]$ represents $z$ at $e$. The pair $\langle a,z\rangle$ is in $H_e$, and

$$
            X=\{\langle x,f(x)\rangle:x\in[\kappa]^{|a|}\}
                                \subseteq V_\kappa .
$$

Its membership test at that pair holds at width $e$, hence at width $d$ by the common table. Testing the graph means exactly that $[a,f]$ represents $z$ at $d$. This argument will apply inside any source with the stated local properties.

## 4. The data in the source and in the elementary extension

Take in $M=V_\rho^W$ the cuts and bounds just chosen, $E=J\restriction\Theta$ on finite seeds, its restrictions $E(d)$ at the shorter cuts, and $U,T$ restricted on all arguments to $H_\Theta$. In particular write $F=E(\theta_*)$. We verify the scope of this restriction.

* For each selected $d$ there are $d$ finite seeds, and each component has hereditary size at most $2^\kappa<d$. All the restricted extenders are in $M$. The component, projection and normalization tests use the same subsets of finite powers of $\kappa$ and the same functions to $\kappa$. Each countable list of positive tests for a restricted extender admits a simultaneous assignment by the hypothesis on $J$. Both the list and the assignment belong to $M$.
* The representatives with functions into $V_\kappa$ are the same in $M$ and $W$. Indeed the functions have rank below $\kappa+\omega$. There are at most $2^\kappa$ such functions at each arity, so the term relation at width $d$ has size at most $d$. Its quotient and collapse are computed in $M$ and agree with the actual ones. Even the full collapse has hereditary size at most $d$ and rank below $d^+<\rho$. All the membership tests of Section 3 have their witnesses here.
* Each $H_d^W$ lies in $M$ and agrees with $H_d^M$. For an element of hereditary size below $d$, coding its transitive closure on some cardinal $\chi<d$ bounds its rank by an ordinal below $\chi^+$ for infinite $\chi$. The cardinality witnesses lie in $M$ as well. The graphs restricted to $H_\Theta$ have rank below $\rho$. Set satisfaction gives the same elementary inclusions between the restricted structures, and the equations for the codes hold internally at $\Theta$. The cardinal and cofinality calculations through $\Theta$ are absolute. In particular the strict gaps persist and $M$ sees no inaccessible in $(\kappa,\Theta]$.

It follows that $M$ with these data satisfies the internal requirements of ChA:local. As a transitive set in $W$ it satisfies $\mathsf{ZFC}$, has size $\rho$ and contains every countable list of its elements by inaccessibility. In $D$ we have the very same set $M$, with precisely the same internal assertions by set satisfaction. Since $\rho$ is inaccessible in $D$, the external requirements of size and countable closure hold there as well. This verifies the local hypothesis in both universes. The unrestricted graphs on $H_\rho$ and the extender of length $\rho$ are used only to produce the data in $W$.

## 5. Reflection of the input

Let $\mathcal L$ be the sentence asserting the existence of a transitive set model of $\mathsf{ZFC}$ closed under ambient countable lists, together with the internal data of ChA:local. In particular its internal requirements include the following.

1. A measurable limit of measurables $c$, the cut sequence and gaps of Section 2 with $c$ replacing $\kappa$, and absence of inaccessibles in $(c,\Theta]$.
2. A system at $c$ through $\Theta$ with the specified finite rules and simultaneous countable completeness, hereditary capture at the selected widths by the bounded quotients, and one table for their membership tests.
3. The code graph at $\Theta$ and the elementary inclusions of the smaller expanded structures into that structure.

This is a single first-order assertion. Test the recursive axioms of $\mathsf{ZFC}$ and the elementary inclusions by satisfaction on sets. Test the quotients by the finite component relations on a set of functions and their set collapses. The external closure clause quantifies over all functions on $\omega$ into the proposed set. All cuts and systems are quantified variables.

Section 4 proves $D\models\mathcal L$. Since $V_\kappa^W\prec D$, we get $V_\kappa^W\models\mathcal L$. Only existence has been reflected. The data subsequently used in $V_\kappa^W$ are witnesses there, with their own model and critical point.

## 6. Use of the presentation theorem

For clarity, apply the construction in a choice universe $B$ satisfying $\mathcal L$, with source $M'$ and internal critical point $c$. Transitivity and closure under countable lists imply $\omega_1^{M'}=\omega_1^B$ by coding countable wellorders by reals. In particular a countable arrangement of singletons and intervals of type $\omega_1$ has a pattern in $M'$ and length below $(\omega_2)^{M'}<c$. The hypotheses for ChE:terms enter as follows.

* In ChA:iterable the maps from a countable elementary substructure send each countable collection of positive seed tests back to $M'$. External countable closure puts the collection there, so the internal certificate gives the simultaneous assignment. This avoids requiring countable closure at limit iterates. In ChA:retain and ChA:maps the needed representations and agreements are precisely the bounded ones above.
* The preliminary profile uses the cuts below $\theta_*$. Its upper bound by a next measurable is vacuous if there is none above $c$ in $M'$. For a sample below a larger critical point, that larger point is a limit of measurables and supplies the strict upper bound used in splitting the order. The type and guide calculations compare levels only through $\Theta$. For ChG:guides the exterior collapse uses $M'$ as a set in $B$. Countable closure of this forcing preserves all countable lists of ground elements. ChD:streams and ChD:width return comparisons of the original set constructions in $B$.
* The next inaccessible required at a pivot in ChH:pivots is in the full target. The short extender has rank below $\theta_*+\omega$. All obstructions to inaccessibility through that bound above $c$ persist by hereditary capture at $\Theta$, and the image of $c$ is inaccessible at least as high as $\Theta$. This provides the needed rank gap in the target.
* ChE:comparison uses set satisfaction below the top and individual relativizations at the top for the fixed finite formula list of L:formula. ChD:term supplies set restrictions of the evaluations. Extraction in L:main therefore gives $B\models P$.

Take $B=W$ and then $B=V_\kappa^W$. This proves the two assertions in the statement using the Chang construction internal to each universe separately.

## 7. The rank sentence

In $V_\kappa^W$ choose $p$ witnessing $P$. Take a limit ordinal $\eta$ above $\max(\omega_1,\operatorname{rank}(p))$ and below $\kappa$. The guard in L:guard holds at $V_\eta^W$. The small lists and the countable functions into the transitive set coded by $p$ have rank bounded by the displayed maximum plus finitely many steps, and the internal formula tests are relativizations to that set. Hence $V_\eta^W\models\sigma_{\rm diag}$. By Section 1,

$$
 V_\kappa^W\models\mathsf{ZF}+\mathsf{DC}+\mathsf{CM}
                         +R_{\sigma_{\rm diag}} .
$$

The construction of this set model gives, by ordinary set satisfaction,

$$
 \operatorname{Con}(\mathsf{ZFC}+\mathsf J)
       \ \Longrightarrow\ \operatorname{Con}(E_3(\sigma_{\rm diag})).
$$

The proof needs no inaccessible above $\rho$ and no identification of Chang models across the elementary inclusion.

