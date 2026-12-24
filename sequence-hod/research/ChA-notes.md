# Extender supports and term hulls · Working derivations

These notes expand the support and iteration calculations in [the manuscript](../manuscript/sequence-hod.pdf). The [claim ledger](ChA-ledger.md) lists the dependencies. For the initial construction work in $W\models\mathrm{ZFC}+\mathsf J$ as in ChStart:J. After ChA:local the ambient hypothesis is $\mathrm{ZFC}$ with the indicated set data. Internal cardinal calculations are made in the source or iterate under discussion.

## The two larger alphabets

Fix a witness of Hsystem at $(\kappa,\rho)$ where $\rho$ is the first inaccessible above $\kappa$. Its ultrapower $j:W\to Q$ has $j(\kappa)>\rho$ and $V_\rho^W\subseteq Q$. The derived normal measure at $\kappa$ belongs to this common rank, which also contains its completeness tests. Thus $Q$ sees a measurable between every $j(\alpha)$ for $\alpha<\kappa$ and $j(\kappa)$. By reflection $\kappa$ is a measurable limit of measurables in $W$. On increasing tuples use the derived systems $E(d)$ for $\kappa<d<\rho$. On arbitrary objects of $H_\rho$ the table $U(z,X)$ means $z\in j(X)$ for $X\subseteq V_\kappa$. Each $z$ is a legitimate seed since $V_\rho^W\subseteq V_{j(\kappa)}^Q$.

For assignments $a$ of size at most $\kappa$ on $[\kappa,\kappa^+)$, the test at a cardinal $\Lambda\ge 2^{2^\kappa}$ below $\rho$ records its domain and the full set of pairs $(z,X)$ with $z\in H_{\Lambda^+}$ and $U(\langle a,z\rangle,X)$. A successor code records its preceding code and the set of preceding codes of extensions. The code at $\omega$ is a sequence of the finite codes. Put
$$
                  b_0=2^{2^\Lambda},\qquad b_{n+1}=2^{b_n}.
$$
At depth zero there are at most $2^\kappa$ domains, since the number of lists of length at most $\kappa$ in $\kappa^+$ is at most $(2^\kappa)^\kappa=2^\kappa$. The test universe has size $2^\Lambda$. To see this, code the membership structure below a point of hereditary size at most $\Lambda$ by a relation on an ordinal at most $\Lambda$ with a marked point. All subsets of $\Lambda$ give the reverse bound. The extra coordinate $X$ has only $2^\kappa$ possibilities. Hence $b_0$ bounds the number of initial codes and their individual hereditary sizes.

At the next depth there are at most $b_n\cdot 2^{b_n}=b_{n+1}$ choices. The transitive closures of a set of at most $b_n$ earlier codes and one individual earlier code together have size at most $b_n$. The hereditary size of the sequence at $\omega$ is thus at most $\sup_n b_n$. For every strong limit $d>\Lambda$ of uncountable cofinality this is below $d$. In particular the output fits in $H_d$ even for an input assignment using much larger labels.

Use the graph $T$ of this code operation for all these cardinals and assignments. Take elementary cuts in $(H_\rho,\in,U,T,\kappa)$. For a direct verification, choose Skolem functions in $W$ and for each infinite cardinal $\tau<\rho$ take a cardinal below $\rho$ bounding the hereditary sizes of the images of all finite tuples from $H_\tau$. This is possible as $|H_\tau|\le 2^\tau<\rho$ and $\rho$ is regular. Close under these bounds and the power set cardinal function. At the supremum of a strictly increasing $\kappa^+$-sequence of closure points one has an elementary cut, strong limit of cofinality $\kappa^+$. At each choice exceed the supremum of all earlier choices. This gives the following data.

* At preliminary column $\nu<\omega_1$ the support length is $\theta_\nu$, the extender is $E_\nu=E(\theta_\nu)$, and the test bound is $\Lambda_\nu=\max(2^{2^\kappa},\sup_{\xi<\nu}\theta_\xi)$.
* A restricted slot uses $F=E(\theta_*)$ with $\theta_*>\sup_{\xi<\omega_1}\theta_\xi$.
* A full slot uses $E=E(\Theta)$ with $\theta_*<\Theta<\rho$.

At each such $d$, every assignment with values in $[\kappa,d)$ belongs to $H_d$ because the range is bounded. The predicate $T$ transfers the recursion with quantification over just these assignments. More explicitly, if $b$ extends a local $a$ in a larger structure, the code of $b$ at $\Lambda<d$ belongs to $H_d$. The assertion that $a$ has an extension with this code transfers down. The same applies with a countable list of requirements on the codes of restrictions. Use the list as one parameter and quantify over its natural-number indices, reading the indicated finite entry of the graph value in each test. Closure of $H_d$ under $\kappa$-lists follows by the very same bound on cofinality. These assertions concern the recorded finite tests, without an infinitary extension principle.

## Choosing the source and evaluating its seeds

Take $M=V_\rho^W$. By inaccessibility every smaller rank has size below $\rho$ and every countable list of elements of $M$ has bounded rank below $\rho$. Hence $M$ is transitive, satisfies ZFC, has size $\rho$ and contains all countable lists of its elements. The largest of the chosen hereditary structures is $H_\Theta$, contained in $V_\Theta$ by coding transitive closures. All the selected lengths, bounds, extenders and lists and the predicates restricted to $H_\Theta$ have rank below $\Theta+\omega<\rho$. Set satisfaction for each of these expanded structures is absolute to $M$. Cardinal, cofinality and inaccessibility tests through $\Theta$ and all tests of the measures through $\kappa$ agree, since their witnesses are in this rank. The use of the expanded $H_\rho$ to select the cuts takes place in $W$.

For a selected cut $d\le\Theta$, the evaluation factor
$$
   k_d:\operatorname{Ult}(W,E(d))\to Q,\qquad
                       [a,f]\mapsto j(f)(a)
$$
fixes every ordinal below $d$. Indeed the singleton terms land on these ordinals, and the increasing order of the actual seed terms together with normalization identifies their collapse. For $\gamma<d$ let $\tau=2^{|\gamma|}$ in $W$. This ordinal is below $d$ and is also the correct power set size in $Q$. Take an enumeration, in the source of the factor, of its own $\mathcal P(\gamma)$ by $\tau$. Such an enumeration exists by elementarity. In $Q$ the image of this enumeration hits every true subset of $\gamma$. The indices are fixed and every source subset of $\gamma$ is itself fixed. Thus the source has all the true subsets. Coding pointed transitive closures again gives every $z\in H_d^W$, fixed by $k_d$. If $e<d$ is an earlier cut, a representation of $z\in H_e^W$ works at both lengths because the factor evaluations coincide and $k_d$ is injective.

Each such $z$ has rank below $d$. For example its transitive closure has some size $\tau<d$ and the wellfounded membership relation on a set of this size has ranks below $\tau^+$. Thus $z$ can be evaluated on the bounded quotient whose functions take values in $V_\kappa$. The quotient is predecessor closed, since any member of a represented set can be given by a function into the same transitive rank by using a default away from a large set. The quotient uses only $E(d)$ and data present in full in $M$. All three computations over $W$, over $M$ and internally in $M$ give the same bounded collapse by uniqueness.

For $X\subseteq V_\kappa$ the constant term for $X$ need not lie inside the bounded quotient. Its membership test against a represented $z$ still uses the same truth set on the tuple domain. Thus $U(z,X)$ is exactly the test in the internal ultrapower. This handles a tuple assembled from an assignment and earlier data, since the tuple has hereditary size below the cut even when its rank is well above $\kappa$.

For each selected extender, a countable system of positive tests $X_n\in E(d)_{a_n}$ is realized by one increasing assignment on the union of the finite tuples. Indeed the demand transformed by $j$ has the solution $j(\xi)\mapsto\xi$ there. Both tuple lists are in $Q$, so this partial map is present. Reflect the demand. On a given list the simultaneous realization is absolute to $M$ by its common data.

## Local input

In ChA:local the external objects are an ambient choice universe and a transitive set $M\models\mathrm{ZFC}$ closed under ambient countable lists. Its cardinality need only be a set cardinal. The closure gives all reals in $M$, hence the same countable ordinals. All the following tests are internal to $M$.

* The cardinal $\kappa$ is measurable and a limit of measurables. The three kinds of lengths have the specified separation and cofinality and are strong limits. No inaccessible lies in $(\kappa,\Theta]$.
* The top extender $E$ has the component tests of Hsystem, including simultaneous countable completeness. At each selected length $d$, the bounded quotient of terms for $E\res d$ with values in $V_\kappa$ captures $H_d$. Its tests of membership in constant terms for subsets of $V_\kappa$ agree with one table $U$ on the largest structure.
* The graph $T$ of the code operation at $\Theta$ supplies elementary inclusions of each smaller expanded cut into the largest. In particular the codes seen through a smaller cut are computed using the assignments of that cut.

To check the change of width solely from this list, suppose the term with seed $a\in[e]^m$ and function $f:[\kappa]^m\to V_\kappa$ gives $z\in H_e$ at the smaller length $e<d$. Take
$$
      X=\{\langle x,f(x)\rangle:x\in[\kappa]^m\}\subseteq V_\kappa .
$$
The pair $\langle a,z\rangle$ belongs to $H_e$. Its common test with $X$ transfers the evaluation to $d$. This uses only the internal bounded quotients. External wellfoundedness of the initial ultrapowers follows from the closure of $M$ and internal simultaneous realization.

## Realizing a countable part of an iteration

Suppose an iteration has a first illfounded terminal quotient. A countable elementary hull of a high rank of $W$ contains the entire set diagram as one object and a descending list in the terminal relation. Each index in the hull brings its diagram structure with it. Build elementary maps of the hull pieces into $M$ in the actual order of these indices.

At a successor, the earlier elementary map sends the used extender to an internally certified extender in $M$. This new extender has the simultaneous realization property externally. Every countable list of its component tests belongs to $M$, by closure of $M$. Apply the property to the images of the positive tests in the hull. To check one formula of the successor diagram, form the joint support of the finitely many representing functions and its truth set in the preceding structure. That truth set belongs to the hull by definability. Testing it or its complement proves that evaluation at the chosen assignment is elementary. Constants give compatibility with the map on the preceding structure. At a limit, take representatives at earlier indices in the hull and compare any two in a common later piece of the hull. These operations require only elementary maps on the hull pieces. They give an actual descent inside $M$ at the terminal piece, which is impossible.

This argument permits external schedules and internal full extenders even if they were not specified individually at the beginning. It does not require external countable completeness at every stage. In fact a critical point at a limit stage of cofinality $\omega$ has an external cofinal sequence by continuity. The final segments along this sequence show why the stronger hypothesis cannot be assumed.

## Why the individual slot labels suffice

Write $i_\xi$ for the maps from the original $M$ along a fixed schedule of lengths $d_\xi\in\{\theta_*,\Theta\}$. If $w\in H_{d_\xi}^M$, take a one-step representation of $w$ by a function $G$ to the critical rank and a tuple $a$ of ground labels. Applying $i_\xi$ to the bounded collapse test gives
$$
                     i_\xi(w)=i_{\xi+1}(G)(i_\xi(a)).
$$
The left side is the object already present in the source at stage $\xi$. Its value is recovered by the successor collapse, and its rank is below the next critical point. This applies to all $E_\nu$ at both lengths and to $F$ at a full slot. The code of a prescribed condition of hereditary size below the length works in exactly the same calculation.

For ChH the rank of $F$ in $M$ is below $\theta_*+\omega$. Its finite tuples are below $\theta_*$ and its component ultrafilters on finite powers of $\kappa$ have rank below $\kappa+\omega$. The first full ultrapower captures $H_\Theta^M$, including all witnesses to failures of inaccessibility through $\theta_*+\omega$. Its image of $\kappa$ is inaccessible and at least $\Theta$. Thus $F$ has rank below the next inaccessible above $\kappa$ there. The bounded calculation transfers to any full slot, and later steps fix the parameters and preserve the assertion by elementarity.

At a successor step consider a seed ordinal $\beta<i_\xi(d_\xi)$, possibly outside the pointwise image of the shorter alphabet. By induction $\beta=i_\xi(g)(u)$ for a finite tuple of previously supplied seeds. Truncate $g$ to values below $d_\xi$, with default zero. Since its domain is a finite power of $\kappa$, its new range is bounded in $d_\xi$ and $g$ belongs to $H_{d_\xi}^M$. Apply the displayed equality to this very function and evaluate at $u$, which is fixed at the successor. This expresses $\beta$ with genuine original slot labels. Doing this for each coordinate of a tuple and composing functions proves the induction for every ultrapower term. The proof at a limit uses a single earlier representative.

For two used slots $\xi<\eta$ with joint ground labels $a,b$, the test of a formula on finitely many expressions, combined into one ground matrix $R$, is
$$
       \{x:\{y:R(x,y)\}\in E(d_\eta)_b\}\in E(d_\xi)_a.
$$
Indeed at stage $\eta$ the earlier seeds are fixed and the component at $i_\eta(b)$ is the image of the ground component. This gives the inner test first. The induction for more slots is identical, keeping repeated coordinates by projections. Raising the length of a slot preserves its component for every tuple already allowed there. Thus any increasing slot map that respects the bounds gives an elementary map with the asserted range.

A countable list in a successor of an externally countably closed stage has representatives whose function list is in that stage. The image of this list gives the required functions. Its seed list belongs to the preceding hereditary segment because of the internal cofinality of the cut. It survives as the original list in the successor. This proves external countable closure for finite iterates. Under a slot map the sequence of preimages can be mapped as a single argument, since the map fixes the natural numbers.

## The formal limit and image components

At the formal limit take equality and membership of terms by the finite tests. For any given tuple these agree with the truth computed at a sufficiently late set stage. The existential test gives a term witness at that stage. The critical sequence for the full schedule is increasing, continuous and unbounded. Every ordinal therefore lies below the critical point at some set stage and is fixed thereafter. For a set $B$ of indices, terms on those indices form the image of the iteration on their order type. Restricting some of their alphabets corresponds to taking the mixed iteration instead. In both cases the trace below the formal top uses just the functions into $\kappa$, by truncation. The slots chosen from the ordinals are arguments. The ground data of the expressions, even for countable lists of them, form a set of labels.

For a retained extender $L$ on $\mu$ of cardinal length $d$ and a further iteration $k$ fixing $\mu$ as in ChA:copy, the component assertion means that every seed below $k(d)$ is generated from the image labels. Here is the substitution in detail. At a step below $\mu$ the new seed coordinates are all below $\mu$, while the current support cut has cofinality above $\mu$. The function representing a new member of the hereditary segment then belongs to the previous such segment. At an upper step the no-measurable interval puts the critical point above that segment. Induction and composition give $\beta=k(g)(u)$ for every $\beta<k(d)$, where $u$ is a finite tuple below $\mu$ and $g$ has a finite power of $\mu$ as domain and takes values below $d$. Such a $g$ is itself captured. If $g=i_L(G)(a)$ then
$$
                  \beta=i_{k(L)}(k(G))(k(a))(u).
$$
The tuple $u$ is fixed by $i_{k(L)}$, so can be built into the representing function. This proves the generation assertion without identifying a moved set with its pointwise image.
