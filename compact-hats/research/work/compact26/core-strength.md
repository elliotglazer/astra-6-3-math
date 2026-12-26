# An alternative core model argument at ordinal strength

Write $S(\kappa)$ for $(\kappa+\omega+3)$-strength in the ordinal sense. A set extender gives the elementary embedding $j:V\to M$ with critical point $\kappa$, $j(\kappa)>\kappa+\omega+3$ and $V_{\kappa+\omega+3}\subseteq M$. This research note gives an argument for
\[
\operatorname{Con}(\mathsf{ZFC}+\exists\kappa\,S(\kappa))
\ \Longrightarrow\
\operatorname{Con}(\mathsf{ZFC}+\mathsf{GCH}+\exists\kappa\,S(\kappa)).
\]
It is independent of the forcing preparation. It uses standard premouse comparison results, with the additional thick-hull argument below. I do not know a single published theorem with the exact conclusion in these conventions.

## Indexing

The written form of [Holland, Lemma 2.4](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/weak-indestructibility-and-reflection/E6DD21347BE50D878C903F4A54E9D0BB) does not give this directly. For example, under GCH an extender with only $\kappa+\omega+3$ ordinal indices yields at most $\kappa^+$ ordinals below $j(\kappa)$ by counting representatives. Yet a target containing $V_{\kappa+\omega+3}$ would have $j(\kappa)$ above many more cardinals. Also the regular $\mu<\kappa^{+\omega+3}$ in part (3) exclude precisely the endpoint needed if successors are computed correctly. One cannot assume that every restriction of a sequence extender is on the sequence. See [Steel, Definition 2.4 and Remarks 2.5](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=11) for the initial segment axiom.

The abstract of [Schindler, *Iterates of the core model*](https://ivv5hpp.uni-muenster.de/u/rds/V-M.pdf#page=1) indicates a convenient iteration theorem. Its [Corollary 3.1](https://ivv5hpp.uni-muenster.de/u/rds/V-M.pdf#page=12) is stated with a measurable background bound. Instead use [Jensen and Steel, *K without the measurable*](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf), abbreviated JS. We will not need to identify $j\restriction K$ with a class iteration map.

## The initial segment

Assume $S(\kappa)$ and that there is no proper class inner model with a Woodin cardinal. Use the Mitchell–Steel indexing in JS [Theorem 1.1](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=2). Put
\[
B=(\kappa^{+\omega+3})^V,\qquad d=(\kappa^{+\omega+3})^K\le B .
\]
Here the superscripts count cardinal successors. We have
\[
H_B^V=H_B^M,\qquad K|B=K^M|B
\]
including the extender predicates. For the first equality put $X=V_{\kappa+\omega+2}$. It is computed correctly in $M$, every subset of $X$ is in $M$, and $|X|^V\ge(\kappa^{+\omega+2})^V$. A pairing injection on $X$ chosen in $M$ codes all external binary relations on subsets of $X$ into subsets of $X$. Thus all the pointed well-founded relation codes needed for the first equality belong to $M$. Their collapses are correct. They are also of size $<B$ there, since a well-order of a small domain of order type $<B$ is another such relation. Conversely internal smallness persists. For the second equality use the uniform definition of $K|B$ over $L(H_B)$ for any uncountable cardinal $B$, stated on JS page 2 following Theorem 1.1.

Suppose for contradiction that $K$ has no $S(\rho)$ anywhere. Then the following sentence about its extender sequence holds there.

**$(*)$** No extender has critical point $\rho$ and index $\xi$ for which $\rho^{+\omega+3}$ exists and $\xi\ge\rho^{+\omega+3}$.

Indeed such a sequence extender is total by acceptability, since all subsets of the critical point already appear below its index. Its one-step ultrapower of $K$ is well-founded by iterability. By coherence the target agrees with $K$ strictly below $\xi$ and hence contains $H_{\rho^{+\omega+3}}^K$. See [Steel, §§2.2–2.3 and Proposition 3.5](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=10). Here the index is the length of the completed extender. A total sequence extender belongs to $K$ as a set and witnesses measurability of its critical point there. In a GCH model at a measurable $\rho$ we have
\[
 |V_{\rho+\omega+2}|=\rho^{+\omega+2},\qquad
 V_{\rho+\omega+3}\subseteq H_{\rho^{+\omega+3}} .
\]
This gives $S(\rho)$. We use rank inclusion as a subset, without demanding that the entire rank be a member of the same $H$-level.

## Local weasels

Choose a large regular $\tau>\max(B,\omega_3)$ fixed by $j$ and a singular strong limit $\mu>\tau^{++}$ of cofinality $\tau$ such that $j(\mu)=\mu$ and $j(\mu^+)=\mu^+$. Indeed take $\tau=(2^\xi)^+$ with $\xi$ above $\kappa$, $B$ and the size of the index set of the extender. The number of representatives of ordinals below $j(\beta)$ for $\beta<\tau$ is at most $2^\xi$ by finite supports and functions on finite powers of $\kappa$. Continuity at cofinalities $>\kappa$ gives $j(\tau)=\tau$. Take $\mu$ to be the supremum of a strictly increasing continuous beth iteration of length $\tau$ above $\tau^{++}$. The same counting below $\mu$, and $\mu^\kappa=\mu$ for counting below $\mu^+$, give both remaining fixed points. Write $\Omega=\mu^+$. The size hypotheses at the start of JS §4 hold, including $\alpha^\omega<\Omega$ for all $\alpha<\Omega$.

By [JS, proof of Lemma 6.1 and Definition 6.3](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=33), there is a stable collapsing weasel $W$ of height $\Omega$, largest cardinal $\mu$, such that
\[
 W|\tau=K|\tau,\qquad \tau\subseteq\operatorname{Def}W .
\]
Here $\operatorname{Def}W$ is the intersection of the elementary Skolem hulls of all $W$-thick sets. The stack $S(W)$ of JS is just $W$. Recall [JS, Definitions 4.15 and 4.28](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=12). Strongly thick sets are $\tau$-clubs in $\Omega$ whose points have $W$-cofinalities which are not critical points of total-on-$W$ sequence extenders. The witness has such sets.

**Why $W$ satisfies $(*)$.** By weak covering in JS Theorem 1.1, $P=K|\Omega$ is a collapsing weasel with largest cardinal $\mu$. The sentence $(*)$ passes to $P$, since $\Omega$ is a true cardinal of $K$ and the cardinals below it are computed correctly by this initial segment. If $P$ is stable, use $P_0=P$. Otherwise by [JS, Proposition 4.4(1)](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=8) take the stable collapsing weasel $P_0=\operatorname{Ult}(P,U)|\Omega$ via the order-zero measure on $\operatorname{cf}^P\mu$. In the unstable case its critical point is below $\mu$, since sequence extenders require the successor of their critical point to exist. The measure works over $K$ as well, since $P=H_\Omega^K$ contains all subsets of the critical point and all relevant short sequences. The model $P_0$ is the height $\Omega$ segment of the corresponding full iterate of $K$. Indeed every function in $K$ from the critical point into $P$ is in $P$ by regularity of $\Omega$ in $K$. The full iterate satisfies $(*)$ by elementarity and $\Omega$ is still a cardinal there. Thus $P_0$ satisfies $(*)$ in both cases.

By JS Proposition 4.4(2), stable collapsing weasels are stably universal. Their comparison gives a common non-dropping iterate with elementary iteration maps. This is the same use of universality as in [JS, Lemma 4.29](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=18). Hence $W$ and $P_0$ are elementarily equivalent as premice and $W$ satisfies $(*)$. Using a sentence avoids requiring this comparison to fix $\kappa$.

Put $Q=j(W)$. It is another stable collapsing weasel of height $\Omega$ in $V$. Stability is a statement about the premouse. For iterability use the usual absoluteness for 1-small mice. A precise statement is [Siskind, Theorem 2.4](https://arxiv.org/pdf/2501.14076#page=3). For the underlying absoluteness argument see [*A criterion for coarse iterability*, proof of Lemma 2.1](https://ivv5hpp.uni-muenster.de/u/rds/CoarseIterability.pdf#page=4). Here $P$ is a successor-cardinal segment of $K$ below a Woodin and is 1-small. The same holds for $P_0$ and hence for $W$ by the comparison just made. This transfers to $Q$ in $M$, so its iterability there suffices. Also $Q$ satisfies $(*)$ and
\[
 Q|\tau=K^M|\tau,\qquad Q|d=W|d=K|d .
\]
The cardinal $d$ is computed the same in $W$ and $Q$. For $d=B$ use also that $B$ is an actual cardinal.

## Comparison and thick hulls

The ordinal $d$ is a cutpoint in both premice. An extender of index $\ge d$ cannot have critical point $\rho\le\kappa$ by $(*)$. Nor can its critical point lie in $(\kappa,d)$. Such a critical point would have to be inaccessible in the active segment at that index. That segment already contains $K|d$ and below $d$ there are only the indicated successors of $\kappa$ and the singular $\kappa^{+\omega}$ as cardinals above $\kappa$. To see the inaccessibility requirement, the active segment has the successor of its critical point and the ultrapower preserves its subsets of the critical point by coherence and acceptability. A short cofinal sequence is impossible by the critical point property. If it were a successor, applying the ultrapower map to a bijection of the critical point with the power set of its predecessor would give a new subset of the predecessor. See Steel, Definitions 2.3–2.4 and Remarks 2.5.

Compare $W$ and $Q$. Since they agree below the common cutpoint $d$, the iteration maps $i:W\to R$ and $k:Q\to R$ to the common non-dropping iterate fix $\kappa$. This is the above-cutpoint comparison observation used in [Steel, Definition 6.13 and proof of Corollary 6.14](https://math.berkeley.edu/~steel/papers/steel1.pdf#page=59). We only need critical points at least $d$.

There is a $\tau$-club $C$ in $\Omega$ fixed pointwise by $j$. Take the points of cofinality $\tau$ in the club of closure points of $j$ below $\Omega$ and use continuity at those points. On $C$, the tests for strong thickness coincide for $W$ and $Q$. Indeed for $\alpha\in C$, $j(\operatorname{cf}^W\alpha)=\operatorname{cf}^Q\alpha$, and being a critical point of a total sequence extender is preserved and reflected. Consequently each strongly thick set for either weasel, intersected with $C$, is strongly thick for both. Here all thickness tests are in $V$. This also supplies the required thick sets for $Q$. For every common such set $D\subseteq C$ we have
\[
 j''\operatorname{Hull}^W(D)=\operatorname{Hull}^Q(D)
\]
by the canonical Skolem functions, since $j$ fixes the parameters pointwise. Intersect over these $D$ and use injectivity of $j$ to obtain
$j''\operatorname{Def}W=\operatorname{Def}Q$.

By [JS, proof of Lemma 4.29](https://math.berkeley.edu/sites/default/files/bulk_6/knombljune2013.pdf#page=18),
\[
 i''\operatorname{Def}W=\operatorname{Def}R=k''\operatorname{Def}Q .
\]
Thus $i$ and $k\circ j$ induce two isomorphisms of the well-founded extensional hull $\operatorname{Def}W$ onto the same hull $\operatorname{Def}R$. They coincide. But $\kappa\in\operatorname{Def}W$, so
\[
\kappa=i(\kappa)=k(j(\kappa))\ge j(\kappa)>\kappa .
\]
This contradiction proves that $K$ has a witness to the required ordinal strength.

## Scope

For the consistency assertion, if there is a transitive set model of the starting theory, choose one of least ordinal height. It has no internal transitive set model of the same starting theory. If there is none, work in the original universe. Either way a proper class inner model with a Woodin cardinal would yield a transitive set model of the starting theory by cutting it at a Woodin cardinal. There are cardinals strong to all smaller ranks in this Woodin rank. This justifies the anti-large-cardinal case. One can use the usual conservative class-theory formalization, or the set formulation of JS Theorem 1.1 described just after its statement.

The proof gives existence of a witness in the GCH model. It uses $(*)$ as a global sentence and does not identify a particular ordinal as the new witness. It says nothing about the sharpness of this upper bound. The substantive local argument in this note has not had independent review.
