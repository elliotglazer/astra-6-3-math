# Generic filters for the term models

This note expands the finite insertions and the genericity test in [the manuscript](../manuscript/sequence-hod.pdf). The [ledger](ChG-ledger.md) indexes the assertions. The source calculations for the supports are in [ChA](ChA-notes.md), those for the bare records in [ChB](ChB-notes.md), the open dense support test in [ChF](ChF-notes.md), and the quotient and guide properties in [ChQ](ChQ-notes.md).

## ChG01–ChG03. The three orders and the auxiliary forcing

Use a countable ordinal $\zeta$, including the possible case $\zeta=0$. A list $\vec d$ of length $\zeta$ specifies full slots $d_\gamma=\Theta$ and restricted slots $d_\gamma=\theta_*$. It is fixed throughout each calculation. All lists of this kind belong to the original $M$ by countable closure. The orders $P,Q$ in $M$ use the preliminary extender at each column. Their first components, measures and equivalences are unchanged when $\vec d$ changes. The guides form the third order $R$, where the bound on $b_\gamma$ depends on $d_\gamma$. The two orders on which we take generics are $R$ over $M$ and $j(Q)$ over the mixed iterate $N$.

Let $j_\gamma=i_\gamma^{\vec d}$ and $j_{\gamma\tau}=i_{\gamma\tau}^{\vec d}$ be the iteration maps. Write $j=j_\zeta$, $\kappa_\gamma=j_\gamma(\kappa)$ and $\Lambda=j(\kappa)$. Every element of $N$ has a finite representation

$$
                    j(f)\bigl((j_{\gamma_l}(\beta_l))_{l<m}\bigr),
          \qquad \kappa\le\beta_l<d_{\gamma_l},\quad\gamma_l<\zeta .
$$

Each argument lies below $\Lambda$. We use a constant term when $m=0$. By ChA:terms the function can be made total on $\kappa^m$ with outputs in any nonempty $Z$ in $M$ when the value of the term belongs to $j(Z)$. Replace missing outputs or those outside $Z$ by a fixed member of $Z$ before applying $j$.

Use the ambient forcing of countable partial maps $\omega_1\to M$ with stronger conditions extending weaker ones. The union of a descending sequence is a condition. Below any condition forcing that a name is a countable list of ordinals, decide one term at each stage, then take a common lower bound. The set of conditions deciding the entire list as a particular old list is dense below the original condition. Thus the forcing preserves $\omega_1$ and adds no countable lists of old objects, using old wellorders. For each ordinal below $\omega_1$ the conditions with that ordinal in the domain are dense. For each member of $M$ the conditions having it as a value are dense, since a countable domain misses some input. The resulting surjection suffices to list the dense subsets of $R$ in $M$ in length $\omega_1$. This count is external. No preservation of higher ambient cardinals is involved.

The original set model is still closed under ambient countable lists. For a descending list of guides of countable length this puts the entire list in $M$, and the countable closure of $R$ in ChQ:guides gives a lower bound there. At a countable limit it suffices to use a cofinal subsequence. Build an $M$-generic $H$ through a prescribed guide by a descending chain meeting the listed dense sets. The same closure argument gives two useful facts about an arbitrary $M$-generic $H$.

* Given $(x_n:n<\omega)$ in $H$, a dense set in $M$ consists of guides below every $x_n$ or incompatible with some $x_n$. Starting at any guide, take successive common refinements as long as possible. A failure already gives the second alternative, and a successful construction has a lower bound giving the first. The generic meets this dense set on the first side.
* Given $x\in H$ and a dense set $Z$ in $M$, the members of $Z$ below $x$ together with all guides incompatible with $x$ form a dense set in $M$. Thus an actual member of $H\cap Z$ can be taken below $x$, even when $Z$ is not downward closed.

## ChG04–ChG06. A single seed and a finite family of points

Fix a guide $([s],b)$ and a pure representative $s$ with principal record $T$. At column $\gamma$ its largest assignment is $a=a^T_{\gamma+1,\gamma}$. Let $z$ code all of $T\uparrow\gamma$ except the values of the assignments in column $\gamma$. Include in $z$ the domains and their enumerations in every row, all earlier live assignments, the earlier profile and the retained explicit functions. ChB:T2 puts this one parameter in $H_{\Lambda_\gamma^+}^M$. Here $\Lambda_\gamma$ is the preliminary profile bound, whereas $\Lambda=j(\kappa)$ is the terminal critical point.

Let $r(u,z)$ restore the deleted entries by restricting $u$ to their indicated domains. The two records for the test are

$$
                    T\uparrow\gamma=r(a,z),\qquad
                    w_\gamma=r(b_\gamma,z).
$$

The bound on $a$ is $\theta_\gamma$, the bound on $b_\gamma$ is $d_\gamma$, and each has domain of size at most $\kappa$. Cofinality in $M$ ensures that their ranges are bounded in the respective lengths. Thus $w_\gamma\in H_{d_\gamma}^M$. In particular $w_\gamma$ involves no $b_\nu$ for $\nu<\gamma$.

To see the membership test in detail, form in $M$ the subset of $V_\kappa$ consisting of pairs for which the restoration succeeds and has value in $A_\gamma$. The operation is finite tuple manipulation and restriction on coded data. In the preliminary ultrapower the pair $(a,z)$ passes the moved test by the principal measure requirement. The guide's budget gives equality at depth zero, and ChQ:types with the agreement across alphabets gives the same positive test at $(b_\gamma,z)$ in the actual one-step ultrapower. This is exactly $w_\gamma\in J(A_\gamma)$ for the one-step map $J$ at $d_\gamma$. One uses $A_\gamma$ as the set being tested. Including it or its moved image in the fixed parameter is unnecessary.

The bounded ultrapower calculation of ChA:retain applies to this membership and to the value $w_\gamma$. Applying $j_\gamma$ gives membership in $j_{\gamma+1}(A_\gamma)$. Consequently

$$
               v_\gamma=j_\gamma(w_\gamma)\in j(A_\gamma),\qquad
               \lambda_{v_\gamma}=\kappa_\gamma .
$$

All maps after the one-step calculation fix $v_\gamma$ by its rank below $\kappa_{\gamma+1}$. If $w_\gamma=J(g)(a_0)$ for a finite tuple of seed labels $a_0$, then $v_\gamma=j(g)(j_\gamma(a_0))$. Thus this record has a term on the single column $\gamma$.

For finite $e\subseteq\zeta$ start with $j(s)$ and insert the $v_\gamma$ in decreasing order. They meet the simultaneous tests of ChB:T4. When the current least tip is $\tau$, the candidate for the next lower $\gamma$ is $v_\gamma\downarrow\tau$. The projection rule in ChB:T5 gives exactly this point because its critical point is less than $\kappa_\tau$, and successive projections reduce to projection at the smallest ceiling reached. The principal record in this lower block is

$$
                      j_\tau((T\uparrow\tau)\downarrow\tau).
$$

For $\tau=\zeta$ this is $j(T)$. For $\tau<\zeta$, projecting $w_\tau$ to ceiling $\tau$ removes every changed assignment of its open column. No lower tip has been selected at this stage. The condition after all insertions is $L_e(s,b)$. It is computed in $N$ by a finite definable operation from $j(s)$, the image forcing data, fixed indices and the indicated points. The same holds for its quotient class. Substitution of the one-column terms therefore gives representations on $e$ for both. The empty set uses no points and gives $j(s)$ itself.

## ChG07–ChG10. Domain calculation and changes of lift

Suppose $\gamma<\tau$ are consecutive in $e\cup\{\zeta\}$. For every common assignment cell $(\mu,\nu)$ with $\nu\le\gamma$ and $\nu<\mu\le\tau$, let $D$ be the original domain and $c$ its chosen enumeration. The two images have enumerations $j_\tau(c)$ and $j_\gamma(c)$. Their comparison uses exactly the indices below the length of $j_\gamma(c)$. This is the old length when $D$ had size below $\kappa$, and is $\kappa_\gamma$ otherwise. In particular these indices are fixed by $j_{\gamma\tau}$. Thus the partial map is

$$
            j_{\gamma\tau}(\xi')\longmapsto\xi'
                    \quad(\xi'\in j_\gamma(D)),
$$

undefined on the remaining part of $j_\tau(D)$. Only the enumerations are used in the target. No assertion that the transition embedding belongs to that model is needed.

For three tips $\alpha<\gamma<\tau<\zeta$, an input $\xi\in D^T_{\zeta\alpha}$ first goes from $j(\xi)$ to $j_\tau(\xi)$, then to $j_\gamma(\xi)$, then to $j_\alpha(\xi)$. The first two transfers in this column give references. The last reads $j_\alpha(b_\alpha)(j_\alpha(\xi))=j_\alpha(b_\alpha(\xi))$. The required domains at the intermediate rows contain the transferred inputs by nesting in the original tableau. Normalization propagates the literal to the top. Each additional tip between $\zeta$ and $\alpha$ inserts one more such reference. Tips below $\alpha$ do not affect the literal. This gives the reading for every finite set containing $\alpha$.

Consider a direct change of the guide, witnessed by $s'\le^*s$ and extension throughout $b'_\gamma\supseteq b_\gamma$. The new points extend the old ones on live assignments by the raw comparison and on open assignments by the guides. Their function entries likewise extend. For old and new domains $D\subseteq D'$ the equality

$$
    j_{\gamma\tau}''j_\gamma(D')\cap j_\tau(D)
                         =j_{\gamma\tau}''j_\gamma(D)
$$

follows by testing membership at $j_{\gamma\tau}(\xi')$. It shows that the domain maps of the new points extend those of the original points in the precise sense of ChB:D. This includes every previously undefined input and every common cell, also those with $\mu\le\gamma$. Thus at each descending insertion the specified old point is an eligible witness. By ChB:T7 any such witness gives a direct comparison of the resulting conditions. Induction gives $L_e(s',b')\le^* L_e(s,b)$.

For a change of representative only, $b$ is unchanged. At a sampled height $\gamma$ the open assignments of the new and old points are literally equal in all rows. The lower assignments agree in their required finite types by the matching of the representatives. This comparison transfers to $N$ because all relevant lower data and code functions have hereditary size below $j_\gamma(d_\gamma)$ in the model of stage $\gamma$, and that part is retained with agreement. The budget and column indices are countable objects fixed by the maps. All transferred enumerations match. The lower sample families therefore match after projection and cutoff, and the upper ones match after conversion. Each literal uses precisely the unchanged open value. Each pointer uses precisely the unchanged transferred input. Normalization yields the same substitutions. Hence the quotient class of the lift is unchanged. Together with the direct case this treats every finite path generating the guide order.

Finally let $e\subseteq e'$ be finite. Start with the descending computation for $e'$ and preserve all point labels. In the adjacent swap of two ordered points at heights $i<k$, taking $k$ first uses the projection of the lower point through $k$. Taking $i$ first uses the conversion of the higher point by the lower one. In both calculations the lower and middle blocks agree by the projection and cutoff rules. Higher records agree after normalization by composition of domain maps, including their undefined parts. This is the interchange of ChB:T6. The identity on every remaining sampled record allows the rest of the labelled insertions to continue unchanged. Move all labels from $e$ to the beginning preserving their own descending order. The resulting computation starts with $L_e(s,b)$, proving literal refinement on enlarging the finite set.

## ChG11–ChG14. Genericity, cofinality and recovering lists

Generate $G$ by taking the upward closure of the quotient images of the lifts from $H$. For two lifts refine the guides and take the union of their finite supports below the top. The preceding three comparisons give a common stronger lift. In particular $G$ is a filter. For any $p\in G$, take an initial lift below $p$. All finite enlargements with the same guide still refine $p$. This yields the literal refinements of ChG:generic used in [ChD](ChD-notes.md).

For an open dense $D$ in $N$ on $j(Q)$, represent it by $j(f)$ on the prescribed arguments, with every $f(y)$ open dense on $Q$. Here use as default all of $Q$. Establish the arguments by finitely many guide coordinates in $H$ using ChQ:guides. For their input indices $\xi_l$ put

$$
          \dot y=(\dot h_{\zeta,\gamma_l}(\xi_l))_{l<m}.
$$

This is a tuple of names in $M$ for ordinals below $\kappa$. The single raw test in $M$ is

$$
    X=\{t\in P:\exists y\in\kappa^m\
             ([t]\Vdash_Q\dot y=\check y\ \land\ [t]\in f(y))\}.
$$

To refine $t_0$ into $X$, first decide the tuple below $[t_0]$ in $Q$, then pass to the open dense set at this value. Lift the result to a raw refinement by ChQ:projection. Its class is stronger than the chosen quotient condition, so still meets both tests. Both persist on strengthening. ChF:prikry at a pure starting condition now gives direct density of the pure representatives $s$ for which there is a finite $a$ below $\zeta$ such that every $t\le s$ with $a\subseteq d(t)$ lies in $X$.

Apply ChQ:guides to this direct dense family. Choose a guide in $H$ with such a representative and already below the establishing guide, using the second genericity observation in ChG01–ChG03. This order of choice is important. The test uses the raw relation $t\le s$. We select a representative with the test on the guide we actually use. We never infer a raw comparison from an arbitrary quotient refinement.

Take a finite $e$ including $a$ and all argument columns. Its lift refines $j(s)$ with the required tips. It therefore belongs to $j(X)$ by elementarity. The tuple decided by its class is exactly the tuple in the representation of $D$, since each argument column was exposed. Thus this class belongs to $D\cap G$. For arbitrary dense sets first take their downward closures and use upward closure of the filter.

Now choose an ambient countable list of elements of $N$. Use Choice for a list of finite representations. Each occurring seed pair can be established somewhere by a guide in $H$. The first genericity observation gives a single guide establishing all at once. Each pair $(\gamma,\beta)$ established at $\xi$ yields the equality

$$
                     h_{\zeta,\gamma}^G(j(\xi))=j_\gamma(\beta)
$$

from the lift at $\{\gamma\}$. The ground functions, column numbers and chosen inputs form a countable list in $M$. Its image under $j$ has the same indexing. Evaluating at the indicated arguments recovers the original list in $N[G]$. No membership of $H$ in $N[G]$ is used.

## ChG15–ChG17. Enlarging the lengths

Use primes for the enlarged iteration and the corresponding guides. For the elementary term map $k:N\to N'$ of ChA:maps, $k\circ j=j'$ and $k(j_\gamma(w_\gamma))=j'_\gamma(w_\gamma)$ since $w_\gamma\in H_{d_\gamma}^M$. The preliminary forcing and all individual old guide pairs are available with the larger widths by ChQ:guides. Consequently

$$
                     k(L_e(s,b))=L'_e(s,b).
$$

Indeed all insertions in this identity are given by the same finite recipe on corresponding records. If $p\in G$, choose one lift below it. For every enlarged guide generic containing its guide the enlarged lift has class refining $k(p)$, so $k(p)\in G'$. For countably many such $p$ take one stronger guide in $H$. The original finite sets may be used separately with this stronger guide. There is no need to expose their union as a condition.

For a countable list of terms, use the names built from the single establishing guide. A name for each term can be constructed in $M$ by taking a maximal antichain deciding the associated finite tuple of $h$ values, using a default if the representing function is undefined. On each antichain member mix in the corresponding check value of the ground function. All the choices for this countable list can be made in $M$. Evaluation in each target gives the corresponding term values for every guide generic containing that guide.

To transfer a test on these data, form one sentence in the forcing language over $M$ with those names and any needed ground parameters. Apply ChQ:decision and ChQ:guides to choose a stronger guide whose representative has quotient class deciding the sentence. When starting in $H$, the representative can again be chosen on a stronger guide in $H$. In either system the image of its class belongs to the generic by the empty lift. The images of the decision give the same answer by the forcing theorem. An establishing guide fixes the designated arguments. The further decision is what fixes the answer to the stated test. This procedure does not assume a simultaneous lifting of the whole filter to the enlarged system.
