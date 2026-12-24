# The chart construction and its last limit

These are working notes for **Charts and a tower of Prikry extensions** in [the paper](../manuscript/sequence-hod.pdf). The construction starts from *Coding a rank into the Chang model*, draft of 14 December 2026, §§2–3, specifically Theorem 2.1, Lemma 2.2, Remark 2.3 and Lemmas 3.1–3.2. We give the proofs in the paper. These notes isolate the finite compatibility calculation, the ground tables for the preservation proof and the distinction between two choice extensions. The [application inventory](ApA-ledger.md) lists the hypotheses at each use.

## How much of the code matters to forcing?

Take $D\subseteq N\subseteq D[G]$ with $D$ satisfying ZFC and unbounded measurability, $G$ set generic, and $N$ satisfying ZF, DC and SVC. Assume in $N$ a surjection from $J^\omega$ to $V_\kappa$. There are two tasks.

1. Present the quotient of the streams by equality of values, with its membership relation. Tagging interleaved pairs gives one set $X$. In the order with two terminal markers per finite string, a word is determined by the intervals between the markers of its prefixes. The marker colours determine length and sign. Within one colour each marker has an index in the fixed lexicographic wellorder, so the markers need no enumeration of $X$.
2. Supply a directed family of assignments covering all permitted countable choices of positions up to finitely many columns. This part uses no comparison between the rates attached to different labels.

For the second task consider a positive row capacity $c_z(n)$ for each label, requiring $|s_n\cap I_z|/c_z(n)\to0$ with each $s_n$ finite. For a list $(s^j:j<\omega)$ there is a list of all used labels by reading the finite ordered rows. Put

$$
 h(m,n)=\max_{z\ \text{among the first }m}
             \frac{\left|I_z\cap\bigcup_{j<m}s^j_n\right|}{c_z(n)}
$$

with the empty maximum taken as zero. For fixed positive $m$, the maximum tends to zero by summing finitely many null sequences. Thus the largest $m\le n$ with $m h(m,n)\le1$ tends to infinity, allowing $m=0$ by default. For each fixed used label the resulting union has ratio bounded eventually by the reciprocal of this chosen $m$. For each fixed $j$ it eventually contains the entire row of $s^j$. This is the directedness needed in ApA:ideal. The specific capacities $n^{d(z)}$ matter to recognition of the order. The tower uses only finite rows, common endpoints and increase modulo finite.

## Which ground has closure?

The order $\mathbb C$ is a fixed set of $N$, the countable partial maps from $\omega_1^N$ into a transitive $Z$ containing all the data and an SVC witness. A countable chain of refinements **in $N$** has a union there. DC suffices to build such a chain deciding the entries of a name for a list of elements of an old set. Taking a generic $K$ over $D[G]$ therefore gives no such new lists over $N$ in $E=N[K]$. This uses the inclusion of the dense sets of $N$ among those of $D[G]$ for a fixed order. The same order need not be closed in $D[G]$.

The generic union enumerates $Z$. Every old set becomes wellorderable by the SVC maps, hence so does each set of immediate subnames of a name. Least representatives give Choice in $E$. The family of charts in $N$ is enumerated in length $\omega_1^E=\omega_1^N$. At any countable stage of constructing the cofinal family, the earlier charts listed as a countable sequence belong as a list to $N$. Thus ApA:ideal supplies a bound there. The resulting family is constructed in $E$. Requiring its whole enumeration to belong to $N$ would be stronger.

One can now choose a high normal measure in $D$. To see the order of the bounds, take a $D$-name for the fixed $\mathbb C$ and restrict the first forcing as necessary. In $D$ bound the size of the Boolean completion of the composite forcing. In $E$ bound the sizes of $\mathbb C$, the positions, the data and the family. These are ordinal bounds in models with common ordinals. The intermediate choice model $E$ between $D$ and $D[G][K]$ is given by a complete subalgebra, by A:intermediate(4). At a measurable $a$ of $D$ above the bounds, A:small applies to this subalgebra. Every large set in $E$ contains an old reservoir in the normal measure $F$ of $D$. Thus $Q_0$, computed in $D$, is dense in the ordinary Prikry order $Q$ in $E$. No use of the intermediate choice theorem with $N$ in place of $E$ is involved.

## Recovering the finite witness directly

At stage $i$ the Boolean algebra $B_i$ is a product of cones of the completion of $Q$. A generic selects one coordinate $d$ and then gives a Prikry sequence through its cone. The dense conditions have the form $(d,s,A)$, where $s$ is a finite increasing stem and $A$ a reservoir. Once $d$ is fixed, two conditions with the same stem have a common extension by intersecting reservoirs.

For the complete embedding $e_{ij}:B_i\to B_j$, put

$$
 \pi_{ij}(b)=\bigwedge\{x:b\le e_{ij}(x)\}.
$$

Then $\pi_{ij}(b)\le x$ if and only if $b\le e_{ij}(x)$. The forward implication uses preservation of arbitrary meets, and the reverse is by definition. This gives two calculations.

* $\pi_{ij}(\bigvee_\alpha b_\alpha)=\bigvee_\alpha\pi_{ij}(b_\alpha)$, by comparing all upper bounds. A generic containing the left hand side contains a summand on the right for any ground-indexed family, using a refining maximal antichain.
* $b\wedge e_{ij}(x)=0$ if and only if $b\le e_{ij}(\neg x)$, hence if and only if $\pi_{ij}(b)\wedge x=0$.

Fix an earlier generic $G_i$ and a target dense condition $b^*$ at stage $j>i$ with $\pi_{ij}(b^*)\in G_i$. Suppose $b^*$ has settled the projected coordinate, a column $m$ from which projection means restriction on the smaller chart, and the projected prefix before $m$. The first calculation allows finding such a refinement from any condition whose projection lies in $G_i$. The decisions about the coordinate and prefix hold of $G_i$ itself, since the image under $e_{ij}$ of each such decision bounds $b^*$.

Use a later chart and a sequence $q$ agreeing eventually with the assignment $v_i$ of $G_i$. For sufficiently large $k$ we intend to use the restriction of $q$ on the $j$-chart from column $k$. The prefix still has to extend the target stem, use its reservoir, match the values of $v_i$ in columns $m$ through $k-1$ and end below $q(l_k)$. To see all requirements simultaneously, choose $x\in G_i$ with stem through the first position $l_k$ of column $k$. The second calculation gives

$$
                         b^*\wedge e_{ij}(x)>0 .
$$

Take a dense condition below this meet with a stem through $l_k$. The stem itself is in the ground, and it has the prescribed entries on the common positions from column $m$ through $l_k$. In particular its value at $l_k$ equals $v_i(l_k)=q(l_k)$. Its proper prefix before $l_k$ witnesses the finite requirements. This confines the witness to a finite tuple of ground ordinals even though the two generics being compared need not belong to the ground together.

Any prefix satisfying the requirements gives a valid splice. The later tail is an infinite subsequence, eventually in each reservoir and cofinal because it includes every late endpoint. The seam is strictly increasing and the entire sequence meets $b^*$. The projection agrees with $G_i$ before $m$ by the decisions, from $m$ through $k-1$ by construction, and from $k$ onward by eventual agreement. Equality also holds on the chosen coordinate. These data determine the full filter.

At a countable limit $\delta$ start at the stage to be protected. Follow a cofinal chain of stages of order type $\omega$ by this construction in $E[q]$ for $q$ on $S_\delta$. The initial stage is realized by using a finite prefix from the first $\omega$ points of the required reservoir, bounded below $a$ in $E$. For intervening stages take inverse images. Each intervening assignment is eventually correct by comparing with a single later chain member, so there is no intersection of countably many eventuality bounds. The truth lemma gives a coordinate at $\delta$ on which the protected Boolean condition has positive image. This proves injectivity of the maps at $\delta$.

## A single decision table for each step of the last limit

At the union of all $\omega_1$ stages an arbitrary countable set of deciding conditions cannot yet be assumed bounded in stage. The order of the proof is important. We first rule out any condition $p$ forcing a cofinal function $\dot f:\omega\to\omega_1^E$. Only then do we bound the deciding conditions for an arbitrary stream.

In the dense order with stage recorded let $D_n$ consist of extensions of $p$ deciding $\dot f(n)$ and all conditions incompatible with $p$. The selection mechanism can be prepared entirely in $E$ before taking the hull. For $i,i_0<\omega_1^E$, use as one record a condition $b\in D_n$ at a stage $j>\max(i,i_0)$, a refinement $b^*$ at $j$ making the finite decisions for projection to $i$, and the decisions. In a ground wellorder of the records put

$$
              y_t=\pi_{ij}(b^*),\qquad
              z_t=y_t\wedge\neg\bigvee_{u<t}y_u .
$$

For each positive $x\in B_i$ there is a record with $0<y_t\le x$. Move to a stage above both bounds, refine into $D_n$ and then make the projection decisions. Thus the $y_t$ have join one. The identity of joins for the $y$ and $z$ lists follows by induction on initial segments. At a successor the removed part of the new $y_t$ is below the previous join, and limits are automatic. The nonzero $z_t$ are pairwise disjoint. Hence a generic selects exactly one record by this maximal antichain.

In $E$ take a sufficiently large regular $\Theta$ and a countable elementary substructure $W_0$ of the expanded $H_\Theta^E$ with the wellorder, forcing data and the table array. Take $\delta=W_0\cap\omega_1^E$. There are countably many least-witness terms with parameters from $W_0$. For each term on increasing tuples from $a$, use its value below $\omega_1^E$ or a default zero as colour. Homogeneity applies since there are fewer than $a$ colours. The unique colour obtained on a set in $F_E$ belongs to $W_0$ by elementarity. For this step the graph of each fixed term is described by a formula in the expanded ground structure and the quantifiers over tuples and reservoirs are genuine there. No code for the truth predicate of that structure is required in $W_0$.

Take a common homogeneous $A_0\in F_E$ by countable intersection. For a Prikry generic $q$ through the empty stem and $A_0$, the hull $H$ of $W_0\cup\operatorname{ran}(q)$, computed with the same functions, has $H\cap\omega_1^E=\delta$. Terms with repeated or reordered arguments are handled by a term on a sorted tuple without repetitions. The hull is allowed to be new.

Suppose the coordinate of $G_i$ and the individual entries of its sequence are in $H$. Some condition of $G_i$ is below the selected $z_t$. Its stem is a finite tuple from $H$. Among all conditions with that coordinate and stem, the assertion that some reservoir puts the condition below $z_u$ determines $u$ uniquely by compatibility. All parameters of this uniqueness test lie in $H$, once $n,i,i_0$ are given there. Thus $t\in H$, even if this particular reservoir is outside $H$. In particular $j<\delta$.

The finite witness calculation now has a second use. $S_\delta$ itself need not be a parameter in $H$. The finite requirements involve only $S_i,S_j$, the finite decisions and data of $b^*$, finitely many entries of $v_i$, the integer $k$, and the single ordinal $q(l_k)$. All are in $H$. A ground witness exists by the meet calculation, hence a witness in $H$ by elementarity. The resulting $G_j$ again has its coordinate and each entry in $H$.

Running the steps along bounds cofinal in $\delta$ meets $D_n$ at stage $j<\delta$ for each $n$. Projection preserves $p$, so the incompatible alternative is excluded. The chosen decision is below $\delta$ by the ground decision table in $H$. There is one $Q$-condition forcing the coded earlier filters to certify all these facts, by the truth lemma for the single assertion quantified over $n<\omega$. This is an assertion about the ground sets of decisions in those filters. It does not evaluate a final forcing name in a shorter extension. The unit of the corresponding cone at $\delta$ lies below the joins of the indicated earlier Boolean decisions. Completeness of the embeddings into the final completion makes that unit a bound for $\dot f$ below $\delta$.

## Three different preservation statements

1. The ordinary order $Q$ over $E$ preserves all cardinals and adds no bounded subsets of $a$, by A:prikry. The finite-tuple homogeneity used in the hull follows by first taking the large colour in the last coordinate of each section, then homogenizing the shorter tuples and intersecting the selected sections diagonally.
2. The tower preserves $\omega_1$ but makes $|a|=\omega_1$. Above any condition at $i$ one may prescribe the first point at a later stage $j$. In the finite fill at $i$ simply wait beyond that point before reading the tail. Thus for each $\xi<a$ the dense demand that some $q_j$ start at $\xi$ is met. Only in the individual extensions $E[q]$ do we use cardinal preservation at $a$.
3. In the final universe every stream has its entries decided at stages bounded below $\omega_1$ by (2). A single stage above these conditions recovers the whole sequence by the ground decision table and its projected filters. For $Z_0\in N$ of $E$-size less than $a$, code a list by indices in a fixed $E$-enumeration. The indices are in some $E[q_i]$ by stream capture, hence in $E$ by (1), and the list is in $N$ by the closure calculation.

For a true $p$, the fixed orders $\mathbb C,Q_0$ give $E[p]=N[p][K]$ and $N[p]\cap N[K]=N$ by mutual genericity. The rank $V_a$ in $E[p]$ is the old $V_a^E$ by (1) and ground inaccessibility. Intersection gives $V_a^{N[p]}=V_a^N$. To descend any ordinal stream from $E[q_i]$ to $N[q_i]$, use a $\mathbb C$-name over $N[q_i]$ and choose deciding conditions $k_n\in K$ in the final universe. Apply (3) with $Z_0=\mathbb C$ to put the entire list of conditions in $N$. The forcing relation in $N[q_i]$ then recovers the stream. This avoids assuming that $\mathbb C$ is countably closed after Prikry forcing.

The rank assertion concerns each $N[p]$. It gives no corresponding equality between the full ranks of the final universe and $N$. The upper bound for the Chang model needs the interpretation of the hierarchy in ApB:tables, and reconstruction of the code uses the separate finite-test hypothesis.
