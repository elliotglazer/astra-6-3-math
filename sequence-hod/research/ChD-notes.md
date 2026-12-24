# Supported streams and Chang terms

The proof in [the manuscript](../manuscript/sequence-hod.pdf) uses three orders. The positions in a countable list are ordinal indices of critical points. The ordinal trace of its term hull is an ordered subset of the actual ordinals. The transitive collapse of that hull supplies a third order on which to run a set recursion. The distinctions matter at gaps. A stream can lie in a generic extension even when it uses positions arbitrarily far along the last tail of a gap. Only streams with a common bound in each such tail will be used in the recursion.

These notes expand the proof of ChD. The [claim ledger](ChD-ledger.md) specifies the dependencies. The comparison theorem in ChE supplies the hypothesis of the final implication.

## 1. Positions and cuts

In the choice universe $W$ use the setup of ChA. The model $M$ is a transitive set closed under countable lists of its members in $W$. The full extender $E$ has length $\Theta$ and its restriction $F$ has length $\theta_*$. Both lengths have cofinality $\kappa^+$ in $M$. They exceed all preliminary lengths $\theta_\nu$ for $\nu<\omega_1$. Write $i_\tau:M\to M_\tau$ for the full iteration and $\kappa_\tau=i_\tau(\kappa)$. The increasing continuous sequence of critical points has a position for each ordinal. Use ordinal indices as positions, independently of any cofinality computation about the critical points themselves.

A suitable set $S$ is a countable closed set of indices, closed under taking the predecessor of a successor ordinal and cofinal below each of its members of cofinality $\omega$. Closure includes the supremum for a nonempty set. For the constructions of ChD through ChE require $0\in S$. A successor step of its increasing enumeration leads either to the next ordinal or to a limit of uncountable cofinality. Indeed a nonconsecutive successor ordinal lacks its predecessor, and a point of cofinality $\omega$ cannot lie strictly above a last earlier member of $S$. Limit places are continuous.

Define the completion
$$
 B=\bigcup_{\xi\in S}[\xi,\xi+\omega).
$$
The gaps in this limit suitable list are the intervals from $\xi+\omega$ up to the next member of $S$ when the step leaves a gap, and the final interval starting at $\max S+\omega$. Write $d$ for the head of a gap, the first included point after it, using $\Omega$ at the end. Immediately before the omitted supremum $s=\sup(B\cap d)$ lies a consecutive tail of length $\omega$. For instance, writing the last member of $S$ before $d$ as $\beta+n$ with $\beta$ zero or limit and $n<\omega$, the entire interval $[\beta,\beta+\omega)$ is present by predecessor closure and completion. The omitted supremum is $\beta+\omega$.

Let $u:\zeta\to B$ enumerate $B$. A head $d<\Omega$ marks the cut $u^{-1}(d)$ in the position order, and the final gap marks $\zeta$. Denote their set by $m$. Every marked cut is a limit. Call $a\subseteq\zeta$ small if
$$
                      \forall c\in m\quad \sup(a\cap c)<c.
$$
Finite sets are small, and finite unions of small sets are small. This condition allows infinitely many positions across different tails. It asks for a separate bound in each one.

For every small $a$ choose in each final tail a successor $b_d$ past the used positions of that tail. Delete the positions from $b_d$ up to $d$, keeping $d$ if it is internal. The retained set contains $u[a]$. It contains the predecessors it needs since the removed tail runs directly up to an omitted limit. No omitted supremum is a limit of retained points because only a finite initial interval of its own final tail was kept. A point strictly inside a gap is not approached from below by the original list, and every deleted position in a tail is a successor. Thus the retained set is closed. If a retained point of countable cofinality was approached by points that were deleted, the beginnings of their tails must also be cofinal, since the endpoint of no such tail is this retained point. These beginnings were kept. This proves suitability of the traversal support.

Conversely a suitable subset of $B$ cannot run cofinally to any omitted supremum. It would have to contain that supremum by closure. In particular a stream using just the successive critical labels on the last tail cannot be certified by those displayed terms. In the one-tail example $B=[0,\omega)$ the permitted streams are exactly those with representations on a common finite set of positions. In all cases the criterion concerns existence of representations.

The same characterization holds for a countable list containing zero whose closure is suitable and whose gaps are intervals $[s,d)$ as above with consecutive final tails. Indeed, take any traversal. A retained point of cofinality $\omega$ is approached by the original list since it is approached in its closure. The preceding argument makes the retained set suitable. Completing it restores all removed tails and cannot cross an omitted limit in finitely many successor steps. This proves the converse description used when extending lists in ChE.

To include any countable set of extra positions, one may put that set and all of $B$ in a suitable set first. Adjoin zero, all necessary predecessors and selected countable cofinal sequences at positions of cofinality $\omega$. Repeat $\omega$ times. Take the closure of the union, adding only suprema of cuts in a countable wellorder. Each new point already has a cofinal subset among the old ones. Completing the resulting suitable set gives the required larger list, with every designated position on a single suitable sublist.

## 2. Relabelling terms

At the place $\gamma$ of $B$ use the full bound $d_\gamma=\Theta$ or the shorter bound $d_\gamma=\theta_*$. Call the list with these choices $B^*$. For $n<\omega$, $f:\kappa^n\to\kappa$ in $M$, $\gamma_l<\zeta$ and $\kappa\le\beta_l<d_{\gamma_l}$, the actual ordinal expression is
$$
 i_\tau(f)\bigl((i_{u(\gamma_l)}(\beta_l))_{l<n}\bigr).
$$
Choose any $\tau$ past the finitely many indicated positions. Every displayed argument is an ordinal seed fixed after its own step. Further maps fix the value below $\kappa_\tau$, so the choice of $\tau$ makes no difference.

Use $j_\gamma$ for the mixed iteration using the current image of $E\restriction d_\gamma$ at step $\gamma$. Write $j:M\to N$ for its final map and $\Lambda=j(\kappa)$. The countable choices of labels and positions needed at one time belong to $M$, after the actual positions in $B$ are replaced by their places in $\zeta$. In particular the countable schedule of lengths lies in $M$. In the collapsed coordinates the expression is
$$
                          j(f)\bigl((j_{\gamma_l}(\beta_l))_{l<n}\bigr).
$$
Each finite test agrees in the two systems. Use the last column in the test innermost and apply Łoś. Earlier arguments are fixed across that step. At the displayed labels the component tests for the two extenders agree by restriction. Repeating gives preservation of the finite test.

The representation theorem ChA:terms gives all ordinals below $\Lambda$ by such expressions. The step for a seed that is not a pointwise image is useful here. By induction represent it using earlier arguments and a ground function $h$ on a finite power of $\kappa$ into $d_\gamma$. The output can be put in this interval everywhere by changing it off the measuring set. Its range is bounded since $\operatorname{cf}d_\gamma>\kappa$. Consequently $h\in H_{d_\gamma}^M$ and the one-step target captures $h$. ChA:retain supplies a term at column $\gamma$ for the old function $j_\gamma(h)$ in the following target. Apply that old function to the earlier arguments to recover the seed ordinal there. Substitution now uses only the indicated pointwise labels. Limits use representatives.

Thus matching the displayed expressions gives an increasing bijection
$$
                     \pi:\Lambda\longrightarrow O_{B^*}.
$$
The second order is the actual ordinal trace described in ChA:hulls. Allowing general ground functions identifies the entire term hull with its collapse $N$. Write $N_a$ for the subhull using the positions in $a\subseteq\zeta$ only. It is elementary by ChA:maps. In particular every element of $N$ lies in some $N_e$ for a finite $e$, and each $N_e$ contains the ground images.

A stream on the trace is permitted when its values admit terms with all their positions in one suitable subset of $B$. Pulling the stream back along $\pi$ gives exactly the family
$$
  \mathcal S=\{v:\omega\to\Lambda:
       (\exists a\text{ small})\ \operatorname{ran}(v)\subseteq N_a\}.
$$
Choose the countably many witnessing representations in $W$. The assertion is about the values of a list. Neither membership of the list in the subhull nor definability of that subhull in the forcing extension is used.

## 3. Recognition in the generic extension

Use $Q$ for the quotient at length $\zeta$ in $M$ with the preliminary lengths $\theta_\gamma$. Its finite support map gives the tips of a condition, including the last tip $\zeta$. ChQ proves that supports are well defined on quotient classes. In the mixed target $N$ the forcing is $j(Q)$. Use the guide filter $H$ and corresponding generic $G$ of ChG. The auxiliary collapse, when used, preserves countable lists from any fixed ground set. For the present set-length calculation this leaves all streams, witnesses to smallness and finite representations unchanged.

The following three features have distinct roles in the test.

* By ChG:generic, countably many specified seed pairs $(\gamma,\beta)$ can be established at once by a single guide $([s],b)\in H$. Establishment includes the assignment at the top row of column $\gamma$ at an input $\xi$. In the mixed extension the name $h_{\zeta,\gamma}(j(\xi))$ has value $j_\gamma(\beta)$.
* ChQ:pending ensures that every quotient refinement of $j([s])$ with $\gamma$ a tip decides the corresponding value. Along a raw strengthening a pending input can become a reference to a lower exposed row with the same column. The transferred input belongs to its assignment domain by nesting. Normalization keeps the reference while that input is pending and propagates its literal when it is settled. Equivalence preserves the domains and explicit entries. A reference still pending in column $\gamma$ is impossible once that column is a tip.
* By ChG:generic, for any $p\in G$ there are a guide $([s],b)\in H$ and a finite $e$ such that every $[L_{e\cup d}(s,b)]$, for finite $d\subseteq\zeta$, belongs to $G$ and refines $p$. By ChG:lifts that condition lies in $N_{e\cup d}$ and has tips $e\cup d\cup\{\zeta\}$. Its support calculation uses only the guide records at the added positions and ground data. In particular the same $e$ works for every finite $d$.

In $N[G]$ use the ground set
$$
 \mathcal R=\bigl\{\langle(e_n,R_n):n<\omega\rangle:
      e_n\in[\zeta]^{<\omega},\ 
      R_n\subseteq j(Q)\times\Lambda\bigr\}^{N}.
$$
This is the check image of its base analogue with $Q$ and $\kappa$ in $M$. The support map and $\Lambda$ are images too. The cut marks form a countable subset of $\zeta+1$ in $M$ and are fixed. No other parameter for the ground is needed.

For $v:\omega\to\Lambda$ require a condition $p\in G$ and an array in $\mathcal R$ with $\bigcup_n e_n$ small. For each $q\le p$ with $e_n\subseteq\operatorname{supp}(q)$ require a unique ordinal at $q$ under $R_n$, and require it to equal $v(n)$ if $q\in G$.

**From a permitted stream to an array.** Represent $v(n)=j(f_n)(z_n)$ with each tuple $z_n$ using columns $e_n\subseteq a$ for a fixed small $a$. Use a single establishing guide for all its seed occurrences. Put $p=j([s])\in G$ by the empty addition. Form the $j(Q)$-names $\dot\tau_n$ applying $j(f_n)$ to the appropriate tuple of names for the seeds.
The names form a single ground list by applying $j$ to the list formed in $M$ from the functions, inputs and column indices. Its evaluation in $N[G]$ gives $v$. Take
$$
 R_n=\{(q,\alpha)\in j(Q)\times\Lambda:
                       q\Vdash\dot\tau_n=\check\alpha\}^{N}.
$$
ChQ:pending gives total decision on the required domain, even for conditions outside $G$. The forcing theorem gives the right values inside $G$.

**From an array to a permitted stream.** Let a finite set $f\subseteq\zeta$ support the single array, so $R_n\in N_f$ for every $n$. Take $e,s,b$ as in the last forcing property for the given $p$. Then
$$
                q_n=[L_{e\cup e_n}(s,b)]\in G\cap N_{e\cup e_n}.
$$
The value of $R_n$ at $q_n$ is unique in the ground since the ground set has the same elements. The elementary subhull $N_{f\cup e\cup e_n}$ contains both arguments and therefore the value. It is $v(n)$ by the test. The single small set $f\cup e\cup\bigcup_n e_n$ works for the entire sequence. It is essential here that one array is a ground set, and that the finite overhead $e$ is independent of $n$.

## 4. The recursion with predicate parameters

For any set of ordinal labels $O$ and family of streams on it, collapse the order to $\Lambda=\operatorname{ot}(O)$ and pull the streams back. For a pulled-back stream $s$ write $P_s(x)$ for $x\in\operatorname{ran}(s)$. Starting with $A_0=\varnothing$, take unions at limits and put
$$
 A_{\alpha+1}=
    \bigcup_{m<\omega,\ \vec s\in\mathcal S^m}
    \operatorname{Def}(A_\alpha,\in,P_{s_0},\ldots,P_{s_{m-1}}).
$$
At every stage the predicates are restricted to the current domain. Their streams can include entries beyond the cut. The ordinary formulas defining subsets can also use finitely many parameters from the domain.

Every old element is a definable subset of the domain using itself as parameter. Thus the stages increase and are transitive. The subset of all ordinals at the previous stage gives the next ordinal and no larger one can be a subset of the previous domain. Hence $A_\alpha\cap\mathrm{Ord}=\alpha$. At an actual label $i\in O$, the stage in use is $A_{\pi^{-1}(i)}$. At the formal top use $A_\Lambda$. The forcing calculation for $O_{B^*}$ and its permitted streams yields exactly these sets, by the recognition lemma and induction using absoluteness of set satisfaction.

In the global calculation use every ordinal stream. At stage $\alpha$ all countable subsets of $\alpha$ are precisely the traces of such predicates. The empty trace is obtained by the constant stream with value $\alpha$. This makes the construction definable by set recursion and gives a definable union $A^\infty$. Each bounded predicate family for a stage is computed correctly in $C=C^W$ by the presence of all countable sets of ordinals with enumerations. Stage induction gives $A^\infty\subseteq C$.

For the other inclusion verify that $A^\infty$ is an inner model of ZF. For any fixed finite list of ordinary formulas closed under subformulas, reflect to arbitrarily high stages by closing stage bounds under first appearances of witnesses. For the tuples in a fixed stage, the next bound exists by ambient Replacement for the finitely many fixed relativizations to the definable union. Take the supremum of a strictly increasing sequence of these bounds of length $\omega$. The witness criterion applies there. The transitive union containing all ordinals has Extensionality, Foundation and Infinity. Pairing and Union come from ordinary definable subsets. For Separation reflect the formula at a stage with the parameters. For Replacement bound the first stages of the images by the ambient axiom, then reflect above the bound and define the range over a reflecting stage. The subsets of any fixed $x$ which occur in the union form a set in $W$. Bound their stages of appearance. Use the definable subset of a stage above this bound consisting of the subsets of $x$ for Power Set.

A predicate at a domain above a given countable set of ordinals defines that set. Order pairs of ordinals by maximum and then lexicographically. The initial segment below each pair is a set and its order type is absolute to the transitive inner model. Pair-coding the graph therefore gives every ordinal stream in $A^\infty$. Minimality of $C$ gives $C=A^\infty$. This is equality of the full classes. The original stage recursion in K:stages remains the one tested by the finite family of formulas in L:formula.

## 5. Descriptions and atomic tests

Each member at a cut is obtained from a definition over a strictly earlier domain, using finitely many predicate streams and finitely many parameters with their own earlier descriptions. This is a finite tree. Otherwise finite branching would give an infinite descending sequence of indices. Treat each predicate stream as one entry of the tree.

An increasing map $r$ of ordinal labels, sending streams entrywise into the permitted streams of the second computation, takes descriptions to descriptions by substitution. Send top to top. At source cut $i$ all defining domains below $i$ go to domains below $r(i)$. Even if the supremum of their images is strictly below $r(i)$, each transported description is valid there.

Assume truth agreement for all formulas and parameters with finite predicate lists below $i$. To compare the descriptions of a finite tuple take the maximum $k$ of their outer defining domain labels. Each output is a subset of the domain at $k$. A member defined earlier is represented over the domain at $k$ by $t\in x$ with that member as parameter. This gives precisely its transported value since the target domain is transitive. Write $\varphi(t),\psi(t)$ for the defining formulas of two outputs, with their own parameter and predicate lists. Then equality of the outputs is tested at $k$ by
$$
                \forall t\ (\varphi(t)\leftrightarrow\psi(t)).
$$
Membership of the first in the second is tested there by
$$
             \exists z\,[\psi(z)\land
                           \forall t\,(t\in z\leftrightarrow\varphi(t))].
$$
In the membership test transitivity guarantees that $z$ has no elements outside the domain. These lower tests prove independence of descriptions and preservation and reflection of membership.

A lower test for the output of $\varphi$ to be an ordinal is that every satisfying $t$ is an ordinal and all members of each such $t$ satisfy $\varphi$. Use an absolute ordinal test. The ordinal labelled $l<i$ has a canonical description as the set of ordinals in the domain at $l$. Comparing with this description shows that each ordinal goes to the ordinal labelled $r(l)$. Since $r$ is injective on all labels, the unary tests $P_s$ now agree. The argument covers streams with some entries above the cut, as none of those entries can equal the label of an output ordinal at the cut. Maps so obtained cohere on earlier descriptions and respect composition whenever the index and stream maps commute.

## 6. A common forcing sentence

Fix an inclusion of the shorter ordinal trace into the full trace on the same positions. It takes permitted streams to permitted streams. The set of cuts marked in $\zeta+1$ is identical, even when the actual ordinal labels of the stages are large. The two quotient forcings are ground images of the same $Q$. Fix one test with descriptions, a cut label if below the top, and a finite tuple of predicate streams. Its ingredients are countably many ordinal terms on permitted labels of the shorter iteration.

Use ChG:transfer to obtain a single guide establishing all the requested labels and a single list of ground names using their input coordinates. The decision used in ChD:width is a decision about a sentence over $M$. Its ingredients are as follows.

1. Use the canonical quotient generic and the check names for $Q$, its support map, $\kappa$, the marks and the array set over $M$.
2. Use the array test to form a set of streams on $\kappa$ and run the above stage recursion through $\kappa$.
3. Interpret the indicated streams, ordinal terms and descriptions by the ground names. Require their validity and test the given formula at the indicated cut by set satisfaction. At the top use the stage with index $\kappa$.

After either ground embedding the check parameters become exactly the correct parameters for the corresponding mixed target. The common guide makes the transported names evaluate to their intended values. The assertions about validity hold by the order of the labels and the stream test.

Choose the strengthened guide of ChG:transfer whose quotient coordinate decides that sentence. It is also a guide with the larger permitted alphabets by ChQ:guides. Run each construction through this condition, retaining its assignments. The image of the deciding condition belongs to each filter by the empty addition. The respective image sentences have the same answer, which agrees with the fixed external stage calculations. The auxiliary collapse preserves all the streams for these calculations. This argument chooses a guide for the particular test, with no transfer of an entire generic filter. It gives agreement for all set cuts and the top of these two set computations, with every finite list of permitted predicates. The preceding description argument gives their canonical maps.

## 7. The exact use of global comparison

ChD:comparison asks for the comparison of a full limit suitable $B$ against all ordinal labels with every ordinal stream. At set cuts it uses all formulas in the ordinary language with finitely many predicate symbols, interpreted by arbitrary permitted streams. Uniformity there is by set satisfaction. At the global top it suffices to compare the fixed finite family $\Phi$ of L:formula. In ChE the induction can take any prescribed finite list closed under subformulas, with the individual formulas relativized to the definable global class. This avoids a truth predicate for that class.

Given the comparison, use the critical enumeration for the indiscernibles. An ordinal expression has a base function and a finite tuple of position and seed-label pairs. For any actual ordinal choose a stage whose critical point is higher and represent the ordinal there. Truncate the base function into $\kappa$ off the desired evaluation. The term remains correct by elementarity and its value is stable. A countable list of ordinals can be treated at a common stage, hence the representations can be chosen from a set. A projection uses the label $\kappa$ at the selected position.

For a term of the Chang model use a finite tree with its domain labels expressed by ordinal terms and each predicate stream given by a countable list of ordinal terms. Record the countable order type of the support, and designate the places of its arguments, with repetitions and unused places allowed. There is a set of such labels. The syntax uses finite formulas and countably much data over countable ordinals, the set $M$ and the bounded seed labels.
The comparisons requiring each child to have an earlier defining domain are finite term tests invariant under an increasing change of places. Thus definedness is preserved. Every element of $C$ has a finite description. Its countably many positions can be placed on one suitable support and the expressions reindexed there, giving generation. Iterations, evaluations of all expressions on the support and the stage recursions through the indicated indices are set computations. Their uniform definition gives all set restrictions of the class functions by Replacement in $W$.

For an application tuple in Definition L:input take the ordered union of the supports. A finite union of supports is still countable and closed, with all required predecessors and cofinal subsets. Where zero is absent insert it as an unused initial position. A nonempty support union omitting zero starts with a nonzero limit, so this convention is determined by the pattern. For an empty union use zero alone.

Two matching unions complete to lists of the same order type with identical marked cuts, including the terminal cut. At a successor place the next ordinal gives an immediate step by predecessor closure, while a nonzero limit gives a gap and room for an entire consecutive tail. At a limit place the previous points are cofinal. The original places therefore match, including each constituent support and all designated argument places.

In the coordinates of the full iterate $M_\zeta$ both completions give the same ordinal order and the same subhulls on each fixed set of positions. The marks determine the same small sets. The two computations thus use identical streams and stages. The given tuples yield identical descriptions in these coordinates. Each stream is permitted since the corresponding original support union was suitable. Read a projection as the canonical description of the corresponding ordinal. Under each comparison with the global class the common descriptions go exactly to the specified values, with the external positions still free. The two application tuples consequently agree in $C^W$ on every formula of $\Phi$. This includes the defining and closure assertions, the ordinal and function tests, the original Chang stage-history assertion and the fixed distinguishing formula, with their subformulas. The conclusion is the presentation in the same universe $W$, with no comparison of term evaluations across universes.
