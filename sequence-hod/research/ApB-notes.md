# Reading the Chang hierarchy · Local calculations and an invariant measure

The first four sections give working derivations for [the paper](../manuscript/sequence-hod.pdf), ApB:sub through ApB:upper. The starting ideas are the interleavings and tables of *Coding a rank into the Chang model*, December 14, 2026 draft, §§4.1–4.4, and the choice-ground application in §7.1. We derive the assertions here with the forcing conventions of A:forcing. Section 5 gives a supplementary consequence about invariant definitions. The [claim ledger](ApB-ledger.md) records the applications.

## 1. The two grounds and the old labels

Let $Q$ be ordinary Prikry forcing for the normal measure $F_E$ on $a$ in a choice ground $E$. The tower supplies sequences $q_i$ on charts $S_i$, $i<\omega_1$, with eventual agreement and with every ordinal stream of the final universe $V$ in some $E[q_i]$. Call $p$ true if it is a $Q$-generic sequence over $E$ belonging to $V$. We use the criterion of ApA:prikry, namely strict increase and cofinality in $a$ with eventual membership in each member of $F_E$.

Two instances of the same construction suffice.

* Over $M=N$ the local order $P$ is $Q_0$, dense in $Q$ in $E$ and itself in $N$. Each true $p$ has the generic filter $G_p$ for this order given by the prefix and reservoir tests. From ApA:capture, every ordinal stream of $V$ occurs in some $N[q_i]$. Lists from the position set $T$ in $V$ are in $N$ since $|T|^E<a$. Each $V_a^{N[p]}=V_a^N$.
* Over $M=E$ the local order $P$ is $Q$. For any of the towers of ApA:tower use the positions in the union of the charts and the ideal of sets almost contained in one chart. This is a set in $E$ and each of its members meets each column in a finite set. In $E$ the position set has size at most $\omega_1^E<a$. The graph of a stream of indices into a fixed enumeration of that size is coded by a subset of an ordinal below $a$. Capture of the indices in $E[q_i]$ followed by preservation of bounded subsets puts the list in $E$.

Thus the lists of positions and the infinite subsets of $\omega$ can be used as ground objects in either instance. We need the indexed tower in $V$ and the set of allowable positions and its ideal in $M$. Requiring the tower itself in $N$ would lose the intended application.

Here is the check on range inclusion. For true $p\in E[q]$ with $q$ true, use a name for $p$ over $E$ and functions $h_n$ reading the $n$th entry on finite stems. A stem can give at most one decision by compatibility. Use zero for no decision. For each stem $u$, arity $m$, entry $n$ and omitted index $j\le m$, color increasing tuples of length $m+1$ above $u$ by
$$
      x_j=h_n\bigl(u{}^\frown(x_i:i\le m,\ i\ne j)\bigr).
$$
On a homogeneous measure-one set the color is false. Indeed from $m+2$ increasing points omit either the $j$th or the $(j+1)$st one. In the resulting tuples deleting the $j$th entry gives the same input with different required outputs. Intersecting for all $n,m,j$ gives one set $A_u$ for this stem. Thus if $w$ consists of points of $A_u$ and $h_n(u{}^\frown w)\in A_u$, that output must be one of the points of $w$. This also treats arity zero. Use a diagonal intersection over stems so that one prefix $u$ of $q$ has its entire remaining tail in $A_u$. The sequence $p$ eventually belongs to $A_u$ too. For a late entry strengthen a deciding condition in the generic filter to have stem extending $u$. Its remaining stem is from $A_u$, so the entry is in $\operatorname{ran}(q)$. The ordinal decisions, homogeneous sets and diagonal intersection are formed in $E$.

Applied with a capturing $q_i$, this gives a position for each late entry of any true $p$. The position list belongs to $M$ after finite padding, is eventually strictly increasing and is almost contained in $S_i$. Later charts preserve the late positions and assignments, since any finite initial group of columns contributes only finitely many entries. Let $\ell(p)$ be the class of the list modulo equality at all sufficiently large indices. The label set $\mathcal L$ in $M$ consists of all such classes of eventually increasing lists with allowed range.

For $I\in[\omega]^\omega$ in increasing order $(i_j)$ write $q_I(j)=q(i_j)$. On a common chart the assigned ordinal identifies the position, so
$$
 p\simeq q_I
   \quad\Longleftrightarrow\quad
 \mathcal R(\ell(p),I,\ell(q)),\qquad
 \mathcal R([w],I,[v])\ \Longleftrightarrow\ w\simeq v_I ,
$$
where $\simeq$ is eventual coordinate equality. The reverse implication uses the same agreement on later charts. In particular every label is realized through every condition $(s,A)$ of $P$. Read a late tail of its representative on a covering chart, starting at $k$ large enough that the tail lies in $A$ above the first $\omega$ available points there. Those first points are bounded in $E$. Insert exactly $k-|s|$ such points between $s$ and the tail. Preserving the indices matters. Deleting one initial entry of an increasing sequence can change its label although it changes the range by only one point.

## 2. A finite test and a translation on names

An enlargement of $p$ is a true $q$ with $p\simeq q_I$ for some $I$. Then $p\in M[q]$ by the real $I$ and the finite initial correction. Hence $M[p]\subseteq M[q]$ by evaluation of names. Two true sequences always have a common enlargement. The increasing enumeration of the union of their ranges has order type $\omega$, since the union is cofinal and has only finitely many terms below each bound less than $a$. It is eventually in every $F_E$-large set. This construction gives exact subsequences with no correction.

For a prescribed condition $c=(s,A)$ of $P$, label $t$, index set $I$ and cutoff $m$, first require $\mathcal R(\ell(p),I,t)$. Put
$$
 \begin{aligned}
 \operatorname{Test}(p,I,m,c)\ \Longleftrightarrow\
 &(\forall n<\omega)(\exists k\ge \max(m,n))\\
 &(\exists v\in a^{i_k+1})\ 
 \bigl[v\text{ strictly increasing},\ s\text{ a prefix of }v,\\
 &\qquad (\forall j\in[|s|,i_k])\ v(j)\in A,\quad
         (\forall j\in[m,k])\ v(i_j)=p(j)\bigr].
 \end{aligned}
$$
This test is absolute because all witnesses after choosing $k$ are finite ordinal tuples. It is necessary for a true $q$ through $c$ of label $t$ satisfying $q(i_j)=p(j)$ from $m$ on. For sufficiency choose any realization $q_0$ of $t$. It satisfies $p(j)=q_0(i_j)$ eventually. Choose a successful $k$ in that tail, also past the finitely many violations of $A$ by $q_0$ after $i_k$. The last entry of $v$ is $q_0(i_k)$. Replace the initial segment of $q_0$ by $v$, retaining the tail strictly after $i_k$. This gives the required $q$. One finite success would be insufficient to justify this joining argument. Arbitrarily late successes remove any need to know the eventual agreement bound in the local extension.

For an increasing tuple $u\in a^m$, define $p^*(q)$ to be $u$ followed by the entries $q(i_j)$ for $j\ge m$. Name the subset $G^*$ of $P$ specified by the filter test on this sequence by taking all pairs $(\check c,d)$ for which $d$ forces the test for $c$. For each old name $\tau$ the translated name has as pairs all $(\rho^*,d)$ with some $(\rho,c)\in\tau$ such that $d\Vdash_P\check c\in\dot G^*$. If $g$ is the actual generic at $q$, an original pair contributes exactly when $c\in(\dot G^*)^g$, by the truth lemma for $g$. Induction on subnames gives the evaluation of $\tau$ by this subset. If $p^*(q)=p$ it is precisely $\tau^p$. We will use that equality only at successful choices. No assertion of genericity for an arbitrary subset obtained by these tests is needed.

## 3. Why projection gives a ground name

For local domain names $\dot X_j$ write $X_{j,p}=\dot X_j^p$. Assume inclusion under enlargement and let the full domain be the union over true $p$. A table name $\dot S$ gives the correct answer about the full relation on every local tuple at row $\ell(p)$ of $\dot S^p$.

For the existential projection of $S(\vec x,y)$ the quantifier order in the following construction is useful. Let $\dot Y$ name the last domain. Take as candidate names the immediate subnames of each domain name. In $M$ define the set
$$
 \begin{aligned}
 \mathcal D(\vec\tau,I,m,u,t)=
 \bigcup_{\rho\in\operatorname{dom}\dot Y}\{c\in P:\ 
  c\Vdash_P\bigl[&
      p^*(\dot q)\text{ increasing}\ \land\
      (\forall j)\ \tau_j^*\in\dot X_j\\
   &{}\land \rho\in\dot Y
      \ \land\ ((\vec\tau^*,\rho),\check t)\in\dot S\bigr]\}.
 \end{aligned}
$$
The union runs over literal names. The finite product of the parameter candidate pools provides $\vec\tau$. The family of all these sets is available in $M$ by Replacement, as the test on tuples is a fixed forcing formula. Store the family, including the indexing names as ordinary sets, by a check name.

In $M[p]$ test a local tuple and a label $b$. Require $\vec\tau^p=\vec x$, $\mathcal R(b,I,t)$, and some $m$ and some $c\in\mathcal D(\vec\tau,I,m,p\restriction m,t)$ passing the finite test in §2. All the indices are from the old sets, including $I$ and the finite tuple. Evaluation of a checked name at the current filter is a set recursion. The projected table name uses candidate tuples and checked labels, with all conditions forcing local membership and the test. The forcing theorem supplies every positive entry at evaluation. No choice of one name that works below an entire condition is made.

To check the answer when $b=\ell(p)$, first take an actual witness with its own support. The union construction supplies a true $q$ with $p=q_I$ and with the witness available there by enlargement. Use $m=0$, take parameter representatives at $p$ and a witness representative at $q$. The forcing conjunction holds at $q$ with $t=\ell(q)$, so the truth lemma provides $c$ in the actual filter. In the reverse direction a successful test gives a $q$ with label $t$ through $c$ and $p^*(q)=p$. Interpret the witness name there. The parameters return to $\vec x$ and the indicated row is correct there. In fact for the existential projection one could restrict the union to tests with $m=0$, since the common enlargement used for the forward implication gives an exact subsequence. The general translation also handles a prescribed enlargement with a finite correction.

The Boolean operations are pointwise, with complements relative to the local product and the whole label set. This includes the singleton product of zero factors. One can also take any set of previously constructed names and use a fixed local test to look up an entry indexed by part of the current tuple. The name for the indexed list pairs checked indices with the corresponding names using top coefficients. This avoids a quantifier over a proper class of names when the code for a formula or an earlier stage varies.

## 4. Stages, satisfaction and rank

Use $D_0=\varnothing$ and $D_{\gamma+1}=\operatorname{Def}(D_\gamma,\in)\cup[\gamma]^\omega$, taking unions at nonzero limits. The added sets are countably infinite. Every old member is a definable subset using itself as parameter. The set of old ordinals is definable, and every new member is a subset of the old carrier. This gives increasing transitive levels of height exactly the stage index. The union is $C$ by ApB:stages. The relevant reflection argument bounds least witness levels for fixed formulas and tuples in one level, then iterates through $\omega$ and takes the limit. This also permits reflection simultaneously for all tuples drawn from any one specified set by starting with a level containing it.

The expressions are syntax evaluated in $V$. At a successor, one sort consists of definitions with a tuple of old expressions, the other of $\omega$-streams into $\gamma$ with infinite range. The latter denote their ranges. Every graph in a local extension has a name among the subsets of the pool of $(\check v,c)$ for $v\in\omega\times\gamma$ and $c\in P$. For any name giving the graph at that generic, use all pairs forcing the displayed membership. The graph, function and range guards ensure correctness. For a finite parameter tuple take a common enlargement, and for a stream use capture. This proves that the full expressions cover the level. At a limit form the disjoint union of the earlier domains with their ordinal indices.

For a new expression $y$ and old expression $v$, membership of the old value in the new one is tested by a lookup in the earlier satisfaction table or by comparing $v$ with the canonical ordinal expressions for the entries of the enumerating stream. To form the canonical expression for $\xi<\gamma$, use the ordinals of $D_\xi$ as a definition at $\xi+1$ and raise the result to $\gamma$. Raising by one step uses the set of elements of the old parameter. At a larger limit just tag directly from the source. These operations are local and commute with changes of support. Denote the membership test just given by $U(v,y)$. The atomic tests at the successor are
$$
 \begin{aligned}
 \operatorname{Eq}(x,y)&\ \Longleftrightarrow\
     (\forall v)\,[U(v,x)\leftrightarrow U(v,y)],\\
 \operatorname{In}(x,y)&\ \Longleftrightarrow\
     (\exists v)\,[\operatorname{Eq}(x,v^\uparrow)\land U(v,y)].
 \end{aligned}
$$
Here the quantifiers range over all old expressions by §3. Extensionality proves the first test and the coverage of all old values gives the second. This order of construction avoids any dependence of the new equality test on the new membership test. When the old domain is empty, all new values are empty and both tests give the correct answers. At a limit raise two expressions to the greater of the tagged stages and use the tables at that stage.

The satisfaction table uses precisely these two atomic tests, Boolean operations on tuples and projection. Keep the formula number and arity with each tuple. Even at the empty level there is a single empty assignment and a quantified existential has no witness. These operations on names have fixed definitions. The recursion on code complexity can be performed inside the recursion on levels without a variable truth definition over $C$. Correctness is an induction in $V$ with set satisfaction at each stage.

For $0<\xi<a$, all streams into $\xi$ in $V$ occur in local models $N[q_i]$ and have rank below $a$. Hence they belong to $N$. For any subset $Y$ of this space in $C$, encode each $z$ by the infinite set of the $\xi\cdot n+z(n)$ for $n<\omega$. At a stage above $\xi\cdot\omega+1$ where the set of those codes for $z\in Y$ has an expression, take a support $p$ for this expression. Every candidate $z$ supplies an expression for its own code locally at $p$. The single membership table with row $\ell(p)$ thus recovers $Y$ by Separation in $N[p]$. The rank of $Y$ is below $a$, so $Y\in N$. This proof only compares low ranks in the local extensions. The ordinal $a$ can have substantially different cardinal properties in $V$.

## 5. Supplementary result. An invariant sequence of traces

The same row calculation produces a normal measure in a choice inner model of $C$ at the particular ordinal $a$ singularized by the Prikry sequences. This calculation uses no core-model assumption. It concerns the tower of ApA:tower, with the notation of §1. It is independent of the proof of ApB:upper.

### ApB-I. Reading an invariant definition

Let $\zeta$ be an ordinal. Suppose for a fixed formula $\varphi$ and fixed finite ordinal parameters $\vec\delta$ that the subset
$$
       Y_q=\{\xi<\zeta:C\models\varphi(\xi,q,\vec\delta)\}
$$
is the same set $Y$ for all true $q$ in $V$. Then $Y$ belongs to $M$. In particular it belongs to $E$, and in the coding construction it belongs to $N$ as well. Invariance here is a hypothesis in $V$. There is no requirement that $C$ know which sequences are true.

To prove this use the infinite subset
$$
            z(q)=\{a\cdot n+q(n):n<\omega\}
                    \subseteq a\cdot\omega.
$$
Replace the stream parameter in $\varphi$ by decoding from $z(q),a$. Use ApB:stages to reflect that single formula, with its subformulas, to $D_\gamma$ with $\gamma$ above the ordinal parameters, $\zeta$ and $a\cdot\omega+1$. In particular every $z(q)$ already lies in the level, so this is one and the same stage for all true $q$. In $M$ there is a uniform $P$-name for the expression of $z(\dot q)$ at $\gamma$. Take a name for the graph of the displayed enumeration using the generic stems, tag it as the stream sort and raise to $\gamma$. All operations use checked ordinals and the names of §4.

In $M$ include $\xi$ exactly if some $c\in P$ forces a positive entry in some checked row $t\in\mathcal L$ of the satisfaction table at $\gamma$ on this name and the canonical ordinal expressions. Formally both $c$ and $t$ are quantified over sets in $M$ outside the forcing assertion. For a true instance the truth lemma at any true $q$ supplies a condition in its filter and the row $\ell(q)$. Conversely realize $t$ by a true $q'$ through $c$, possible by ApB:labels. The stream name is now evaluated at $q'$ and the selected row is correct there. The reflected assertion holds for $q'$. Invariance puts $\xi$ in $Y$. This proves the claim by Separation.

Here is its hereditary version. Suppose $b$ is given in $C$ by one definition from $q$ and ordinals with the same unique output for every true $q$. Then
$$
                         \mathrm{HOD}^C(b)\subseteq M.
$$
We use D:parameter, in which $b$ is one fixed object available in definitions. For $y$ in this HOD, take a defining rank code over $C$ with parameter $b$. The formula code and ordinal parameters are held fixed as $q$ varies. In $C$ wellorder $\operatorname{TC}(\{y\})$ by the least such codes, using D:parameter. This order is definable from $y,b$ and every entry has a code by heredity. On its order type $\nu$, encode membership by the ordinals $\nu\cdot i+j$ for pairs $(i,j)$ in the relation. Keep the index of $y$ as an ordinal. Substitution of the definitions of $b$ and $y$ gives a fixed formula for each bit of this relation, using $q$ and a finite tuple of ordinals. Its output is invariant, so the relation belongs to $M$ by the preceding argument. It is well founded and extensional there, since in $V$ it is isomorphic to membership on a transitive set. Its transitive collapse in $M$ recovers $y$ at the given index by uniqueness. The proof uses only the set satisfaction of defining ranks and the fixed relativizations in the reflection argument.

### ApB-II. Enlarging the domain on which the trace is full

In $C$, for a given true $q$ recursively form sets
$$
 \begin{aligned}
 b_\alpha(q)&=\langle H_\beta(q):\beta<\alpha\rangle,\\
 W_\alpha(q)&=\mathrm{HOD}^C(b_\alpha(q)),\\
 H_\alpha(q)&=\{Y\in\mathcal P^{W_\alpha(q)}(a):
                                     \operatorname{ran}(q)\subseteq^*Y\}.
 \end{aligned}
$$
The middle line denotes a definable class, used only through its defining formula. At each step separate on $\mathcal P^C(a)$ using the rank-code definition with the earlier sequence as one parameter. Thus the first and last lines are ordinary set recursions to any given length, with one fixed formula in $C$ from $q,a$ and the length. The operation can also be performed with an arbitrary stream in $a^\omega$.

For every ordinal $\alpha$ the history $b_\alpha(q)$ is independent of the true sequence $q$, and $W_\alpha(q)\subseteq M$. Indeed, assume independence of $H_\beta(q)$ for every $\beta<\alpha$, vacuously at zero. The histories are then identical, including at limits. Apply ApB-I to this single history to get the containment. Write $W_\alpha$ for the common class. Since $M\subseteq E$, all its subsets of $a$ are in $E$. For each such subset $Y$, a true sequence is eventually in $Y$ exactly when $Y\in F_E$, by the ultrafilter decision on $Y$ and its complement. Thus
$$
                    H_\alpha(q)=F_E\cap\mathcal P^{W_\alpha}(a)
$$
independently of $q$. This proves the induction. It may be carried out in $V$ for the fixed definitions with the set of true sequences, the tower, the measure and the forcing names. In particular no quantification over definitions of arbitrary classes is needed.

Write $b_\alpha,H_\alpha$ for the common values. If $\beta\le\alpha$, $b_\beta$ is recoverable by restriction of $b_\alpha$ using the ordinal $\beta$. Substitution in definitions gives $W_\beta\subseteq W_\alpha$. Moreover $H_\alpha\in W_{\alpha+1}$. It is a coordinate of the allowed parameter, and each of its members belongs to $W_\alpha$, hence already to $W_{\alpha+1}$. This hereditary check is needed because a fixed parameter in the convention of D:parameter need not belong to the resulting HOD.

Take $\alpha$ with
$$
                 \mathcal P^{W_\alpha}(a)=
                 \mathcal P^{W_{\alpha+1}}(a).
$$
For existence, work in $V$ with any one true $q$ and a wellorder of $\mathcal P^V(a)$. If every successor strictly increased the power set through the successor cardinal of its size, the least newly added subset at each step would give an injection of that larger cardinal into $\mathcal P^V(a)$. The differences are disjoint by inclusion. In fact equality at this step gives $H_{\alpha+1}=H_\alpha$, so $b_{\alpha+2}$ is definable from $b_{\alpha+1}$ by repeating its last entry. One can continue with this same trace by induction at all later stages, including limits.

Put $W'=W_{\alpha+1}$. Then
$$
 W'\models\mathsf{ZFC},\qquad W'\subseteq C\cap M,\qquad
 H_\alpha\in W',\qquad H_\alpha=F_E\cap\mathcal P^{W'}(a).
$$
The choice assertion is D:parameter inside $C$. In $W'$ the displayed trace is a full normal measure on $a$. Uncountable cardinality holds downward from $E$. The ultrafilter decisions and nonprincipality are immediate. A sequence in $W'$ of length below $a$ of its positive sets has the same intersection in $E$, and that intersection belongs to $W'$ and is positive there. For any regressive map in $W'$ on a positive set use normality in $E$. The witnessing constant is an ordinal in $W'$ and the corresponding fiber belongs to $W'$, with the same positive decision. These prove the internal assertion.

Finally D:parameter in $C$ gives $W'$ as a set forcing extension of $\mathrm{HOD}^C$. The truth lemma applied to measurability gives
$$
                        a\in T^{\mathrm{HOD}^C}
$$
in the notation of D:record. The ambient sequence singularizing $a$ in $C$ poses no contradiction, since the witness to measurability lives in the smaller choice model.

### Scope of the trace calculation

The trace supplies a family $H_\alpha\in E\cap C$ such that every true sequence is eventually in each member. With singleton blocks $\{x\}$ this verifies the first two tests of ApR:tests. The last test would have to handle **every** increasing cofinal $t\in E[q]$ eventually in each member of $H_\alpha$. ApB:sub handles such $t$ if they are also true, which would follow, for example, if every $F_E$-large set contained a member of $H_\alpha$ modulo a bounded subset of $a$. The construction above gives decisions on the power set in $W'$. It does not establish that refinement property for the larger power set in $E$. Nor does it give a maximal sequence theorem in a model containing both $q$ and an arbitrary extra stream. These distinctions keep the supplementary statement separate from the finite-test argument.
