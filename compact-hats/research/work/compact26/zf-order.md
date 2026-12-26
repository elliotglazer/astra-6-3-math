# Ordered predictions, finite blocks and exact list values in ZF

This note checks the use of choice in the ordered game and gives a shorter consistency proof for the unordered game. A single countable forcing suffices. The same construction determines the exact value of finite lists in the unordered game, closing the interval in the statement reviewed below.

The line references are to these fixed sources.

* **H** is [Hat games on arbitrary stacks](../../outputs/Hat-games-ZF.tex), SHA-256 `81AD0AA065F9A5928BA5335687C4FA9FCDFC94F6B1137B88B9A0B09ED23BA904`.
* **U** is [Exact scores for unordered hat predictions in ZF](../../outputs/Unordered-hats-ZF.tex), SHA-256 `19F2604F35CECBB2CBB3282C8C27B1E918E544B548E622A9D04EA7CC72C02E5E`.

I find the single-parameter argument in H valid. This review takes the ZFC rigidity theorem of H as input and checks its application and transfer in §§1, 5 and 6. The cited construction of pairs in H §6 needs a qualification about its permutation group. The proof below also produces the required pairs directly. I find no obstruction to the ZFC-only argument in U. Its conclusion can be strengthened as follows.

## Exact values

Write $G$ for the largest deterministic guarantee and $v$ for the supremum of guaranteed mean scores over nonempty finite lists. A single strategy is a list of length one. Scores count players whose entire prediction is correct. The ordered game outputs an injection of the $k$ indices into the board and a word. The unordered game outputs a partial function on the board with domain of size $k$.

**Theorem.** Relative to the consistency of ZFC there is one model of ZF in which, simultaneously for every finite $d\ge2$, there is a board
$$
 K_d\subseteq\mathcal P(\mathcal P(\omega))
$$
containing a copy of $\omega$ with the following scores. For $n\ge1$, $c,k\ge2$, put
$$
 \ell=\lceil k/d\rceil,\qquad u=c^{-k},\qquad p=c^{-\ell}.
$$
Then
$$
 \begin{aligned}
 G^{\rm ord}&=\lfloor nu\rfloor,& v^{\rm ord}&=nu,\\
 G^{\rm un}&=\lfloor(n-1)p\rfloor,&
 v^{\rm un}&=\max\{nu,(n-1)p\}.
 \end{aligned}
$$
Thus $v^{\rm un}=(n-1)p$ for every $n\ge2$, and $v^{\rm un}=u$ for $n=1$. In the same model the formulas for $d=2$ also hold on a Dedekind-finite board made only of pairs.

Two ingredients give the stronger conclusion. Forcing symmetries require an unordered prediction on an unsupported block to respect the color classes visible to the predicting player. Changing the color law of **one** unseen stack then bounds the sum of that player's old and new success probabilities. Alternating which of two players receives the change makes the losses add without counting a player twice at any one deal.

## Definability with and without individual parameters

Fix a set $s$. We use two options for $T$, namely $\varnothing$ and $\operatorname{TC}(\{s\})$. Let $D(s,T)$ consist of objects definable from $s$, finitely many ordinals and finitely many individual members of $T$. Write
$$
 M(s,T)=\{x:\operatorname{TC}(\{x\})\subseteq D(s,T)\}.
$$
In both cases the class is definable from $s$. Here are details of the model argument, including the distinction between the two conventions. Compare [Jech, *Set Theory*, Chapter 13, Theorem 13.26 and the ensuing discussion](https://link.springer.com/chapter/10.1007/3-540-44761-X_13).

Use codes for unique definitions in some $V_\alpha$ containing the parameters. Satisfaction over this set is definable. Reflection for the finite formula in question gives the same class of objects as definitions in the universe. In the reverse direction a rank-segment definition uses the extra ordinal $\alpha$. Substitution of finitely many definitions shows that $D=D(s,T)$ is closed under taking objects uniquely defined from its members. Both possible choices of $T$ are definable from $s$.

The transitive class $M=M(s,T)$ contains all ordinals, and $x\in D,\ x\subseteq M$ implies $x\in M$. Pairing and union follow immediately. The internal power set of $a\in M$ is $\mathcal P(a)\cap M$, which belongs to $D$ and is a subset of $M$. For separation and replacement relativize each fixed formula to $M$. The resulting subset or range exists in the universe, belongs to $D$ and consists of members of $M$. This proves the required schemes. The other ZF axioms follow from transitivity, the ordinals and the ambient axioms.

For $T=\varnothing$ the least definition codes, ordered first by rank and then by formula number, tuple length and lexicographic ordinal parameters, well-order $D$ definably from $s$. The restriction of this order to a set in $M$ belongs to $D$, and every pair in the restriction belongs to $M$. Hence the restriction belongs to $M$, proving choice there. The parameter $s$ itself need not be in $M$.

For $T=\operatorname{TC}(\{s\})$, every member of $T$, including $s$, belongs to $M$. We will use this second convention to build the model of the theorem. There is no implied well-order of the permitted individual parameters.

## The ordered argument in H

### Reduction to rigidity, H 72–143

For even $n$, after fixing all but one stack up to complementation there are finitely many possible views of the free player. Take fair independent bits on the finite union of that player's possible requests and use zero elsewhere. This makes the free player's mean $2^{-m}$. At any fixed value of that stack, complementary orientations bound every other player's mean by $1/2$. The strict inequality with $n/2$ and integrality give the claimed bound, including $n=2$.

For $n=2k+1$, retaining the first two entries uses the ordered output. In the notation of H, complement every stack other than $A$'s independently, so the number of tests is $2L$ with $L=2^{n-2}$. At fixed $x$, each prediction by $A$ has mean $1/4$ in $y$, and their sum $N_A$ uses at most $4L$ positions. At fixed $y$, the two orientations for $B$ give exactly the indicator that the predicted parity is correct. The sum $N_B$ uses at most $2L$ positions and has mean $L/2$ in $x$. All these averages involve only finite sets of bits.

The hypothetical guarantee $k$ gives $N_A+N_B\ge L$. Rigidity gives equality for **every** initial choice of the other stacks. Consequently each player outside the pair must attain the upper bound $L$ in the complementary tests. There is such a player even for $n=3$. Hold the other stacks fixed and give that player wrong parity on the two positions announced on the uncomplemented view. The two orientations at that view both fail. This contradicts equality, which applied also to this newly chosen initial stack.

On a finite board the full uniform average and disjoint teams of $2^m$ players give the exact integer score in H 134–143. Cycling the words on fixed positions gives the exact list value $n2^{-m}$.

### The single-parameter reduction, H 645–706

Use $s=(K,\sigma)$, $D=D(s,\varnothing)$ and $M=M(s,\varnothing)$. Both $K$ and $\sigma$ are in $D$ by projection. The ordinal enumeration
$$
 e:\theta\longrightarrow K\cap D
$$
in the definable order belongs to $D$. It need not belong to $M$. In particular there is no assumption that a position in $K\cap D$ is hereditarily definable. The all-zero view already gives $m$ distinct elements of $K\cap D$, since the $i$-th position is defined by evaluation followed by a specified projection. Thus $\theta\ge m$.

For $z\in(2^\theta)^M$ extend by $e$ and zero as in H 690–694. This is an operation in the ambient universe taking values in $D$. Applying the strategy on these extensions gives positions in $K\cap D$, entry by entry. Replacing them by their inverse images under $e$ gives a finite tuple of ordinals, hence a member of $M$. So is the word. The graph on the **internal** views is definable from $s$ and ordinals, and each individual input-output pair lies in $M$ by closure under finite tuples. The graph is therefore in $M$. This verifies all the hypotheses needed to apply the ZFC game bound there. Extending the resulting deal preserves every score.

For $K=\mathcal P(\kappa)$, $\kappa$ an ordinal, every $D$-position is a subset of an ordinal, hence already in $M$. This justifies the shorter proof at H 663–684. It is also a special case of the ordinal enumeration above and can be omitted if space is limited. If there is no injection of $\omega$ into $K$, then $\theta$ is finite. The finite calculation applies, also for a finite list packed into the single parameter.

### Sharpness and the scope of rigidity, H 144–166 and 703–753

Use only the fixed copy of $\omega$ in the board. A specified bijection of the reals with $\omega_1$ provides a well-order of real codes. Each $\alpha+1<\omega_1$ has a code on a subset of $\omega$. Taking the first one provides a uniform listing of each initial segment with repetitions. This avoids any simultaneous choice of countably many enumerations or of enumerations indexed by $\omega_1$. In the fixed copy of the natural numbers, the least suitable tuple in lexicographic order exists by the finite pigeonhole argument. Fixed tie breaking makes both successive maxima stable on deleting a seat other than those two. Pair the remaining seats in order, leaving the last one unpaired when necessary. Both members of each complete pair have constant stacks on the selected tuple, so exactly one scores.

The last proposition of H works with simultaneous enumerations of the finite supports. A linear order on each cube's coordinate set supplies such enumerations by sorting. Include the enumerations, the families and a strict witness in the single parameter. At an extended internal input, each support coordinate belongs to $D$ by its place in the enumeration. Every finite pattern on the reindexed support occurs on an internal stack, by using zero elsewhere. This proves preservation of centering. The finite real alphabet can be represented by Dedekind cuts of rationals, each definable by its rank in the increasing alphabet. The codes and finite arithmetic comparisons are then absolute. The two witness restrictions are $D$-definable graphs of bits on ordinals, so belong to $M$. Extension by the original witness off the enumerated coordinates recovers strictness.

### Unordered pairs and the cited example, H 755–785

The argument from a sequence of pairs with no infinite partial choice function is correct. A stack would choose its unique 1-bit in each pair it splits. Thus $r$ is finite, and $P_x(y)>Q_y(x)$ would require both $r(y)>r(x)$ and $r(x)>r(y)$. Strict inequality in the required direction holds at the two zero stacks. In the odd game with $n=2k+1\ge3$, every seat except the global maximum computes the same deletion. All remaining stacks are constant on the pair with index the maximum rank. The two opposite copy instructions require no ordering within that pair.

There is a problem with the literal group in the cited presentation. The proof on [Herrlich and Tachtsis, Proposition 18, p. 713](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0604/herrtach.pdf#page=7) describes all permutations of the triples of indices with finite supports. Given any proposed finite support, exchanging one unused row of a column with an unused row of a different column changes the column set while fixing the support. The claimed column names therefore do not have these supports for that group. For the assertion needed in H, restrict to permutations preserving each pair of columns as a block, allowing exchange of the two columns and arbitrary row permutations inside them. A condition and its image under a column exchange can then be made compatible by moving its finitely many rows to fresh ones. The construction below supplies the same pairs directly, without relying on this detail of the reference.

## Proof of the exact values with one countable forcing

### The model and its symmetries

Work over ZFC. Use the countable row set
$$
 I=\{(a,j,i,\nu):1\le a<\omega,\ j,\nu<\omega,\ i<a\}
$$
and force with the finite partial functions from $I\times\omega$ to $\omega$, stronger conditions extending weaker ones. Write $g_\rho\in\omega^\omega$ for the generic at row $\rho$. Identify its graph with a subset $x_\rho$ of $\omega$ by a fixed pairing function. Distinct rows give distinct reals by density. Put
$$
 A_{a,j,i}=\{x_{a,j,i,\nu}:\nu<\omega\},\qquad
 B_{a,j}=\{A_{a,j,i}:i<a\},\qquad
 \mathbf B=(B_{a,j})_{1\le a<\omega,\ j<\omega}.
$$
In the extension let $N=M(\mathbf B,\operatorname{TC}(\{\mathbf B\}))$. By the preliminary argument $N$ is a transitive inner model of ZF containing the sequence, each column $A_{a,j,i}$ and each individual row code. In $N$ take
$$
 K_d=\bigcup_{1\le a\le d,\ j<\omega}B_{a,j}.
$$
The blocks are disjoint, have size $a$, and the singleton blocks give an injection of $\omega$. The positions are sets of reals in $N$. The external triple indices on positions need not enumerate them in $N$.

An object of $N$ has a definition from ordinals, $\mathbf B$ and finitely many individual columns and row codes. Indeed the remaining parameters in the transitive closure are obtained from these by the coding of the sequence and of the reals. For forcing arguments we may strengthen a condition to fix the rank-segment definition code and the finitely many indices and ordinals in it. The definition is unique on that condition. This use of a fixed satisfaction formula for set-sized ranks avoids any truth predicate for the universe.

A permutation of the $a$ columns in one block, together with bijections on their row indices $\nu$, induces a forcing automorphism. It fixes the name of $\mathbf B$. When a block is outside the finite set mentioned by the parameters and a fixed condition $q_0$, these permutations fix the definition and $q_0$. Given $q\le q_0$, any prescribed column permutation in the block can be implemented so that $q$ and its image are compatible. In each target column send the finitely many affected rows to fresh rows, extending these finite prescriptions to bijections.

In particular, any finite coloring in $N$ is constant on every block of its board outside a finite set. Otherwise a condition deciding different colors on two positions could be interchanged with a compatible image assigning a different color to the same position. For the pair blocks this already precludes a choice function on an infinite subsequence, since its range would have a characteristic function splitting infinitely many pairs.

Two more consequences of these symmetries will be used below. They concern a proposed finite list of strategies defined on $q_0$.

* Let $F$ be the finite set of nonsingleton blocks of the board mentioned by $q_0$ or the defining parameters. In a block off $F$, whenever the visible stack names are preserved by exchanges within specified classes of positions, an unordered prediction must use a union of those classes and have a constant predicted color on each used class. An ordered prediction cannot name a position in a class of size greater than one. To see this, decide the finite output in the external triple indices and interchange two members of a class as above. A changed output would contradict uniqueness on a common extension. We apply this only to test stacks whose visible names are unchanged by the row moves as well.
* Choose distinct test rows $\rho_1,\ldots,\rho_n$ in the column $A_{1,0,0}$, avoiding $q_0$ and all individually named row codes. Suppose the visible stack names for player $i$ use the other test rows, $\mathbf B$ and finitely many individual columns. If $q\le q_0$ decides that player's output in the external indices, then deleting **all** entries of $q$ on row $\rho_i$ still decides the same output. Otherwise take an extension of the deletion forcing a different output. Exchange $\rho_i$ with a row of that column fresh for both conditions, all parameters and all test rows. The image of $q$ is compatible with the contrary extension and still forces the original output. The exchange fixes every column, including the one containing the test rows.

These arguments work for a whole list simultaneously. They also work when the board itself omits the singleton blocks, since $\mathbf B$ remains in the model.

### Lower bounds

Fixed $k$ positions support the ordinary target-sum strategy in groups of $c^k$ players, with arithmetic in $(\mathbb Z/c\mathbb Z)^k$. The unique sum equals exactly one target per complete group. Cycling uniformly through the words gives mean $nu$.

For unordered play with $n\ge2$, let $r(x)$ be zero if the stack splits no block and otherwise one plus the largest $j$ at which it is nonconstant on some $B_{a,j}$. Write $k=bd+t$, $0\le t<d$. As in U 94–119, each player deletes the visible seat of greatest rank, breaking ties by seat number. At that rank $r$ use the $b$ consecutive $d$-blocks beginning at $r$ and, if $t>0$, the $t$-block at $r+b$. These are $\ell$ blocks totaling $k$ positions, including when $b=0$.

All seats except the global maximum compute the same deletion, and their stacks are constant on these blocks. Group the remaining seats, including the player making the calculation, in seat order into groups of $c^\ell$. Target sums on the block colors give one success per complete group. Unpaired or leftover seats can always use fixed positions. For the list bound, give every player each possible word on its selected blocks equally often, including leftover players. The $n-1$ nonmaximum players each contribute $p$. A finite list suffices by enumerating the finite joint word choices. No order inside a block is used.

For the board consisting only of $B_{2,j}$, choose one fixed position in $B_{2,0}$ for the possible odd remainder, and start the fresh pairs at $r+1$. Whenever a fixed set of $k$ positions is needed, finitely many prescribed pairs supply it by finite choice. An injection of $\omega$ into this board would choose the first encountered member of infinitely many pairs, which is impossible. This proves the claimed Dedekind finiteness.

### Two ways to color a block

Fix a finite list on $q_0$, the finite set $F$ and the test rows as above. The necessary stack names use the following fixed assignment of digits, the same at all stages. Use a distinct natural number for each position of $F$ and for each whole block off $F$. A fixed arithmetic coding of the indices suffices. At player $i$ use the digit of $g_{\rho_i}$ with that number, reduced modulo $c$. On $F$ use each such color directly. Off $F$ a block normally receives its one color throughout.

Players 1 and 2, when present, will sometimes use a split coloring instead on finitely many nonsingleton blocks off $F$. On each such block of size $a$, identify its positions externally with $0,\ldots,a-1$. For each player $i=1,2$ fix a bipartition $\mathcal P_i$. At $a=2$ use the partition into singletons for both. At $a\ge3$ take as the first classes
$$
               C_1=\{0,1\},\qquad C_2=\{0,2\},
$$
and use their respective complements as second classes. For $a=2$ let the first class be $\{0\}$. In the split coloring, use the block digit on the first class and its successor modulo $c$ on the second.

The property needed is that **any union of classes of $\mathcal P_i$ containing at least two points meets both classes of $\mathcal P_{3-i}$**. For $a\ge4$ all four intersections are nonempty. At $a=3$ the only proper nonsingleton union is the two-point first class, and at $a=2$ only the whole block qualifies.

A profile specifies the two finite sets of split blocks. Every test deal under such a profile belongs to $N$. Away from the finitely many exceptional blocks, reconstruct it from the sequence $\mathbf B$ and the individual test rows. The remaining positions can be named individually in $N$. There is no simultaneous choice of enumerations of infinitely many blocks in this argument.

When player $i=1$ or $2$ predicts on a block off $F$, the only visible stack which might split it is that of $3-i$. Its bipartition classes are always preserved by exchanges within either class. Hence the intersection of any unordered request with that block is a union of classes of $\mathcal P_{3-i}$. If the intersection contains at least two positions, it sees both colors of player $i$'s split coloring. A constant and a split coloring of player $i$ therefore cannot both realize the specified restriction, regardless of their digits. This is the additional use of symmetry beyond the ordered restriction in U.

### Finite averaging with a hidden row

Here are details ensuring that independent finite averages can be used even though there is no measurability assumption on the strategies. This adapts U 384–432. We will decide predictions at a finite sequence of profiles. Each next profile may be selected after collecting the finitely many possible requests at the preceding one.

Choose a positive integer $H$. At each test row $i$ use a mask $h_i$ in $\{0,\ldots,H-1\}$. Maintain finite sets $D_i$ of digit indices. Each such digit has a variable default in $[c]$ and at most one exceptional mask value of its row at which a prescribed natural number replaces that default. Keep a common finite assignment off the test rows extending $q_0$. Initially all $D_i$ are empty.

For one profile, visit all mask tuples. At a tuple freeze the current $D_i$ and run through all choices of defaults on those frozen sets. For each choice form the corresponding condition, including the common assignment and all entries newly fixed during the visit to this tuple. Extend it to decide all the finitely many predictions in the external indices. This is possible since the named outputs are finite and every board position is one of the named columns. Append any new entries off the test rows to the common assignment. Add each new digit on test row $i$ to $D_i$ with its just assigned value as exception at the current mask $h_i$, leaving its default variable.

The resulting records preserve every decision already made. Indeed the entries added during a tuple have their chosen values at that tuple regardless of their eventual defaults. Later visits or profiles add only previously unassigned digits. For each final choice of masks and defaults the corresponding condition extends the deciding condition for the matching tuple and frozen defaults at each profile. The sweep is finite since the default sets were frozen at the start of each visit. At the end add any further requested digit indices with a default and no exception. All final conditions now decide both the predictions and the colors queried. There is one final condition for every choice of masks and defaults, even if several choices lead to the same condition.

Choose the masks and all defaults independently and uniformly on their finite ranges. Fixing everyone else's masks and defaults leaves the predictions for player $i$ fixed. Indeed the final conditions agree off $\rho_i$, and a decision survives deleting that row. This argument uses a single common sequence of profiles for all choices. The next profile will be chosen from the union of possibilities in a sweep, never separately for each outcome.

For one prediction at most $k$ mask values of its player can replace a queried default. Write $\delta=k/H$. Except on this event, the requested distinct digits are independent uniform colors. Each used block off $F$ and each requested position of $F$ supplies one such digit. Prescribed offsets inside a split block do not change its marginal uniformity. Any request therefore succeeds with probability at most $p+\delta$, since it involves at least $\ell$ distinct digits.

For ordered play use just the profile with neither player splitting. Off $F$ every nonsingleton block is wholly symmetric in the visible stacks. An ordered entry cannot be there. Thus $k$ independent digits are required, giving an expected total list score at most $n(u+\delta)$. Taking $H$ arbitrarily large proves the ordered upper bound. For $n=1$, either game has list value $u$ by fair finite averaging on the union of all the requested positions.

### Alternating updates for the unordered upper bound

Suppose $n\ge2$. Start with no splits. Make $T$ updates with the active player alternating between 1 and 2. After the sweep for profile $t$, collect every nonsingleton block off $F$ meeting any possible request by the active player $i_t$ in that sweep. On this finite set toggle that player's coloring between constant and split. Leave all other stacks unchanged. This defines profile $t+1$. Sweep the last profile as well.

Let $s_{t,i}$ be player $i$'s success averaged over the finite choices and the strategy list at profile $t$. Each $s_{t,i}\le p+\delta$. For an update of player $i=i_t$, that player sees exactly the same stacks at the two profiles. Its requests and predicted colors coincide, and fixing the other players' choices leaves them independent of its own mask and defaults. For each prediction there are two cases.

1. Some block off $F$ contains at least two requested positions. It was toggled. By the bipartition property one of the two profiles cannot succeed on the specified restriction. The other has conditional probability at most $p$ away from exceptional masks.
2. Every block off $F$ contains at most one requested position. Both profiles require $k$ independent digits. Their probabilities sum to $2u\le p$, since $k>\ell$ and $c\ge2$.

The same digit indices are used before and after the update. Charging up to two points on exceptional masks gives
$$
                  s_{t,i_t}+s_{t+1,i_t}\le p+2\delta .
$$
Put $d_{t,i}=p+\delta-s_{t,i}\ge0$. The two deficits on each update sum to at least $p$. Each interior profile is used once at each of two **different** players, so no deficit is counted twice. Hence
$$
 \sum_{t=0}^T\sum_{i=1}^n d_{t,i}\ge Tp,\qquad
 \frac1{T+1}\sum_{t=0}^T\sum_{i=1}^n s_{t,i}
       \le (n-1)p+n\delta+\frac{p}{T+1}.
$$

If a condition forced a list guaranteeing at least $(n-1)p+\epsilon$ in $N$ for a positive rational $\epsilon$, choose $H,T$ with $nk/H+p/(T+1)<\epsilon$. The average just obtained supplies a profile and a final condition forcing a smaller score on a deal of $N$, a contradiction. The ordered argument uses the same reasoning with one profile. This proves the upper bounds for lists. For $n\ge2$, $nu\le(n-1)p$. Taking integer parts and using the deterministic lower bounds proves the theorem.

All arguments concern set forcing over ZFC and the definable inner class $N$ in its extension. The rank-segment codes above make the assertions about individual parameters uniform. The forcing theorem gives the stated relative consistency implication without assuming the existence of a transitive set model of ZFC.

## Comparison with the arguments in U

**Lower bounds and rounding, U 94–119 and 153–178.** The finite-block deletion works for all remainders, including zero. With $p=1/c^\ell$ and $u<p$, adding $u$ to $(n-1)p$ cannot reach the next integer. Hence the older interval already determines the deterministic guarantee. In the version without singleton blocks, replace every instruction to use fixed singleton blocks by fixed distinct positions chosen from finitely many pairs. No infinite choice is required.

**The original symmetry argument, U 181–266 and 287–324.** The closure of the preliminary forcing in the ZFC-only proof prevents new sequences of ordinals of length below $\lambda$. The later forcing has size $\Theta<\lambda$, so the stated bound on codes of nice names for reals suffices. Parameters for the reals may therefore be given names on the second factor alone. Moving fewer than $\lambda$ row indices off a given condition justifies the two symmetry conclusions there. The reconstruction of a stack from one real and a finite set of exceptions uses that the original inner model contains all the ambient reals. In the smaller model above there is no such requirement. Only the explicitly constructed test stacks have to belong to the inner model.

There is a useful strengthening of U 257–266. In the original model, off the finite support of the list, the unordered domain and predicted colors respect all the visible color classes of each block. Indeed encode the visible stacks by real parameters and a finite list of exceptional block tables. On a specified block write the table as a finite graph on its individual columns. A permutation preserving the visible colors preserves this graph, even though it may move individual columns. Use the same compatibility argument after moving row indices. This yields precisely the extra symmetry used in the alternating updates.

**The original Cohen extension, U 335–434.** For a fixed input set of $n-1$ labels, the union of all forbidden sets is countable. The finite-set selection induction works because the $(n-1)$-subsets of an $\aleph_{n-1}$-sized subset, for $n\ge2$, forbid at most $\aleph_{n-1}$ points in total. For $n=1$ the input is empty. The antichain avoiding the hidden label then fixes the prediction once a final condition is restricted off that label. The sweep at U 393–404 is valid with the frozen default sets specified there. In the second pass the first player's earlier decisions continue to hold, since only its own stack construction changed.

To obtain the exact list value in this original model, fix a finite support witnessing the stronger visible-class property above. Include the corresponding ground-model finite data and all finite choices of split blocks for the two active players in the antichain selection. There are still only countably many choices per input. Replace the two passes by the finite sequence of sweeps and toggles. The same proof applies. The smaller forcing above needs no antichains because deleting the hidden row already preserves each decision.

**Measurable variant, U 81–92 and 121–152.** The alternating calculation works equally when one has the stated external measurability and the stronger visible-class property. Use independent digits with the indicated offsets. At a step choose a finite set of blocks capturing all requests of the active player with probability $1-\eta$ or greater, by continuity from below. Toggle on those blocks. The two active scores sum to at most $p+2\eta$, by conditioning on the other stacks. All single scores are at most $p$. Let $\eta$ tend to zero and the number of updates tend to infinity. This observation concerns the score argument conditional on the stated measurability hypothesis. The theorem above uses no such hypothesis.

## An alternative using one random real

One can also replace the Cohen forcing and the finite sweeps by a countable product of independent random rows. This gives a separate verification of the averaging step. At each row take independent digits, one for each $(c,m)\in\{2,3,\ldots\}\times\omega$, uniform on $[c]$, and code the array by a real. Force with the product measure algebra. Use the same columns, blocks and inner model. The following elementary fact supplies the symmetries.

Suppose a Boolean event is invariant modulo null sets under all finite row permutations within each of finitely many specified infinite pools of rows. Then it has a representative measurable off those pools. To see this, approximate its indicator within $\epsilon$ in $L^2$ by a finite cylinder indicator. Take $r$ copies of the cylinder by moving the finitely many pool rows to disjoint fresh rows in their own pools. Each copy has the same approximation error. Conditional on the outside rows the copies are independent with the same mean. Their average differs from that conditional mean by at most $1/(2\sqrt r)$ in $L^2$. Thus the original indicator is arbitrarily close to the closed subspace of outside-measurable functions.

Use the Boolean event $E$ that a fixed rank-segment code and its parameters define a unique list with the claimed excessive guarantee. If a witness exists with positive Boolean value, there is such a code and parameter specification with $\Pr(E)>0$, by deciding them below a nonzero condition. Use **$E$ itself** in the averaging. An arbitrary smaller condition need not possess the symmetries.

For a block outside the parameter support, the event $E$ intersected with any specified output event is invariant under finite row permutations within each of the block's columns, on the test profiles used above. The fact just proved makes that event insensitive to the entire block of rows. A column exchange preserving the visible color classes therefore cannot change the output. The same argument for a coloring gives eventual constancy.

For player $i$, intersect $E$ with the event of a particular request including the predicted colors. This event is invariant under finite permutations of unused rows of the test column, reserving as fixed the finitely many parameter rows and the test rows of the other players. The hidden row is in the unused pool. Thus the joint event is independent of that row's digits. There are countably many possible outputs in the external indices, so the score calculation conditional on $E$ uses ordinary countable partitions in the ground measure algebra. The finite truncation and toggling argument for the measurable variant applies with probabilities conditional on $E$. This contradicts the alleged guarantee. No arbitrary function of the ambient real variables has been assumed measurable.
