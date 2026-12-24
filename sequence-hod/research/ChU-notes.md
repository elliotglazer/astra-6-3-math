# A lower bound by deleting one term of a stream

See [the inventory](ChU-ledger.md) and §36 of [the paper](../manuscript/sequence-hod.pdf). These calculations use two different parameters, the diagram $p$ in the surrounding universe and a set $r$ of streams in its Chang model $C$. Only the latter is used as a parameter for HOD in $C$.

## 1. Why the finite tests suffice

The class of collapsed values can contain sets outside $C$. To see how much truth survives when moving positions in lists, use the literal test $\operatorname{Hist}(\xi,H)$ as one of the formulas. The value $H(\xi)$ codes the last stage and its satisfaction table, even at a limit stage. Preservation of ordered pairs and membership carries the graph entries. All the components of an assignment travel with the same map, because the syntax uses finite nested pairs and zero as terminator. Since both histories are genuine, each formula code in the first table at an assignment occurs in the second at the image assignment, with the converse by reflection of membership. This gives elementarity at this pair of stages for every code.

Now choose the fixed rank decoder of D:parameter. Its inputs consist of a parameter $r$, ordinal coordinates and the formula number for a definition over a set. The decoder itself is one formula over $C$. Reflect its assertion with uniqueness to a sufficiently high construction stage containing all the data. The image of its answer is the unique answer to the same formula at the image stage. When comparing two maps, it suffices to equate the images of the inputs and the index of this one reflecting stage.

## 2. Using intervals instead of isolated positions

Write $h_a$ for the ordinal represented by the distinguished term with list $(0,a)$. An increasing continuous map $e$ fixing zero and sending successors to successors determines $j_e$ on all the collapsed values. The map fixes ordinals below $h_a$ when it is the identity through $a$. For each such ordinal apply clause 4 to the original name and its transported version. The tail of its name, however long, is irrelevant here.

The intervals $I_i=[a_i,a_{i+1})$ can be arbitrarily long. Their starting points are successors and their lengths are nondecreasing. We can copy each whole interval into the next while preserving offsets. A jump just at the next starting point preserves continuity, and continuity at $\sup_i a_i$ follows because the images are cofinal there.

The comparison of $e_{n+1}$ with $e_n$ tests two copies of one name. Apart from block $n$ the copies match index by index. On block $n$ the left copy lies strictly before the right copy. Each other block stays on the correct side of both copies of block $n$. This concerns the order of entries in the lists, including their cross comparisons.

For each block allow a choice of the initial segment of block $2i$ or block $2i+1$. Any prescribed bits give one legitimate map. Changing just bit $n$ from zero to one gives exactly the pattern just described. If infinitely many changes gave unequal values for the name of one ordinal, choose each of those bits initially on the larger side. That is a single subset of $\omega$ by Separation, with the comparisons defined by the diagram. Reverse the bits at the first, second and subsequent differing indices in order. The equality of patterns ensures the comparison at each step still has the predicted sign. This produces a descending sequence of ordinals. In particular the images of the reflecting index in §1 eventually stabilize too.

## 3. Why the parameter is a tail class

Put $z(i)=h_{a_i}$ and $\lambda=\sup_i z(i)$. The range of $z$ is cofinal, so retaining $z$ itself would destroy regularity. Use the equivalence class $r$ of sequences in $\lambda^\omega$ that are eventually equal to $z$. Work with $B_r=\mathrm{HOD}^C(r)$. The difference between allowing $r$ in definitions and requiring hereditary membership of $r$ is essential.

Deleting entry $n$ and deleting entry $m$ give sequences eventually equal to one another. They need not be eventually equal to the original sequence. Thus all images $j_n(r)$ agree. This is the precise equality needed by the stage argument. If $f:\lambda\to\alpha$ belongs to $B_r$ and $\alpha<\lambda$, take $n$ past the stabilization threshold for $f$ and large enough that $\alpha<z(n-1)$. The two equations
$$
 j_n(z(n))=z(n+1),\qquad j_{n+2}(z(n+1))=z(n+1)
$$
give equal arguments for the common image function. The original answers are fixed, so they agree. A comparison with the deletion at $n+1$ in place of $n+2$ would not give these same arguments.

For any internal binary test on $\lambda$ the eventual bit is thus well defined. Its value is a function of the tail class. For an internal list of length $\beta<\lambda$ of sets having bit one, consider the single test taking values in $\beta+1$ which returns the first omission with default $\beta$. This test stabilizes as well and only the default is possible. This gives completeness in $B_r$. For comparison, in $C$ the final segments above $z(i)$ give a countable sequence of members with empty intersection. The sequence of final segments cannot belong to $B_r$.

## 4. Using the same choice ground

For each such $r$ the parameter lemma [D01](D-ledger.md) gives an extension of the same $B=\mathrm{HOD}^C$ witnessing the possibility of a measure at $\lambda$. Work in $B$ with the class $T^B$ of ordinals which are measurable in some set forcing extension, testing this by the forcing relation. Taking the first position freely, $T^B$ is unbounded. This is the input to [D18](D-ledger.md).

In the resulting inner model $D$ the measurable cardinals are cofinal in the ordinals. To find a height, take a new sequence with a $D$-measurable between each pair of successive distinguished ordinals. The supremum is measurable in a new $B_r$ and hence inaccessible in $D$. For instance a failure of strong limit in $D$ gives by its Choice an injection into a smaller power set persisting in the extension. The measurable limit points in the sense of $T^B$, the inaccessible limits in $D$ and the measurable cardinals in the various $B_r$ have different meanings. Section 36 uses only the last property to infer inaccessibility in $D$.

To obtain the final rank in ChLow:limits, choose the intervening points from the inaccessible limits just obtained in $D$. These are unbounded, since the starting position was free. The last rank satisfies every ZFC axiom by the single theorem about inaccessible ranks expressed in $D$ using set satisfaction. All the lower witnesses and their completeness tests are present. The sequence choosing the height can lie outside the resulting model.

The same choice of positions can be made with $T^B$ as the class of intervening ordinals. Any **one** inner model that sees every such forcing possibility as an actual measurable therefore sees measurable limits of measurables. This is a conditional consequence, separate from the set model construction.
