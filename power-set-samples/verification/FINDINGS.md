# Findings

* Lemma 2 of [One more sample](../papers/One_more.tex) is correct as stated for available relations. Lean uses its argument, including the two descents through one failure table.
* The row clause is needed there only for nonempty faces that do not pass their own anchor. The new index need not exceed the old maximum. This agrees with the remark in [Sampled faces](../papers/Sampled_faces.tex), Section 2, and lets one Lean proof cover both rules.
* The formula interpretation also avoids late indices. To code $(x,y)$ let $a$ have first member $x$. If $y<a$, a code for the pair $y,a$ lies above $a$ and has first member $y$. Otherwise any label with first member $y$ lies above $a$.
* The finite form of the bound uses 13 spare samples after the given solution, or 18 from the nonincidence matrix. We have not tried to reduce these numbers.
* Replacement needs clause (b) only in the form that a definable function on an initial segment of labels is bounded.
* The Power Set step does not need ordinals. Subsets of an initial segment have canonical labels, compared lexicographically, and these labels are bounded once the projection uses one more sample.
* When power sets exist, every unbounded class has two labels whose rows agree below a given bound. Then lists can be built without the reserved places of [III](../papers/Unary_threshold.tex), Section 4. The same lists pass for every delay.
* The two finite rules enter the interpretation only through two principles. Bounded classes are rows arbitrarily late, and a definable family of nested rows is bounded if its rows differ early enough. For the diameter-edge condition both hold for rows without their greatest member.
* For that condition one list and one simplex work for either tested sample and every target spanned by labels up to the anchor.
* For the six-vertex rule the anchor of clause (b) can be `max F` in both uses. This agrees with the restriction allowed in the theorem of [One more sample](../papers/One_more.tex).
* For one motion the block lemma is needed only as a test for zero. Potentials with values one, zero and minus one separate two different blocks, so powers of ten are not needed.
* In the pair codes it is enough to read the first row member in each block. The first two members are used only in the two-stage bound.
* Every sixth sample of a chain for one motion satisfies the rule with two costs, after enlarging the tables to all bounded ones with available level sets. The formula interpretation is then the same.
* The Power Set step for one motion can be separated from the cuts. Any family of rows nested below $h$ is copied with each $d\le h$ replaced by a label for $\{d\}$, and the two-stage bound applies to the copies.
* One list passes both the six-vertex rule and the rule with one motion, for every delay.
* The configuration of three copies has an explicit Gram matrix. If all vertices have norm $r$ from a common centre, products $r^2+1$ minus half the squared distance within copies and zero between them are positive definite, and small changes keep them so. Centring at the centroid saves the last dimension, so no equilateral triangle is needed.
* For the lower bounds on arithmetic it is enough to test tables obtained in finitely many steps from the generators, and in them only entries at a standard distance from each other. The large diagonal of the Gram matrix is removed first.
* The universe can be chosen after the arithmetic sentence. Then only finitely many existential formulas need witnesses in the next size, and no truth definition or elementary diagram is used.
* The reservation argument of [III](../papers/Unary_threshold.tex), Section 4, is correct in the form checked in Lean. The order of choices is as in the paper. A finite set of possible ordinary requests is fixed first, then the next size is given, and then the reserved places are filled.
* That argument works with types of one fixed rank at all stages. The remaining places can be filled with labels of one colour, so they need not be chosen before the colours.
* It needs a bound on the number of requests that does not depend on the sample. Finite sets with counted members give one, and only finite subsets of a set are collected.
* The upper bounds need no definable well-ordering of the universe. Let the rows list, for each ordinal in turn, the classes given by types of a fixed rank in the rows so far. This is a recursion on ordinals. Reflection makes every bounded class of that rank a row arbitrarily late, and for ZF Power Set gives two labels with the same row below any bound.
* Tables in the least spaces depend only on types even when linear combinations have a nonstandard number of terms. The proof needs only that equal terms have equal sums.
* The lists for the six-vertex rule also satisfy the diameter-edge rule, with nothing added. A face with positive tilt consists of first members of classes, and its class is given by types of the next rank. The separate requests for subsets of first members in [V](../papers/Diameter_faces.tex), Section 3, are not needed in the upper bound.
* For diameter edges the matching upper bound without Power Set holds whether dimension is tested on the second or the third sample. In the second case the two members with equal projections are taken from the last sample tested.
* That projection fixes faces inside the target follows from diagonal dominance, by comparing the greatest and the least entry of a relation. No determinant is needed inside the model.
* The same lists satisfy the rule with one motion inside every model, again with nothing added. For a square at a label $x$ and the origin, the turning label is found from the type of the pair $x,x$, with the first label as the other member of the request.
* The origin can be removed without using that labels are integers. The argument needs an order with a first label, samples that grow, and bounded tables.
* In the standard model, tables with natural entries up to a constant and a positive factor give the same tests as integer tables.
* No upper bound uses the axiom of well-orderings. With the lower bounds this shows that choice proves no new arithmetic, without the constructible universe.
* The count for [three sizes](../papers/Unary_threshold.tex) applies at every sample followed by two others, so $n_{i+1}\ge5n_i+1$ there. The criterion is the same for one motion. For three sizes the configuration $a=1$, $b=6$ needs a separate argument, since the face tested by clause (b) then has only three rows and no relation of the required kind.
* In the ultraproduct every lower label is a natural number of the interpreted universe. So a witness that exists there for a number below the first size lies below a standard size, and this bounds provably total functions by the sizes of finite lists. The fast growth assumed of the sizes in the lower bounds is not needed for this, because pair codes already force it.
* Min-plus products measure distances. With $r$ rounds a table gives the capped distance $\min(e,x-y)$ for each $e\le2^r$, and second differences in $e$ give single distances. No truncation of tables is needed.
* Rows for unions of types need no quantifier over sets of types. It is enough that each row which is a union of types can be extended by one bounded type. So the condition on lists becomes first order in the labels.
* Strictness needs no incompleteness theorem. The sentence on certificates for the third sample separates the two theories. In the proof that ZFC has these certificates, Power Set is used only to obtain an uncountable ordinal. Below the first one, a countable family of requests has bounded answers, and equality of types is a set, so types of all internal finite ranks are available at once.
* This construction cannot give the fourth sample, since ZFC does not prove the sentence for it. Two labels of an unbounded class can be made to agree on any finite set, but not, in every model, on an infinite countable set.

## Open checks

* The least sizes for four or more samples. The lower bound $n_{i+1}\ge(1+2^{2^r-1})n_i$, when $r+2$ samples follow, uses only order. Rows should give more.
* Diameter edges with arbitrary lengths, where real tables replace integer ones.
* The four cited papers were copied for reference. Of these, only the truncation lemma has been checked here.
* We know of no independently studied geometric principle equivalent to the diameter-edge condition.
