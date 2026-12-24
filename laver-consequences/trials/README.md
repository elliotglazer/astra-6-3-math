# Finding PA proofs of Laver bounds

Suppose a proof in B. Hu’s huge-cardinal theory establishes that every input has a tuple of witnesses for a bounded arithmetic test. [`hugeStandard`](HugeStandard.lean#L33) gives a **positive standard integer** $n$ for which **PA proves** that every length-$n$ trial admitting an input has witnesses below its table level. The bound applies to each component separately. This step requires no LT.

The [verified search](TrialSearch.lean#L12) returns the length and a checkable PA proof tree. This completes the search assertion of [Theorem 13](../manuscript/laver-consequences.pdf#page=13) in Hu’s calculus. A proof in PA of the existence of a suitable length would by itself allow a nonstandard length in a nonstandard model. Here the integer is chosen outside PA and occurs as a numeral in the proved sentence.

## Statements

* The [input](HugeStandard.lean#L15) is the existence of a standard proof accepted by Hu’s `HUGE.prfHuge` for his translation of $\forall x\,\exists\vec y\,p(x,\vec y)$. A [witness block](WitnessBlock.lean#L10) uses one constructor per existential and ends with a bounded matrix in arithmetic with exponentiation. For example, two successive `witness` constructors applied to `matrix p` bind the last two arguments. In $p$ the slots are the second witness, the first witness and the input, in that order.
* The [output](WitnessBlock.lean#L80) universally closes Hu’s 33 trial slots. For each trial of length $n$ at level $s$ and each admitted $x$, it asserts $\exists\vec y<s\ p(x,\vec y)$. [`noBadAt`](WitnessBlock.lean#L85) verifies this reading in every PA model. [`hugeSingle`](HugeStandard.lean#L38) extracts the single-witness certificate for the original matrix. The [output check](TrialSearch.lean#L19) also gives the PA derivation for the length returned by the search.
* For one witness, [`hugeTail`](HugeStandard.lean#L44) additionally assumes LT, the unboundedness of first-row periods in the ordinary natural numbers. It gives a standard $c$ for which PA proves the [comparison](Finite.lean#L56) below. [`hugeExclusion`](HugeStandard.lean#L50) keeps a prescribed $c$ if the comparison is true in the ordinary natural numbers. Write $T(k,t)$ for the assertion that $t$ is positive and the first row of the Laver table of order $t$ has period at least $2^k$.

$$
\forall k\ge c\ \forall t\ \bigl(T(k,t)\to
  \forall x\le k\ \exists y\ (y+1<t\land p(x,y))\bigr).
$$

## The long range in Theorem 14

Given the same huge-cardinal proof, assume LT for preprocessing. [Theorem 14 in Lean](Theorem14.lean#L134) gives the following bound in the ordinary natural numbers. Let $\ell$ be the length found above, raised to six if necessary. Use equation (15) on [page 15](../manuscript/laver-consequences.pdf#page=15) with this $\ell$.

$$
H=\ell+1,\quad \delta=1+H2^H,\quad a=H+(\ell+2)\delta,\qquad
\lambda_0=0,\quad \lambda_{j+1}=q(\lambda_j+1)-1,\quad b=\lambda_{a+\delta}.
$$

Here $q(k)$ is the first positive order with a hit at $k$. Let $N_0$ be the first scale $2^{2^m}$ at least $\max(16,b)$ and set $k_0=bN_0+2$. Given $k\ge k_0$, let $N$ be the largest such scale with $bN+2\le k$, and put $i=\log_4 N$. At every positive order $s$ with first-row period at least $2^k$,

$$
\forall x\le 2^{d_i}\quad \exists\vec y<s-1\quad p(x,\vec y).
$$

Here $d_0=1$, $d_{i+1}=f^{\circ 2^{d_i}}(d_i)$ and $f(v)=v2^v$. The [index estimate](ScaleIndex.lean#L86) gives $k\le d_i$, so the interval contains every input through $2^k$. Taking $s=q(k)$ gives the paper's bound.

* [The finite version](Theorem14.lean#L110) works for every certified $\ell\ge6$ and needs only a finite list of positive period tests. The list may even use upper bounds in place of least orders. [The search for least orders](RangeCutoff.lean#L13) recovers the stated orbit under LT.
* [Padding](Theorem14.lean#L77) is justified by truncating any longer trial without changing the level or the admitted inputs. For lengths one through five this recalculates $k_0$ at six. The original smaller cutoffs for these lengths are unverified.
* This long-range conclusion is a theorem about standard inputs. The PA derivability theorem for term-sized intervals below has a separate proof and cutoff.

### How the long trial is built

1. [ScaleRows](ScaleRows.lean#L110) interprets the [row laws](../lean/Consequences/Rows.lean) in Hu's certified table. Extend row actions by the identity above the table order. Hu's consecutive images and square scales then give the hypotheses of the [line construction](../lean/Consequences/Scaling.lean#L163). Its output consists of $d_i$ three-point steps from $1$ to $j(N)$ with critical point zero.
2. The formal trial has height $\ell$ and Hu's observations are spaced two columns apart. Write $\delta'=1+\ell 2^\ell$ and $v=\ell+(4+2\ell)\delta'$. [The budget inequality](LongTrialRange.lean#L21) gives $v+\delta'+3\le a+\delta$. Consequently the required preliminary orbit fits within the list in (15). The [working table](LongTrialRange.lean#L44) uses an earlier orbit value $b'<b$ and order $q(Nb'+1)$, strictly below $s$. This also handles equality $N=b$.
3. On the resulting orbit $\alpha$, Hu's synchronized motion sends the base column to its target and $\alpha_v$ to $\alpha_{v+\delta'}$. The [transport row](LongPrefix.lean#L67) sends $0,1,j(N)$ to $\alpha_v,\alpha_{v+\delta'},\alpha_{v+\delta'+1}$. The first of these points is above both columns. Each transported step therefore [copies the entire path](LongPrefix.lean#L42) while preserving the motion on the columns. Starting with one motion, [doubling](LongPrefix.lean#L107) gives exactly $2^{d_i}$.
4. [Compose the rows in reverse order](LongPrefix.lean#L55) and apply Hu's trial construction to the resulting path. The one trial admits the endpoint and hence every smaller input. The PA certificate supplies the witness tuple at each such input.

## PA proofs for term-sized intervals

Fix an arithmetic term $t(k)$ built from numerals, addition, multiplication and exponentiation. Given the same huge-cardinal proof as above, assume LT externally. The [cutoff calculation](RangeCutoff.lean#L42) produces a standard $K$ for which **PA proves**

$$
\forall k\ge K\ \forall s\ \bigl(T(k,s)\to
\exists z\ (z+1<s\ \land\ \forall x<t(k)\ \exists\vec y<z+1\ p(x,\vec y))\bigr).
$$

For example, take $t(k)=2^k+1$. [One bound](RangeCutoff.lean#L56) then works simultaneously for all $x\le 2^k$. The same calculation works for any fixed height of iterated exponentiation. The length and cutoff can depend on the term. This gives the exponential consequence of [Theorem 14](../manuscript/laver-consequences.pdf#page=15) by another argument.

There is also a restriction on possible independence examples. [For every prescribed standard cutoff](RangeExclusion.lean#L45), under the same hypotheses the displayed sentence holds in the ordinary natural numbers **if and only if PA proves it**. For a cutoff below $K$, one standard hit at $K$ bounds the least relevant table order at each missing index. [Finite checking](RangeExclusion.lean#L13) therefore suffices even in a nonstandard PA model. The equivalence is external and concerns this family of sentences.

## Proof search

Hu's [outer PA calculus](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LT/PA.lean) has inductive derivations. [ProofTrees](ProofTrees.lean) encodes finite trees in prefix order using Hu's numerical list constructor. [ProofCheck](ProofCheck.lean#L45) checks a sequent by inspecting the last rule and checking its premises. It covers all 11 Peano axiom constructors and all 17 deduction rules, including weakening and the fresh-variable rule. [Soundness](ProofCheck.lean#L77) and [completeness](ProofCheck.lean#L114) identify acceptance exactly with derivability.

[ProofSearch](ProofSearch.lean#L55) enumerates natural numbers. Each code supplies an index and a proof tree. Every pair occurs by the prefix decoding lemma and Hu's projections. The index $i$ selects length $i+1$. The existence proof guarantees termination and is erased from the computation. The first accepted **code** need not give the shortest length. Small executable examples check rejection, discharge and search. The exhaustive enumeration is impractical for the full trial sentences.

## Where the uniformity comes from

1. [Uniform](Uniform.lean) proves that a positive standard certificate exists exactly when every trial of nonstandard length succeeds. Shortening a trial preserves the input and level. In the other direction a [free ultrafilter](Free.lean) and [Łoś’s theorem](Product.lean) combine a family of failures into one nonstandard failure.
2. [Capture](Capture.lean) keeps the offending input fixed. Overspill pays for a single nonstandard diagram using Hu’s scoring machinery. On ordinary names, the prescribed witness for failure of a universal formula again has an ordinary name. This gives the [truth lemma](TraceWorld.lean), the shift and three elementary segments.
3. [MoveWorld](MoveWorld.lean) and [InnerMotion](InnerMotion.lean) preserve the shift and its coded graph through Hu’s extensional quotient and the internally well-founded part. The resulting [ZF model](TraceZF.lean) may be externally ill-founded. For [replacement](SegmentZF.lean), an elementary segment contains each unique output on old inputs. Separate the range on that segment.
4. [InnerNumbers](InnerNumbers.lean) embeds the model’s naturals in the PA model, preserving order, zero and successor. Its image contains the offending input and stays below a common bound on which no witness exists. The image need not be assumed initial.
5. [Plots](Plots.lean) reads the three stored operation graphs. [Iteration](Iteration.lean) proves closure under each operation by induction on a formula about the stored graph. The external labeling is unavailable as a separation parameter. [FiniteGraph](FiniteGraph.lean) restricts the graph to an internally finite interval and shows that any competing recursion agrees. [Calculations](Calculations.lean) identifies the results with Hu’s set-theoretic addition, multiplication and exponentiation.
6. [BoundedSearch](BoundedSearch.lean) finds a label witnessing any nonempty bounded definable search with labeled parameters and bound. For a failed universal use the negated formula. [ValueTransfer](ValueTransfer.lean) then proves agreement on every ordinary bounded formula. [countermodel](ArithmeticFailure.lean#L83) gives a model refuting the translated totality sentence.
7. [SegmentRanks](SegmentRanks.lean) supplies the reflection hypotheses of Hu’s rank identification theorem. Write the marked sets as $a=V_\alpha$, $b=V_\delta$ and $j(b)=V_\tau$. Since $a\in j(a)$, uniqueness of rank stages forces $j(\alpha)\ne\alpha$. The least moved ordinal $\kappa$ is at most $\alpha$. Thus $j^i(\kappa)\subseteq j^i(a)\in b$, so $j^i(\kappa)<\delta$ for each standard $i$. [CriticalOrbit](CriticalOrbit.lean#L64) constructs a set coding each finite orbit. Together with [internal elementarity](Widths.lean) at all internal widths, this gives [every standard embedding axiom](CriticalOrbit.lean#L92).
8. For a tuple use the auxiliary matrix $q(x,z)\equiv\exists\vec y<z+1\ p(x,\vec y)$. Given witnesses in the set model, [collect](TupleStandard.lean#L18) bounds their labels and the input label by their maximum. This covers even the empty block. Soundness now rules out failure for $q$. Since $z<s$ implies $z+1\le s$, [standard](WitnessBlock.lean#L101) yields the separate bounds by PA completeness. The [trial formulas](TrialSentence.lean) express the orbit of an arbitrary nonidentity row and the admission path.

## From the huge-cardinal proof to the trial model

1. [SourceSyntax](SourceSyntax.lean) assigns an arithmetic code and a set sentence to the input. [SourceGraph](SourceGraph.lean) constructs the translation trace using Hu’s rules for terms, bounded matrices and unbounded quantifiers. [`hugeProof_iff`](HugeStandard.lean#L20) allows any conclusion related to that arithmetic code by Hu’s graph. Uniqueness identifies it with the displayed translation.
2. Hu’s [toEmbeddings](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/Transfer/Forward.lean) transfers the proof of that same sentence from `HUGE.prfHuge` to `LaverReflection.prfTE`. This uses Hu’s [seed construction](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/HUGE/Seed/Finish.lean) and [removal of choice](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/CHOICE/Arithmetic.lean).
3. The B checker uses different names and templates. [TapeCodes](TapeCodes.lean) compares syntax one constructor at a time, avoiding evaluation of the enormous numerals. [TermConversion](TermConversion.lean) and [MatrixConversion](MatrixConversion.lean) adapt Hu’s [bounded translation](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/GROWTH/Witness/ArCompile.lean) to an ordinary finite syntax tree. [ProofConversion](ProofConversion.lean) iterates his [binder comparison](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/GROWTH/Witness/ArBind.lean) through the whole existential block and applies his [proof replay](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/GROWTH/Witness/ArInput.lean). Hu’s [compileOne and compileBoth](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/GROWTH/Witness/Compile.lean) handle one and two witnesses with internal substitution certificates. Here the given syntax tree lets us retain the output formula for any standard finite number of witnesses.
4. [TargetSemantics](TargetSemantics.lean) reads that output in the trial model, where the naturals may be nonstandard. The first three variable names are local to arithmetic operations. The proof checks the remaining assignment after every binder. [TargetFailure](TargetFailure.lean) transfers the resulting totality statement to the bounded agreement argument above. The intermediate [embedding-theory theorem](ProofConversion.lean#L48) uses the original embedding proof predicate.

## Why the interval argument works

A trial admitting $k$ might fail to admit $2^k$. Instead [search for a length](Range.lean#L72) with the stronger bounded test

$$
R(i,z)\equiv\forall x<t(i)\ \exists\vec y<z+1\ p(x,\vec y).
$$

Suppose a trial of nonstandard length fails this test. Its set model contains a preimage of the offending $i$. By closure under term evaluation, it also contains a preimage of $t(i)$. In that model [induct on the endpoint](Interval.lean#L82) of the interval. For the empty interval use zero. At a successor keep the larger of the old bound and the labels of the new witnesses. The maximum is itself a label. The induction formula quantifies over the model's naturals and never mentions the external labeling.

The key point is to [transfer the entire bounded universal](Interval.lean#L54) at once. This gives $R(i,z)$ even for PA inputs with no label. All labels lie below the trial level, contradicting failure. The resulting [certificate](Range.lean#L14) requires no LT.

Let $n$ be the length returned by this second search, $H=\max(6,n)$, $\delta=H2^H+1$ and $d=H+(4+2n)\delta+3$. Starting at $u_0=0$, take $u_{j+1}+1$ to be the [first positive order](RangeCutoff.lean#L30) with a hit at $u_j+1$. Write $U=u_d$ and $W=32+U+\delta(H+1)$. Then $K=W^2U+2$ works. [The finite version](Range.lean#L81) needs just these $d$ hits and allows upper bounds in place of least orders. Hu's [small trial construction](LocalTrial.lean#L75) now only has to admit $k$ itself. One can [search for a proof](RangeCutoff.lean#L52) at this exact cutoff.

No particular huge-cardinal proof of a combinatorial theorem is supplied here.

## Dependencies and replay

This development builds on [B. Hu’s Laver reflection formalization](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b), pinned at commit `90b46bfe40481994ea73a3d79de9dd3b9ff8423b` with Lean 4.34.1. Hu supplies the arithmetic evaluators, trial and scale definitions, small-trial construction, scoring, matching quotient, satisfaction tables, rank identification, critical graph lemmas and proof checker. [Capture](Capture.lean) adapts the proof in Hu’s GROWTH/Witness/Model and [Reading](Reading.lean) adapts GROWTH/Witness/Induction to a single sample. The local proofs use the original tests for the three operations and bounded witness search.

From this directory, with a local checkout containing the pinned commit, run

```sh
set -eu
log=$(mktemp)
bash check.sh /path/to/laver-reflection > "$log"
tail -n "$(wc -l < axioms.txt)" "$log" | diff -u axioms.txt -
```

[check.sh](check.sh) exports the pinned commit to a temporary directory. [focus.py](focus.py) limits that build to the dependencies used here. It replaces the exponent-zero proof by [direct verification at order one](GroundPeriod.lean), narrows imports and omits downstream applications in the growth, reflection and proof comparison files. It keeps the proof of `toEmbeddings` intact and imports the definition of `Checked` directly in ArInput. No proof is replaced by an assumption. The replay also compiles the standalone Basic, Rows and Scaling sources under Hu’s pinned toolchain. The optional `FULL_HU=1` build retains those dependencies and has not been verified. [replay.sh](replay.sh) builds each local file in order with warnings as errors and checks for `sorryAx`. The [axiom report](axioms.txt) records the dependencies of selected theorems.
