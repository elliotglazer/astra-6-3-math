# One more sample for Power Set

Research draft 0.1.0 · 21 December 2026

[Main paper](papers/One_more.pdf) · [TeX](papers/One_more.tex) · [Lean proof of Lemma 2](formal/TwoSteps.lean) · [Claim inventory](verification/CLAIMS.md)

Take a finite list of nested samples of ordered labels, with a row of earlier labels attached to each label. Three tests on consecutive samples are imposed for every standard length. The papers show that the arithmetic strength of the resulting scheme over PA depends on the last sample used by the projection test. **Stopping at the third sample gives the arithmetic of ZFC without Power Set. Using the fourth gives the arithmetic of ZFC.**

The step from three to four samples rests on a bound for common witnesses ([Lemma 2](papers/One_more.pdf)). If available relations $R(z,a)$ and $S(z,b)$ have a common solution $z$, with $a,b$ in the $j$th sample and $j\ge 3$, then they have one in sample $j+2$, however late the original solution occurred.

**Lean proves this lemma** and one direction of the threshold in terms of models. If lists of unbounded length pass the tests, there is a [model of ZFC without Power Set](formal/Compactness.lean), and a [model of ZFC](formal/Compactness.lean) when the projection uses the fourth sample. The proof forms an infinite chain of samples and interprets set theory in it.

**The diameter-edge condition is treated in the same way.** Lean states it with points in Euclidean space, the two prescribed lengths and orthogonal projection, and proves the [corresponding implications](formal/Simplex.lean) and the [existence of lists](formal/EdgeExistence.lean).

**One repeated cost suffices.** For the rule with squares in place of products, Lean proves the [same implications](formal/MotionExistence.lean) and that lists exist. This is the matrix form of [One label and one motion](papers/One_motion_threshold.pdf). Lean also proves that for a simplex in dimension $3N+2$ it is [equivalent](formal/Motions.lean) to the condition on shortest broken paths under isometries of order three, and that [lists satisfying the Euclidean rule](formal/MotionLists.lean) exist.

**Lean also proves the lower bounds on arithmetic for the rule with three tests.** Take any model of PA in which every unbounded definable class contains passing lists of each standard length. It satisfies [every arithmetic theorem of ZFC](formal/ArithmeticStrength.lean) when the projection uses the fourth sample, and every one of ZFC without Power Set when it stops at the third. The natural numbers of the interpreted universe are matched with a cut in an ultrapower of the given model. The scheme [holds in the standard model](formal/ArithmeticStandard.lean).

**Both comparisons are exact for this rule.** An arithmetic sentence is true in all models of PA with the scheme if and only if it is true at the natural numbers of all models of the set theory. Lean proves this for [ZFC](formal/UpperBound.lean) with the fourth sample, and for [ZFC without Power Set](formal/Reserve.lean) with the third. In both cases the natural numbers of every model of the set theory, standard or not, satisfy the scheme. As in the papers, each sample has as many upper labels as lower ones. The tests cover the least spaces of tables, with [linear combinations of any length in the model](formal/Internal.lean).

**The same holds for diameter edges.** [One test on three samples](formal/EdgeThreshold.lean), with one old label per face and projection to the span of the earlier vertices, has exactly the arithmetic consequences of ZFC. For sampled targets the threshold is one sample: a target in the first sample past the tested part of the face gives the arithmetic of ZFC without Power Set, and one in the second gives that of ZFC. Inside a model of PA the projection is computed from the Gram matrix of the simplex. In the standard model this is [Euclidean projection](formal/EdgeStandard.lean).

**And for one repeated cost.** The scheme for [squares of one table](formal/MotionThreshold.lean) has exactly the arithmetic consequences of ZFC without Power Set when the projection stops at the third sample, and exactly those of ZFC when it uses the fourth or a later one. Inside a model of PA the rule is stated with squares. In the standard model it is [the rule for finite lists](formal/Standard.lean), which is the one compared with Euclidean motions.

**Choice is not used in the upper bounds.** The lists are built in any model of ZF, or of ZF without Power Set and with Collection. Since the lower bounds give models with choice, the scheme shows that ZF and ZFC have the same arithmetic theorems, and Lean proves this [with](formal/UpperBound.lean) and [without](formal/Reserve.lean) Power Set. The fact for ZF is classical, by the constructible universe. This proof does not use that universe.

**Sizes outgrow every function that ZFC proves total.** Suppose ZFC proves that for every $x$ there is $y$ with $\theta(x,y)$, where $\theta$ is a bounded formula. Then for some $r$ every passing list with more than $r$ samples has such a $y\le n_r$ for each $x\le n_0$, when the projection uses the fourth sample. So the least last size of a list with $d+1$ samples and $n_0\ge d$ exists for every $d$, but no function that ZFC proves total in this form bounds it. Lean [proves this](formal/Domination.lean) for all three rules, and with the third sample for ZFC without Power Set. The argument is not in the papers and does not use the incompleteness theorems.

**An explicit true sentence that ZFC does not prove.** The sentence says that for every $d$ there is a finite certificate for a list with $d+1$ samples. A certificate consists of the samples, the rows and at each level an equivalence relation on pairs of labels, with conditions that quantify over labels only. So the sentence has the form $\forall d\,\exists b\,\theta(d,b)$, with $\theta$ bounded. In the natural numbers a certificate gives a passing list. Lean [proves](formal/Independence.lean) that the sentence is true, that ZFC does not prove it when the projection uses the fourth sample or a later one, and that ZFC without Power Set does not prove it in any case. For the third sample [ZFC does prove it](formal/Strictness.lean).

**The threshold is strict.** So there is one arithmetic sentence that the scheme with the fourth sample proves and the scheme with the third does not. Lean proves this for all three rules, without the incompleteness theorems. The proof builds a certificate of every length inside an arbitrary model of ZFC, including lengths that are nonstandard numbers of the model. It works below the first uncountable ordinal of the model, with types whose rank is a number of the model.

**For three samples the sizes are known exactly.** Lists with sizes $a<b<e$ exist if and only if $b-a\ge4a+1$. Lean proves this [criterion](formal/Sizes.lean) for the rule with three tests and for one repeated cost, and shows that in longer lists each size is more than five times the one before, except possibly the last. The factor grows with the number of samples that follow. If there are $r+2$ of them it is more than $2^{2^r-1}$ for the rule with [three tests](formal/Growth.lean), so in a list with $d+1$ samples, where $d\ge2$, already $n_1>2^{2^{d-2}-1}$.

Lean checks that [passing lists exist](formal/Existence.lean) at every length and for every delay, with sizes in any unbounded set, but that proof uses more than ZFC. Since Lean's logic already proves that ZFC has a model, the content of the theorems giving models of set theory is the construction from the lists. The theorems on arithmetic have no such shortcut, because they concern arbitrary models of PA and of set theory.

| Paper | Contribution |
| --- | --- |
| [One more sample for Power Set](papers/One_more.pdf) | The two-stage bound and the threshold for ZFC |
| [One label and omitted pairs](papers/One_label.pdf) | Pair codes, Replacement and the comparison of arithmetic |
| [The exact strength of one label without delay](papers/Unary_threshold.pdf) | The matching upper bound without Power Set |
| [One label and one motion](papers/One_motion_threshold.pdf) | The same threshold for a single repeated cost |
| [Diameter edges, lifted faces and the arithmetic of set theory](papers/Diameter_faces.pdf) | One geometric extension condition in place of three tests |
| [How many samples does a diameter edge need?](papers/Sampled_faces.pdf) | The thresholds for sampled projections |

Four earlier papers cited in these arguments are in the same [folder](papers).

[Scope](PROJECT.md) · [Lean guide](formal/README.md) · [Findings](verification/FINDINGS.md) · [Reproduction](verification/RELEASE.md)
