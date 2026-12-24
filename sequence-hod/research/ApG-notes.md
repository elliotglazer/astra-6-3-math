**Version 1.0.0 research notes.** These calculations use the earlier ground and bound. In 1.1.0 take $W=\mathrm{HOD}^C$ and $\eta=(a^+)^W$. [The new argument](ApF-sources.md) gives the pairs, the core agreement and the check on the range of the refinement step. The local covering and finite-test arguments apply with these substitutions.

# Local indiscernibles and the trace of a measure

These notes accompany ApG of [the paper](../manuscript/sequence-hod.pdf). The application is the finite test step of Theorem B in *Coding a rank into the Chang model*, December 14, §§6–7, especially Theorem 7.1 and the countable family in §7. The construction below uses local covering in the maximal core for coherent sequences of measures. It accommodates measurable limits of measurables.

## The interface with the tower

In the notation of ApE, $E$ carries a normal measure $F_E$ on $a$ and $q$ is a true Prikry sequence over $E$. For $\eta=(a^+)^E$, Proposition ApE:grounds supplies one $W\subseteq E$ and for each $x\in E[q]\cap\eta^\omega$ a choice extension $U=U_{q,x}$ of $W$ satisfying

$$
q,x\in U\subseteq E[q].
$$

ApG:local assumes $A_2$ in $W$ and those $U$, together with equality of their pure Mitchell cores $K^m$. These are separate inputs. The proof uses $K\subseteq E$ and equality of the pure cores to identify the subsets of $a$ tested in the various extensions. It deduces the common measure and requires no agreement of predicates as an additional hypothesis.

The strong limit argument should be made at the level of the local choice universes. In $E$, for any $\lambda<a$ and any proposed injection $s:a\to\mathcal P(\lambda)$ take the measure-one decision of each of the $\lambda$ bits of $s(\xi)$. Completeness and uniformity put two distinct $\xi$ on the same side of every decision. By ApA:prikry all the old power sets of smaller ordinals and all cardinals survive in $E[q]$. An injection in $U$ would be one in $E[q]$. This proves the required strong limit conclusion even if $U$ has extra cardinals below $a$. In $U$, the sequence $q$ certifies cofinality $\omega$, while $K$ still sees regularity since $K\subseteq E$.

## Exact published inputs

1. W. J. Mitchell, [Definable singularity](https://doi.org/10.1090/S0002-9947-1991-1036006-0), *Transactions of the American Mathematical Society* **327** (1), September 1991, 407–426. The [digitized journal text](https://www.academia.edu/95823091/Definable_Singularity) was read with its journal page divisions. The [AMS record](https://api.crossref.org/works/10.1090/S0002-9947-1991-1036006-0) confirms that issue and pagination. This text is an OCR transcription of the published pages. The mathematical checks below specify the consequences used where relation signs in the transcription are indistinct.
2. T. Jech, [Set Theory, The Third Millennium Edition, revised and expanded](https://doi.org/10.1007/3-540-44761-X), Springer Monographs in Mathematics, 2003, [corrected fourth printing, 2006](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/front-matter.pdf#page=3). In the printed [Chapter 35](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/35_inner_models_for_large_cardinals.pdf#page=6), pp. 664–665, the section on sequences of measures identifies Mitchell's $K^m$ at the threshold $o(\kappa)=\kappa^{++}$. Theorem 35.17(i) gives $\mathsf{ZFC}+\mathsf{GCH}$ there. Part (v) computes the successor of every singular strong limit correctly under the exclusion of an inner model with a measurable of that order. Both applications are inside $U$.

The threshold concerns an inner model. See Mitchell, p. 408 before Table 1 and p. 418 at the beginning of §3. His convention for $o$ and $\mathcal F$ is on pp. 408–410. An inner model with a measurable of order $\kappa^{++}$ would in particular have a pair in the Mitchell order. Moreover in the core itself coherence makes the measure at index zero an element of the ultrapower by the measure at index one, if there is such an index. Concretely the row at $a$ of the image of the initial sequence below $a$ by the second measure begins with the first measure. Thus $A_2$ suffices both for the background exclusion and for the bound $o(a)\le1$. No claim about the number of normal measures in an arbitrary model of $A_2$ is involved.

## Extracting the local sequence

Fix $D=\operatorname{ran}(q)\cup(\operatorname{ran}(x)\cap a)$ in $U$. The full matrix is a single stream in the case of ApE:matrix. For a stream in $\eta^\omega$ only coordinates below $a$ enter this set. Since $|D|=\aleph_0$, the bound $|D|^\omega<a$ follows from the strong limit property. No smallness condition on a family of all admissible sequences is needed.

Use Mitchell's Lemma 2.5, pp. 413–415. Its clause (1) supplies $h\in K$ and a set of indiscernibles $I\subseteq a$. For $\nu\in D\setminus I$ it gives a value below $a$ but at least $\nu$, obtained from arguments below $\nu$. To check the interval direction, p. 413 immediately after the statement treats two cases. In the first case $\nu$ itself is the value, and in the second case an ordinal strictly between $\nu$ and $a$ is such a value. A closure club $H_0\in K$ therefore satisfies

$$
D\cap H_0\subseteq I.
$$

For instance in $K$ close under all values below $a$ on smaller ordinal inputs. For a starting ordinal below $a$, pass above it and all the values on that initial segment, then repeat countably many times. Each step involves fewer than $a$ values in $K$, and the supremum of the resulting bounds is below $a$ by uncountable regularity there. Limits of closure points are closure points. The test defining a club concerns only this set of ordinals, so $H_0$ is also club in $E$. By normality $H_0\in F_E$. If the complement above its minimum had measure one, taking the supremum of earlier club points would define a regressive map there with bounded fibers, contrary to normality. It follows that a tail of $q$ lies in $I$.

Mitchell's Definition 2.1, pp. 410–411, assigns the points of a tail of $I$ to indices in $o(a)$. The unboundedness just proved forces $o(a)>0$ and hence $o(a)=1$. Write $Q_{q,x}$ for the first measure. For any particular $Y\in\mathcal P^K(a)$ apply the assignment test to the function with constant value $Y$ on $a$. Every sufficiently large $\nu$ sees $Y$ in that function's image below $\nu$, so

$$
\nu\in Y \quad\Longleftrightarrow\quad Y\in Q_{q,x}
\qquad\text{for all sufficiently large }\nu\in I.
$$

The required bound may vary with $Y$. No intersection indexed by $\mathcal P^K(a)$ is being taken.

Clauses (2) and (4) of Lemma 2.5 give the order type calculation. Beyond the bound of the assignment every point has label zero. If the first $\omega$ such points have supremum $\gamma<a$, it is a countable-cofinality limit point and belongs to $I$ by (2). By (4) the point $\gamma$ must be the first qualifying point above a fixed smaller member of $I$ for the threshold given by its own label. The rule for $s^I$ immediately after Proposition 2.2, p. 411, tests only this label and the lower bound. Points of the same label occur arbitrarily close below $\gamma$, a contradiction. This argument uses only the exclusion of failed minimality at a constant label. The same limit-point consequence is visible on p. 419 in the proof of Case 2. Thus the tail of $I$ has order type $\omega$. Let $r$ enumerate it. Restrict $H_0$ above the discarded bound, obtaining a club $H\in K$ since the bound is an ordinal of $K$. We have the exact inclusion $D\cap H\subseteq\operatorname{ran}(r)$ and $H\in Q_{q,x}$.

## Uniformity in two places

First, since a tail of $q$ lies in $\operatorname{ran}(r)$, the eventual membership of $q$ decides every $Y\in\mathcal P^K(a)$ according to $Q_{q,x}$. Genericity over $E$ decides the same test according to $F_E$. Both directions use that an ultrafilter decides each test and its relative complement. Therefore

$$
Q_{q,x}=F_E\cap\mathcal P^K(a)
$$

for every indicated pair. This gives one member $Q_K$ of $K$ because any single pair already gives this very set in $K$. It belongs to $E$ and to the Chang model through $W$. Normality of $Q_K$ is used in $K$. There is no need for it to decide all subsets of $a$ in $E$.

Second, for a fixed positive arity $m$ and a countable list of good functions $h_i$ in $E$, the single stream with entries $h_i(q_t)$ produces one $H$ and one $r$. For this particular $H\in Q_K$, in $E$ intersect countably many members of $F_E$ witnessing goodness at $H$, one for each $i$. A tail of $q$ lies in this intersection. All tuples from this tail give values in $H$, hence in $\operatorname{ran}(r)$, simultaneously for all $i$. This explains directly why the first alternative of ApE:bridge yields the uniform bound in ApE:matrix. The argument does not require the functions to belong to $U$. The empty list is handled by the zero stream.

For the separate refinement step in ApE:refine, the successor equality holds in every $U_{q,x}$ with $x\in\eta^\omega$. Any countable cofinal sequence in $\alpha=(a^+)^K$ belonging to $E$ would qualify as such a stream, since $\alpha\le\eta$. It cannot be cofinal in the successor cardinal $\alpha$ of $U_{q,x}$. This is why the local extension has to be provided for those longer-range streams as well. In $K$, $\mathsf{GCH}$ gives a surjection from $\alpha$ onto the nonempty family $Q_K\subseteq\mathcal P^K(a)$ by enumerating the power set and replacing nonmembers by $a$.

## Edition and corrections checks

The text of Theorem 35.17 was read in the indexed printed page 665, with the introduction of $K^m$ on p. 664. The [chapter record](https://doi.org/10.1007/3-540-44761-X_35) identifies pp. 659–668. The [book record](https://api.crossref.org/works/10.1007/3-540-44761-X) and the [chapter record in Crossref](https://api.crossref.org/works/10.1007/3-540-44761-X_35) were checked along with the AMS record above. A search by title, author, theorem number and errata terms, and the publisher update links in those records, identified no correction modifying the cited applications as of December 24, 2026. This check is limited to the identified editions and accessible notices. The corrections to a different core model argument in Appendix A of [Schimmerling and Zhang, version 3](https://arxiv.org/pdf/2601.22643v3#page=49), identify Mitchell and Schimmerling's 2024 paper as their target. The proof of ApG uses none of its comparison or absorption assertions.
