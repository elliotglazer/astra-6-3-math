# Strong compactness and the four-player game under forcing

**Status.** The proof in strong_pcf.tex supersedes this search for a counterexample. Strong compactness gives a winning strategy. The independent forcing observations below concern preservation of SCH at selected cuts and do not settle whether SCH can fail everywhere below a strongly compact cardinal.

The game uses four players and three distinct binary guesses per player. Write \(\operatorname{Win}(\kappa)\) for a winning strategy. I use the following elementary fact from Compact-hats.tex. If \(\lambda\le\kappa\) is infinite strong limit and \(2^\lambda=\lambda^+\), then \(\operatorname{Win}(\kappa)\). List the stacks in order type \(\lambda^+\). For each initial segment form a row of \(\operatorname{cf}\lambda\) triples on which each member of the segment is eventually constant. At each step handle fewer than \(\lambda\) stacks by finding three equal columns. Two maxima, first the list index and then the constancy threshold, leave two players who can predict equality versus inequality of their constant bits.

## A preservation obstruction at singular cuts

**Theorem.** Suppose \(\kappa\) is inaccessible in \(V\), and \(\mathbb P\) has increasing complete initial segments \(\mathbb P_\alpha\), \(\alpha<\kappa\), with presentations of size below \(\kappa\). Suppose

1. Over the initial segment at \(\alpha\), the tail adds no subsets of any \(\xi<\alpha\).
2. At each ground singular strong limit \(\lambda<\kappa\) of countable cofinality closed under \(\alpha\mapsto|\mathbb P_\alpha|\), the initial segment \(\mathbb P_\lambda\) has size at most \(2^\lambda\) and the \(\lambda^+\)-chain condition, both computed in \(V\).
3. At such \(\lambda\), if \(\lambda\) is a singular cardinal in \(V[G_\lambda]\), the tail adds no subsets of \(\lambda\).

For every \(\lambda\) as in (2), \(\lambda\) remains a singular strong limit of countable cofinality and
\[
                 (2^\lambda)^{V[G]}=|(2^\lambda)^V|^{V[G]}
\]
as cardinals of the extension. In particular, if stationarily many countable-cofinality singular strong limits below \(\kappa\) satisfy SCH in \(V\), then \(\operatorname{Win}(\kappa)\) holds in the extension. The conclusion still follows with the assumptions at only club many cuts, provided each \(\xi<\lambda\) has a cut \(\alpha\in(\xi,\lambda)\) where (1) holds.

**Proof.** For each infinite \(\xi<\lambda\) fix such an \(\alpha\). In \(V[G_\alpha]\), the successor of \(|\xi|\) is strictly below \(\lambda\), since the forcing has size below \(\lambda\) and hence preserves all sufficiently large ground cardinals below \(\lambda\). This successor cannot change in the tail. The wellorders on subsets of \(\xi\) have the same order types because their codes are subsets of \(\xi\), using a fixed pairing in \(V[G_\alpha]\). Thus \(\lambda\) remains a cardinal, as the preserved successors are unbounded below it. Counting nice names for subsets of \(\xi\) by subsets of \(\mathbb P_\alpha\times\xi\) gives a bound strictly below \(\lambda\). The old countable cofinal sequence persists. These conclusions hold in the intermediate model \(V[G_\lambda]\) as well.

By (2), nice names for subsets of \(\lambda\) have size at most \(\lambda\), and there are at most \((2^\lambda)^\lambda=2^\lambda\) of them in \(V\). The \(\lambda^+\)-chain condition preserves every cardinal at least \(\lambda^+\), so \(V[G_\lambda]\) computes \(2^\lambda\) as in \(V\). Assumption (3) ensures that the tail adds no subsets of \(\lambda\). Thus the displayed equality follows. If \(2^\lambda=\lambda^+\) in \(V\) the successor is preserved, since any collapse of \(\lambda^+\) would add wellorders on subsets of \(\lambda\). Thus SCH at the selected ground cuts suffices for the game.

**Magidor support.** The relevant hypotheses hold for an ordinary Magidor-support iteration with small presentations, assuming the tail Prikry property and the following explicit convention on completeness. A factor at ordinal \(\alpha\) has a greatest condition, and every set of direct extensions of a common condition of size \(\rho<\alpha\) has a common direct extension. Conditions are direct extensions of the unit outside finitely many exceptional coordinates. The usual untrimmed tail direct order is coordinatewise direct. Each tail beginning at \(\alpha\) is closed in its direct order for lengths \(\xi<\alpha\), by taking lower bounds using names, and the Prikry property decides each bit directly. At a singular cut \(\lambda\), direct closure also handles a chain of length \(\lambda\) by passing to a cofinal subchain of length \(\operatorname{cf}\lambda\). This proves (1) and (3). Alternatively require (1) and (3) explicitly if using a different indexing convention.

For (2), choose small sets of representative names at each coordinate. Close \(\lambda\) also under their sizes. There are at most \(\lambda^\lambda=2^\lambda\) conditions up to these presentations. Given \(\lambda^+\) conditions, thin to a common bound \(\alpha<\lambda\) for their finite exceptional coordinates, then to a common restriction to \(\mathbb P_\alpha\) by smallness. The remaining tails are direct extensions of the unit and any two can be merged by choosing common direct extensions coordinate by coordinate. This gives even the \(\lambda^+\)-Knaster property. More generally this proof only uses bounded exceptional supports at the cuts under consideration.

For the preservation theorem motivating this application, see [Ben-Neria and Goldberg, Theorem 4.1 and the preceding definitions](https://math.huji.ac.il/~omerbn/PotentialistPrinciple.pdf#page=5), citing Gitik, Handbook of Set Theory, Lemma 6.4. The compatibility of all the direct extensions below a fixed condition is essential here. Ordinary closure without that compatibility does not give the argument.

**Examples of the ground stationarity hypothesis.** It follows immediately under GCH, and also if \(\kappa\) is above an \(\omega_1\)-strongly compact cardinal. In the latter case use the countably complete ultrafilter argument of Compact-hats.tex on the successor of every sufficiently large singular strong limit of cofinality \(\omega\).

## A separate obstruction to a literal lift

Suppose \(V\subseteq W=V[G]\), where \(|\mathbb P|^V<\lambda\), and \(\lambda>\kappa\) is a ground singular strong limit of cofinality \(\omega\) satisfying SCH. Let \(j:W\to M\subseteq W\) be elementary with \(j(\kappa)>\lambda\). If \(H_{\lambda^{++}}^V\subseteq M\), then \(M\) and \(W\) agree on \(\lambda,\lambda^+,\lambda^{++}\). The small forcing preserves the cardinals in question and \(2^\lambda=\lambda^+\) by the nice-name calculation. Every ground collapse witness for an ordinal below \(\lambda^{++}\) belongs to \(M\), and the outer cardinals stay cardinals there. The old countable sequence witnesses \(\operatorname{cf}^M\lambda=\omega\). An internal bijection onto \(\mathcal P^M(\lambda)\) gives an external injection into \(\mathcal P^W(\lambda)\), so \((2^\lambda)^M<\lambda^{++}\). Therefore \(M\) has GCH at \(\lambda\), and \(M\models\operatorname{Win}(j(\kappa))\). Elementarity gives \(W\models\operatorname{Win}(\kappa)\).

In particular this rules out a literal lift of a sufficiently closed ground supercompactness embedding to a target still inside the extension. A further ultrapower or a different target need not retain the ground \(H_{\lambda^{++}}\).

## Why the overlapping extender forcing escapes the first argument

In Finite-hat-games.tex the active supports are finite, but two direct extensions on inactive levels can prescribe conflicting values of the same ordinary functions. On a cone with a fixed projected ceiling, the proof gives a \(\lambda^{++}\)-chain condition in the relevant quotient, one successor higher than (2). The size of a lower system can also be raised by its projected ceiling, even when all smaller initial cuts are small. These are the two places where the preservation obstruction does not apply automatically.

## Audit of the independent positive proof

Shelah's [Guide, Note 6.7(B)](https://shelah.logic.at/files/224013/E12.pdf#page=18) covers the bounded ideal at uncountable cofinality. [Chapter II, Claim 1.5A](https://shelah.logic.at/files/94577/355.pdf#page=10) provides disjoint truncated ranges for each subfamily of size at most the singular cardinal. In strong_pcf.tex the represented regular is the internal successor of the external successor, so the strict hypothesis of the latter claim is met if the internal power is too large. The resulting family cannot exist in the ultrapower, because closure supplies all small subfamilies and fineness supplies a cover of the images of all indices via short codes. The ordinal equality for the internal power suffices for rows, even if the internal successor is smaller.

