# Sources and the scope of their use

For version 1.1.0 the mathematical premises are the theories and explicit hypotheses in [PROJECT](../PROJECT.md). There is no step whose justification requires trusting an external theorem in place of a proof in this release. The five bibliography entries have the following uses. The historical notes discuss further potential inputs, including some that were never qualified. The current [claim ledger](CLAIMS.md) specifies the arguments actually used.

## S01 · The game

The [public statement by Elliot Glazer](https://www.reddit.com/r/math/comments/1kf2r29/comment/mqns31o/), item 3 of the May 2025 comment, states the question for countable binary stacks and three predictions, including the range four through eight. It is an announcement. The proof uses no result from that post. Glazer's subsequent unpublished work supplied the two successive maxima and the first finite averaging approach. Sections 1–2 and 12 give the rules and proofs used here. The claims for countable stacks under CH follow already from P01–P03 and Z10. The source notes are confidential. Their mathematical contributions are identified here and in the paper, with the working developments linked in the [guide](../RESEARCH.md).

## S02 · The free family

Saharon Shelah, *Cardinal Arithmetic*, Oxford Logic Guides 29, Clarendon Press, Oxford, 1994. Checked the [printed Chapter II](https://shelah.logic.at/files/94577/355.pdf), definition 1.1 on p. 41, Claim 1.4(3) on p. 50 and Claim 1.5A on p. 51. SHA-256 of the chapter read was `da1c73cdc42474f6a139fbe8bb09e0aaba553abceb8d4e9ceb71fa097fca2dc1`. Here the ground set has singular size $\lambda$, the graph sizes are $\theta=\operatorname{cf}\lambda$, and the family has regular length $\delta>\lambda$.

The printed strict size restriction in 1.5A would leave out a subfamily of size exactly $\lambda$. Compared [Sh:E12](https://shelah.logic.at/files/224013/E12.pdf), revision 2022-09-24_3, Note 15.1 on p. 35 and the amendments on pp. 44 and 47. The corrections involve the next club endpoint, the exceptional sets and distinguishing coordinates. This update is a preprint. P04–P05 prove the full statement needed, including the endpoint. The proof uses retained subsets, strict separation between consecutive intervals and graphs. The historical reference to Chapter VIII, 1.6(2), p. 321 could not be checked against that page. It has been retired. Claim II.1.6 concerns a different matter. See [the comparison and proof](../research/work/compact26/pcf-review.md).

## S03 · Product calculation

Todd Eisworth, [*The pseudopower dichotomy*](https://doi.org/10.1017/jsl.2023.1), *Journal of Symbolic Logic* 88 (2023), no. 4, 1655–1681. Read the [journal PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F625A332CFCF3BEEAE39AA5A16E31178/S0022481223000014a.pdf/the-pseudopower-dichotomy.pdf) at pp. 1656–1659, including Definitions 1.4.1–1.4.2 and Theorem 1.5.1, (1.5.2). SHA-256 `831c39dcf7d7fdaaff3fd197fbaf55ba0bb1d8907ea751933d84e0a2cb4670ec`.

This is context for §3. The parameters in the covering theorem are singular $\lambda$, width $\theta^+$ and completeness $\theta$, where $\omega<\theta=\operatorname{cf}\lambda<\theta^+<\lambda$. The covering number is $2^\lambda$ by counting traces of branches on small sets. Thus one can represent a regular $\rho>\delta$ on $\theta$ many regulars below $\lambda$, using an ideal extending the bounded ideal. See the [detailed match](../research/work/compact26/pcf-review.md). No attainment at the supremum is required. The paper instead proves the product lemma from scratch by decreasing the cardinalities of possible initial segments. The alternative route supplies no premise of P04.

## S04 · Extender forcing

Carmi Merimovich, [*Extender-based Magidor–Radin forcing*](https://doi.org/10.1007/s11856-011-0038-0), *Israel Journal of Mathematics* 182 (2011), 439–480. The method comparison refers to §§4–5 of the [author's text](https://www.carmimerimovich.net/publications/2011-Extender_based_Magidor-Radin_forcing.pdf), especially finite trees and the regularity argument for long sequences. Bibliographic details were checked against the journal record. We do not rely on identity of the text with the publisher's copy or invoke a theorem from either copy.

Tom Benhamou and Sittinon Jirattikansakul, [*A small ultrafilter number at every singular cardinal*](https://arxiv.org/abs/2302.07311v2), arXiv:2302.07311v2, 9 December 2025. See §3, including Definitions 3.9–3.16, for overlapping extenders and the use of projections. This is a preprint reference to a method.

The orders in the paper have extra data, including permanent guides, moving addresses and independent rectangles. R01–R25 prove the seed, projection, decision, chain condition, scale, preservation and rank arguments for this order.

## S05 · Foundational conventions

* The ordinary axioms in the stated theory, first-order inference and definitions of the assumed embeddings are the starting points. Strong compactness uses the fine ultrafilter definition in §4. The strength hypothesis in §14 is expressed by a set-derived embedding, so restrictions to sets are available.
* Recursions on sets use well-founded recursion in ZF. Uniqueness follows at a least disagreement, and the union of the solutions on proper predecessor closures supplies each next value by Replacement. A well-founded extensional predecessor relation is collapsed by sending each node to the set of images of its predecessors. Extensionality and induction give injectivity. Set-like class versions apply this calculation locally. The ultrapower and definability arguments are in P06 and Z09.
* Use B05 for elementary well-ordered cardinal arithmetic. Successors are regular in ZFC by bounding a short union of sets of size at most the predecessor. Pairs ordered by maximum and then lexicographically have order type the base for each infinite initial ordinal, by induction on that base. All size calculations using general well-ordering occur in a choice model. The exceptions in ZF use the specific enumerations or finite sets in hand.
* B01–B04 supply the forcing facts, including Boolean truth, factoring, names, preservation, elementary hulls and the root argument for families of supports. For the finite calculations, probabilities are ratios of counts. An average over disjoint groups is obtained by adding their scores. The finite-weight limit uses closed linear half-spaces and rational approximation in a finite-dimensional space. No measurability of arbitrary strategy functions occurs.


## S06 · The preliminary forcing

Appendix B proves the exact preparatory lemma from the stated partial strength, including the size computation at the countable limit and both lifts. The proof requires only set forcing. It uses the common rank coding of §14 at the true beth sizes, before evaluating any of the prepared powers. There is no use of a core model transfer, of a class forcing theorem, or of preservation of a full strong cardinal as a substitute for partial strength. The broader argument in [force-strength.md](../research/work/compact26/force-strength.md) is a separate research proposal. Its class tail and references are outside the verified dependency list.
