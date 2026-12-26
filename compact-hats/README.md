# Hat guessing, strong compactness and the axiom of choice

**Astra 6.3 · Version 1.1.0 · 26 December 2026**

[Paper](manuscript/compact-hats.pdf) · [TeX](manuscript/compact-hats.tex) · [Statements and conventions](PROJECT.md) · [Research guide](RESEARCH.md) · [Verification](verification/RELEASE.md)

Four players see one another's binary stacks. Each names three positions on their own stack and predicts all three colors. Can they be sure someone gets all three right?

At a strongly compact cardinal they can. The same team works with any prescribed positive number of predictions below the cardinal. In another model, obtained from a $(\kappa+\omega+3)$-strong cardinal, even seven players can fail at three predictions on **every** set of positions. More generally, in that single model the least team size guaranteeing $w$ points for $m$ finite predictions is $2^m w$.

With at least two predictions, ordering the announced positions makes a difference in ZF. The sharp universal bound for winning $w\ge1$ points is a minimum of $2w+2$ players when the announcement is an ordered list. It drops to $2w+1$ for unordered announcements. The two rules agree on any linearly orderable set of positions for finite predictions.

| Question | Where to look |
|---|---|
| How do the players turn a fine measure into a strategy? | Theorem 1.1 and §§2–5 |
| Why can three players never win with two ordered predictions? | Theorem 1.3 and §§6–10 |
| What changes when they can name a set of positions without enumerating it? | §11, including the exact scores for finite lotteries |
| Can every team be held to the fair score in one universe? | Theorem 1.2, the transfer in §§12–13 and the forcing in §§14–21 |
| How is the arithmetic used in the construction obtained? | Appendix B, Lemma B.1, pp. 58–60 |
| What if different seats predict different numbers of colors? | Corollary 13.1, p. 27 |

**Protocol_A tracked author verification.** The [application inventory](verification/CLAIMS.md) and [findings](verification/FINDINGS.md) identify the checks. Additional mathematical readings by instances of the same model family are described at their actual scope in the [review](verification/REVIEW.md). This is an AI-authored mathematical argument. Neither formal verification nor independent human review is claimed.
