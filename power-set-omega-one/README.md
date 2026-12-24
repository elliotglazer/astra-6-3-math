# Defining the power set from the first uncountable ordinal

[PDF](manuscript/power-set-omega-one.pdf) · [TeX](manuscript/power-set-omega-one.tex) · [Research handoff](RESEARCH.md) · [Verification record](verification/RELEASE.md) · [v1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/power-set-omega-one-v1.0.0/power-set-omega-one)

**Theorem.** If ZF is consistent, so is ZF with both $x=\mathcal P(y)$ and $X=V_\alpha$ uniformly $\Delta_1$-definable from $\{\omega_1\}$. The model has the same reals, $\omega_1$ and $\omega_2$ as its constructible universe. The first uncountable ordinal is optimal. In ZF a hereditarily countable parameter cannot even define $\mathcal P(\omega)$ uniquely by a $\Sigma_1$ formula.

The first part of the construction makes every accepted starting height at least $\omega_2^L$. Countable families of countable sets then certify larger bounds, including at singular limits. The remaining problem is to recover **all** sets at the indicated rank. The proof reads symmetric names from finite tuples of projected branches and coherent sections.

| Question | Where to start |
| --- | --- |
| Why is a smaller parameter impossible? | [Proposition 1.2](manuscript/power-set-omega-one.tex#L118) |
| Why is an arbitrary countable ground sufficient? | [Remark 7.2](manuscript/power-set-omega-one.tex#L1202) |
| How can one rule out short candidate heights? | [Section 9](manuscript/power-set-omega-one.tex#L1396) |
| How is the entire symmetric rank recovered? | [Sections 10–11](manuscript/power-set-omega-one.tex#L1673) |
| Where are the bounded tests specified? | [Proof of Theorem 1.1](manuscript/power-set-omega-one.tex#L2217) |

Version 1.0.0 · 24 December 2026 · **Protocol_A tracked author verification**. ChatGPT generated the paper and performed the author checks. No independent review or formal verification is claimed.

[Scope](PROJECT.md) · [Claims and applications](verification/CLAIMS.md) · [Sources](verification/SOURCES.md) · [Findings and revisions](verification/FINDINGS.md) · [Digests](SHA256SUMS)

From this directory, with Python 3 and pdfLaTeX, run

```sh
python -B scripts/verify.py
python -B scripts/test_verify.py
python -B scripts/build.py --check-pdf
```

The last command compares PDF bytes and depends on the TeX installation. For a build on a different system use `python -B scripts/build.py` without the comparison flag. See [the release record](verification/RELEASE.md) for details.
