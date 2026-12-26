# Verification scope

[Score thresholds for hat guessing on countable stacks](manuscript/hat-thresholds.pdf) · [Release record](verification/RELEASE.md)

## Game

The background theory is ZFC. Each of $n$ labeled players wears a sequence in $2^\omega$. Stacks may coincide. Each sees all the others, then names the colors of exactly $h$ distinct positions on their own stack. Decisions are simultaneous, with arbitrary functions and no measurability condition. Order within a prediction has no effect. Each completely right player contributes one point. The score $G_h(n)$ is the greatest integer guaranteed on every deal. Put $G_h(0)=0$. For $w>0$, $M_h(w)$ is the first $n$ with $G_h(n)\ge w$. All parameters here are finite integers, positive unless specified. Auxiliary finite lists are scored by taking the mean of the total scores on the same deal.

## Statements to establish

1. For one sentence $M_h(w)=n$, assuming $\operatorname{Con}(\mathrm{ZFC})$, prove consistency precisely for $n=2w$ if $h=1$, and $2w+2\le n\le 2^h w$ otherwise. Give Cohen extensions over any CH ground for all allowed values. The number of Cohen reals may depend on the sentence and the ground.
2. Given $R\ge 1$, obtain a ccc extension of any ZFC ground containing $n,u\ge1$ with $M_2(u+j)=n+j$ for all $0\le j\le R$. This is $R$ unit steps, or $R+1$ terms.
3. Prove in ZFC that for every fixed $h$ the run lengths have a finite bound. Prove the dichotomy of Theorem 3.1 including the passage from any strict finite-list improvement to deterministic scores within $C_h$ of $n/2$ at every fixed $h\ge2$.
4. Obtain the sharper pair of endpoints $G_2(4q+3)=q$ and $G_2(4q+m+4)\ge q+m$ for each fixed positive $m$ and all sufficiently large $q$. Derive Corollaries 33.2–33.4 concerning the first strict gain, the location of a run and the common continuum.

No simultaneous spectrum characterization or uniform bound over grounds is asserted. The one-model statement is internal and rules out one $\omega$-standard model realizing all lengths at fixed $h$. The scheme over external standard numerals is consistent relative to ZFC. This distinction is part of the target. No specified delay among the possible unit steps or optimal choice of continuum is required.

## Deliverables and limits

Publish the standalone amsart source and PDF with the proof inventory, review history, source applications, scripts, outputs and [research handoff](RESEARCH.md) under [hat-thresholds](https://github.com/elliotglazer/astra-6-3-math) at the release tag. Do not redistribute confidential inputs, transcripts or third-party full texts. The current proof is self-contained over its base in the sense of [the source record](verification/SOURCES.md). The only essential table enumeration is the finite check of Lemma 10.1, specified in [the computation record](verification/COMPUTATIONS.md). No empirical search result or assertion from the archive is an extra premise.
