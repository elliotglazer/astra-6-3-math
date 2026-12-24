# Project specification

**Amorphous atoms, HOD and weak Löwenheim–Skolem cardinals** · [Research guide](RESEARCH.md) · [Claims](verification/CLAIMS.md)

## Scope

Work externally in ZFC. ZFA has Foundation, a set of all atoms and no Choice requirement. Use tagged, well-founded realizations of sets over atoms and the transitive copy of the pure kernel. All ordinals are pure. A model is countable in the metatheory when called a countable transitive model. All references to cardinality, partitions, purity and choice inside a given model are internal to it. A strictly amorphous set is infinite with all subsets finite or cofinite and with only finitely many nonsingleton blocks in each partition into finite blocks.

1. **For every countable transitive model $M$ of ZFC**, construct a countable transitive $N$ of ZFA with $\operatorname{Ker}(N)=M$ and an amorphous set $A$ of all atoms. For every $N$-generic filter for the finite binary partial functions on $A\times\omega$ ordered by extension, prove that the new pure kernel has no weakly Löwenheim–Skolem cardinals. Require the same failure after every set forcing that supplies pure labels. The assertions about finite Cohen extensions and cofinalities concern the specified binary forcing only.
2. **Exhibit one model** assuming there exists a countable transitive model of ZFC. Arrange the first construction over a particular kernel $M_*$ such that $\mathrm{HOD}^{M_*}=L^{M_*}$ and $\mathrm{HOD}^{N_*}=M_*$. Require the latter to be a class forcing extension of the former which is impossible by set forcing. Make this comparison in the original model with atoms, before adding labels. Do not assert the separation over all prescribed kernels.
3. **Exclude strictly amorphous atoms** in both results. Under small violations of choice in the original kernel, prove that every set forcing extension has arbitrarily large weakly Löwenheim–Skolem cardinals of cofinality $\omega$ in its kernel. Without a choice hypothesis on the kernel, prove that the larger HOD is a possibly trivial set forcing extension of the kernel's HOD. These are structural obstructions and do not require countability.

Use [Usuba's definition](verification/SOURCES.md) with $V_\gamma\subseteq H\prec V_\alpha$, $x\in H$ and the transitive collapse in $V_\kappa$ for every $\gamma<\kappa\leq\alpha$ and $x\in V_\alpha$, where $\kappa$ is an uncountable cardinal. No closure under sequences is required. The specified generics are external. All assertions of existence of the starting model are hypotheses. No reduction of this consistency assumption is claimed.

## Evidence and distribution

The single public release is [version 1.0.0](https://github.com/elliotglazer/astra-6-3-math/tree/amorphous-atoms-v1.0.0/amorphous-atoms). It contains the [TeX manuscript](manuscript/amorphous-atoms.tex), [PDF](manuscript/amorphous-atoms.pdf), [source checks](verification/SOURCES.md), [findings](verification/FINDINGS.md), [release record](verification/RELEASE.md), [cumulative mathematical handoff](RESEARCH.md) and [hash inventory](SHA256SUMS). The verification standard is [Protocol_A, edition 2 with the research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md).

All necessary mathematical arguments are given in the paper. Computation serves only to build the document and check the package. Superseded working papers and their reviews are evidence of development. Only the combined manuscript states the release claims. Distribution excludes private communications, metadata unrelated to the mathematics and material outside this project.
