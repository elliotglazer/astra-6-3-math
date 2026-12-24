# Amorphous atoms, HOD and weak Löwenheim–Skolem cardinals

[Read the paper](manuscript/amorphous-atoms.pdf) · [TeX](manuscript/amorphous-atoms.tex) · [Research notes](RESEARCH.md) · [Verification](verification/RELEASE.md)

The pure kernel consists of the objects whose transitive closures, including the objects themselves, contain no atoms. How much can this kernel miss?

**Theorem A.** Start with any countable transitive model $M$ of ZFC. There is a countable transitive model $N$ of ZFA with kernel $M$ and an amorphous set $A$ of all atoms. Forcing with finite binary partial functions on $A\times\omega$ gives distinct real labels to the atoms. The new kernel has no weakly Löwenheim–Skolem cardinals. Each of its sets of ordinals already belongs to an extension of $M$ by finitely many labeling reals. The two kernels agree on well-ordered cardinals and ordinal cofinalities.

**Theorem B.** Assuming a countable transitive model of ZFC exists, one particular pair $M_*,N_*$ as above also satisfies

$$
\mathrm{HOD}^{M_*}=L^{M_*}\subsetneq M_*=\mathrm{HOD}^{N_*}.
$$

The larger HOD is a class forcing extension of the smaller one and cannot be obtained by set forcing. The comparison holds before the atoms receive real labels.

**Theorem C.** Strict amorphousness prevents both examples. If the original pure kernel satisfies small violations of choice, in particular if it satisfies ZFC, then the kernel after any set forcing has arbitrarily large weakly Löwenheim–Skolem cardinals of cofinality $\omega$. Independently of choice, HOD of the atomic model is a set forcing extension of HOD of its kernel. The two are equal when the atoms admit no pure labels.

## Version 1.0.0

This ChatGPT-generated paper has **Protocol_A tracked author verification**. The [claims](verification/CLAIMS.md), [source checks](verification/SOURCES.md) and [findings](verification/FINDINGS.md) record the argument, the scope of the additional contributor checks and a corrected error in an earlier draft. No independent human refereeing or formal verification is claimed.

The [release record](verification/RELEASE.md) gives the build and check commands. The [project specification](PROJECT.md) fixes the quantifiers. The [research guide](RESEARCH.md) distinguishes the earlier drafts from the release and explains how to resume the work.
