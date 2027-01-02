# Project scope

Version 0.10.0 · 22 December 2026. Five papers for review on the contributor fork of [Astra 6.3 mathematics](https://github.com/elliotglazer/astra-6-3-math). This snapshot follows the record structure of [Protocol_A, edition 2 with the December handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). The [open checks](verification/FINDINGS.md) remain part of its status. No release tag, upstream endorsement or priority claim is implied.

## Objects and conventions

Use classical left distributive Laver tables of size $2^m$, with $a*1=a+1$ modulo $2^m$. The representative zero comes last. The inverse limit has the metric $2^{-v_2(x-y)}$. Randomness means fair independent parameter bits, or uniform residues at each level. The symbol $q(k)$ for $k\ge1$ denotes the first level where the row of 1 has period at least $2^k$. A missing threshold and its subsequent iterates have value infinity. LT means totality of $q$. Put $b_r=q^{\circ r}(1)$, written $Q_r$ in the second paper.

## Targets

* **G1.** For an additive Haar parameter, the row period exponent stabilizes almost surely. Bound the chance of any later change by $2\cdot2^{-n/36}$ for every $n\ge256$. Establish support exactly on exponents $k\ge2$, mass at exponent two strictly between 0.52851 and 0.529366, and dimension at most $11/12$ for the exceptional set.
* **G2.** For every integer $r\ge0$, minimize the cardinality of a finite faithful monogenic shelf admitting $r+1$ strict drops of successive images under one endomorphism. The proposed minimum is $2^{b_r}$, with a unique witnessing endomorphism at a finite minimum. Show equivalence over PA of unboundedly many drops and LT.
* **G3.** Classify abstract endomorphisms and the geometry of their images. Under LT compare the comeager and almost sure behaviors. Compare surjections between proper copies by their required precision and realize inclusion modulo finite sets by existence of a computable modulus. The map itself need not be computable.
* **B1.** For each fixed width $N\ge2$ and level $m\ge1$ bound maximum zero-free word length, maximum orbit size and least number of full twists to reach at most one nonzero color. Words act from left to right. Prove independence of width for the last quantity. Relate divergence of each quantity to LT over PA.
* **B2.** Describe the limiting retraction, minimum ideal, faithfulness and counts of fixed colorings. The separate Fibonacci-term comparison for ordered pairs is open here.

* **A.** Classify maximal proper singly generated images, factor translations and compare intervals of labels with LT.
* **T.** Restrict the first possible failure of dyadic twins, verify the range below $65536$ and relate runs of doublings to LT.
* **F.** Give a finite argument for the diagonal and its next bit and the twin implication below $2^{64}$. [Audit and attribution](verification/DIAGONAL.md) separate the numerical checks from the general arguments.

## Dependencies and evidence

The ordinary arguments use classical mathematics. The equivalences with LT require finite coding and induction in PA. The further equivalences with uniform arithmetic reflection for ZFC plus the scheme of an $n$-huge cardinal for each standard positive $n$ assume Hu's comparison theorem. Domination statements assume Hu's program bound under LT. Neither assumption enters G1. Further sources are listed in the [source record](verification/SOURCES.md).

A [Lean supplement](formal/README.md) accompanies the collection. Its finite results address G2 and the full twists in B1. For G1 it proves almost-sure stabilization for Haar rows, convergence of the row frequencies to a probability law and a uniform error bound over sets of exponents. It also proves exact support, $0.52851<\omega_2<0.529366$, the dimension bound, an executable finite approximation with proved error, the classification of congruences and endomorphisms, almost-sure finiteness of the image, infinite mean size and finite moments of orders $0<\alpha<1/36$. These results use no LT assumption. For F18–19 it constructs the diagonal at successive powers of 256, proves the embedding and derives both halves of the doubled row and the fourth-drop threshold. The [unshifted estimates](formal/Certified.lean) and F12 are proved independently. The six [remaining inputs](formal/StrictSteps.lean) concern small rows and the bottom digit. They suffice for F16 and for F17 at every positive exponent. Lean proves the exceptional columns used in F17 from the repetition formula on 65,536 input bits. See [exact coverage](verification/CLAIMS.md).

[Manuscripts and checks](README.md) · [Evidence inventory](verification/CLAIMS.md) · [Handoff](RESEARCH.md) · [Reproduction](verification/RELEASE.md).
