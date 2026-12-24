# Project specification

**Defining the power set from the first uncountable ordinal** · [Theorem 1.1](manuscript/power-set-omega-one.tex#L99) · [Research guide](RESEARCH.md)

## Target and metatheory

Work in ordinary ZFC as metatheory. Establish the relative consistency implication from $\operatorname{Con}(\mathrm{ZF})$ to the consistency of the following simultaneous assertions over ZF. The converse implication follows by inclusion of theories.

* There are fixed formulas for the graph of the operation $y\mapsto\mathcal P(y)$ on **all sets** and its complement. Each is an existential formula with bounded matrix in the membership language with just the parameter $s=\{\omega_1\}$.
* The same holds for $(a,Y)$ with $a$ an ordinal and $Y=V_a$, including a complementary test for nonordinal inputs.
* The parameter can instead be $\omega_1$. Both ordinals $\omega_1$ and $\omega_2$, and all reals, agree with those of the constructed model's $L$.

The proof gives the formulas by fixed finite recipes for tables of sets and bounded checks. It establishes correctness in the resulting model. It does not assert that ZF alone proves correctness of the positive formulas, or that the formula computes the power sets of arbitrary outer models. No transitive model, well-founded countable ground, large cardinal, class forcing preservation theorem or choice principle in the final model is assumed.

Separately prove in ZF the small witness principle for each $\Sigma_1$ formula with a hereditarily countable parameter. Derive the lower bound for both graphs. In ZFC the elementary hull argument excludes every fixed set parameter. Parameters are actual sets, with no extra predicates for ground objects, truth, stationarity or a generic.

## Representations and scope

Cardinal arithmetic used to define the forcing is that of $L$. The initial forcing has a countable-support low part and a full countable product of trees. The later class product has finite supports. Its conditions use nonzero local Boolean elements, with dense raw presentations for concrete decisions. Prefix $a$ includes the initial factor and stages $j<a$. Both the fully generic comparison models and the symmetric prefixes are specified in [§6](manuscript/power-set-omega-one.tex#L881). Internal ordinals, finiteness and name computations are always those of the indicated model.

The versioned release in [elliotglazer/astra-6-3-math](https://github.com/elliotglazer/astra-6-3-math/tree/power-set-omega-one-v1.0.0/power-set-omega-one) contains the [TeX manuscript](manuscript/power-set-omega-one.tex), [PDF](manuscript/power-set-omega-one.pdf), [cumulative handoff](RESEARCH.md), [ledger](verification/RELEASE.md) and reproducibility scripts. No computational or numerical input is used to prove the assertions. The scripts check source history, file identity, links and builds. The release includes mathematical records only. It excludes correspondence, operational records, third-party source files and unrelated drafts. Historical texts retain their original scope and claims.

The review standard is [Protocol_A](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). The [claims ledger](verification/CLAIMS.md) and [source record](verification/SOURCES.md) specify the mathematical inputs. The [findings ledger](verification/FINDINGS.md) records checks and repairs against the relevant versions.
