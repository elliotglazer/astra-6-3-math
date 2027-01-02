# Scope

Version 0.1.0 · 21 December 2026. AI-assisted draft for review. No independent review, priority claim or release certification.

* **S1.** Common witnesses for two available sections occur within two samples, and pairs have codes within two samples.
* **S2.** Available relations include every parameter-free binary definition. Definable classes have least members, and nonempty bounded ones are rows.
* **S3.** With one label per face, projection through the third sample gives the arithmetic of ZFC without Power Set, and projection through the fourth gives that of ZFC.
* **S4.** The corresponding thresholds for the diameter-edge condition.

S1 and S2 are checked in Lean under the hypotheses in the [inventory](verification/CLAIMS.md). For S3 Lean obtains models of the two set theories from passing lists of unbounded length, and shows that such lists exist. It does the same for S4 with the two prescribed lengths, and for S3 with one repeated cost in place of two. For S3 with two costs it also proves the lower bounds, that every model of PA with the scheme satisfies the arithmetic theorems of the set theory. It proves the upper bounds too, that the natural numbers of every model of ZF, or of ZF without Power Set, satisfy the scheme. It proves both bounds as well for S4 with the two prescribed lengths, and for S3 with one repeated cost, stated with squares of a table. ZFC without Power Set is taken with Collection and the well-ordering principle. In the papers strictness in S3 and S4 assumes consistency. Lean proves strictness for these rules in a metatheory stronger than ZFC, by an explicit sentence on finite certificates. It also proves, beyond the papers, that sizes of passing lists are not bounded by provably total functions of the set theory.

## Source

The papers come from a collection of 69 dated 20 December 2026, copied without changes. This folder has the six papers on the sample threshold and four that they cite: [Minkowski sums](papers/Minkowski_lifts.pdf), [two anchors](papers/Bounded_anchors.pdf), [truncation in two rounds](papers/Clipping.pdf) and [one Euclidean motion](papers/Metric_rule.pdf). Those four cite further papers that are not included. The collection's work on comparison depth two and on forward motion is also left out.
