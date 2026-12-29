# Descent from a closed point on a cubic surface

**Source check of 29 December 2026.** The external result used at the end of §11.4 is the Lean-verified finite-extension theorem in [CP-01](#cp-01). The trust boundary for this release permits citation of Lean-verified results. The mathematical comparison with the project is in [CP-02](#cp-02). [CP-03](#cp-03) records the verification evidence and its limits. [CP-04](#cp-04) identifies the paper, revisions and publication status. [CP-05](#cp-05) gives a separate characteristic-zero argument for readers who prefer to start from a journal theorem.

The application was checked against the family manuscript with SHA-256
`5672E13C59FD780BC06238E4318F7569722B5DD6B033812744301E53720DFA54`, opening input B, §9.5 (30), and §11.4 after (39). The source check concerns the last implication from the cycle. Construction of that cycle and the preceding Selmer argument have their own dependencies.

## CP-01

### Exact theorem used

Use `CasselsSwinnertonDyerChallenge.rational_point_descent` in the [solution, lines 1–22](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/ComparatorChallenge/Solution.lean#L1-L22) from the Cassels–Swinnerton-Dyer formalization, commit [`5b26ae8ffab11d861201bf3a769a588c140436e5`](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/commit/5b26ae8ffab11d861201bf3a769a588c140436e5).

For a finite extension of fields $L/F$ and a nonzero homogeneous cubic $p\in F[x_0,x_1,x_2,x_3]$, the theorem gives the implication
$$
 \gcd([L:F],3)=1,\quad
 \exists x\in L^4\setminus\{0\},\ p_L(x)=0
 \quad\Longrightarrow\quad
 \exists y\in F^4\setminus\{0\},\ p(y)=0 .
$$
There is no smoothness, separability, characteristic, local solvability or Galois condition in this declaration.

The [separate challenge, lines 1–19](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/ComparatorChallenge/Challenge.lean#L1-L19) imports only Mathlib and supplies a proposition to compare. Its placeholder plays no part in the proof. The solution imports [the internal conclusions, lines 16–43](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/InternalCorayPaperConclusions.lean#L16-L43) and applies `AllCharacteristics.twoProofs_finite_point_coprime_has_point_internalCoray001`. That provider explicitly fills the Coray hypothesis using an internal proof. The solution and the challenge have the same displayed hypotheses and conclusion. In particular the solution requires no assumption supplying the degree reduction, an auxiliary geometric construction, or an already known rational point.

## CP-02

### Application to the cycle in §§9.5 and 11.4

Write $F=\mathbf Q$ and reserve $k$ for the final auxiliary number field in the manuscript. At the end of §11 the two degree-one divisors may have negative multiplicities. Their exterior product has degree one over $k$. On the open specified in §9.5 the incidence in (30) is finite étale of degree $N$. Pullback therefore multiplies degree by $N$. Pushforward by evaluation preserves degree, since the coefficient of an image point is multiplied by the residue extension degree. These statements follow on single closed points by summing the dimensions of the finite fibre algebras, then by additivity. The construction gives a zero-cycle with integer coefficients on $X_k$ of degree $N$.

After pushforward to $X/F$, write the cycle as $\sum_i n_i[P_i]$. By the tower law,
$$
 \sum_i n_i[\kappa(P_i):F]=N[k:F]\not\equiv0\pmod3.
$$
Here $N\equiv1\bmod3$, and the ground-field extensions have degree prime to three. In particular some residue degree is prime to three, even after combining terms at equal points. The argument allows negative coefficients and requires no rational equivalence. Equivalently one may select a support point of degree prime to three over $k$ first, then take its residue field as an extension of $F$.

Apply CP-01 with the following dictionary.

| Lean datum | Mathematical realization |
| --- | --- |
| `k`, `L`, `Algebra k L` | $F$, $L=\kappa(P_i)$, and the inclusion from the structure morphism of the selected point. In particular Lean's `k` is $F$. |
| `Module.Finite k L`, `Nat.Coprime (Module.finrank k L) 3` | A closed point on the projective surface has finite residue degree. The vector-space dimension is exactly this degree. |
| `MvPolynomial (Fin 4) k`, `p ≠ 0`, `p.IsHomogeneous 3` | The defining nonzero cubic form of the given hypersurface in $\mathbf P^3_F$. Each monomial of nonzero coefficient has total degree three. |
| `x ≠ 0`, `p.eval₂ (algebraMap k L) x = 0` | Use homogeneous coordinates for $P_i$ over $L$, normalizing one nonzero coordinate to one. The equation is evaluated after extension of coefficients. |
| `y ≠ 0 ∧ p.eval y = 0` | The projective point $[y]$ belongs to $X(F)$. |

The extension can be represented in the same Lean universe as $F$, for example as $F[t]/(m)$ for the minimal polynomial of a primitive element in characteristic zero. CP-01 proves existence. The search for an explicit witness in the positive case uses only enumeration and exact evaluation.

## CP-03

### Evidence for the external Lean theorem

The checked revision is the commit recording the successful main-theorem comparison. The [configuration](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/AllCharacteristics/ComparatorChallenge/config.json#L1-L13) selects just the declaration in CP-01 and permits exactly `propext`, `Quot.sound` and `Classical.choice`. The [17 October 2026 run record](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/evidence/comparator-main-20261017.json#L1-L48) and [result excerpt](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/evidence/comparator-main-20261017.txt#L1-L14) report statement agreement, a successful permitted-axiom check, and acceptance of the exported proof by the default Lean kernel. The record gives exit code zero and 110,406 exported solution declarations. The [log manifest](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/evidence/comparator-main-20261017.json#L56-L86) supplies the invocation and archive hashes.

- [Lean](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/lean-toolchain#L1) and [Mathlib](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/lakefile.toml#L9-L12) are v4.33.1. The [Lake manifest](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/lake-manifest.json#L1-L13) pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
- The record specifies [Comparator revision `3927ad3`](https://github.com/leanprover/comparator/tree/3927ad383f208ae977c340a91c48ac9b497d2097), the export tool revision, a [progress-reporting patch](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/evidence/comparator-progress-20261017.patch) and [reproduction instructions](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/5b26ae8ffab11d861201bf3a769a588c140436e5/verification/README.md#L110-L134).
- Comparing the cited revision to [the 19 October 2026 revision](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/tree/7ecd33e58c2721d2054047cf19eae12b4bab341c) gives identical Git blobs for the challenge, solution, internal conclusions, configuration, JSON record and result excerpt. At the first revision the SHA-256 digests of the configuration and result excerpt agree with the run record, respectively `4b7682fcd3e765654bb3ac43ed700cf32c631c3deea74ec701d47225fde2a788` and `1d5d510e72ab8a73f1014c7d8a6fdb5d4273990134a1bb28e44f3daa091ed499`. For a byte comparison run `git show "$commit:$path" | sha256sum` in a POSIX shell on the pinned checkout. The digests serve only to identify the evidence.
- This review checked the declarations, their mathematical interpretation and the cited public verification records. It did not repeat the external Lean build or replay. The archived run reused compiled dependencies, used the default kernel with Nanoda disabled, and ran without Linux sandbox isolation. The project reports no Comparator verdict for its two broader collections of manuscript wrappers. None of those wrappers is used here. See the [scope statement](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/7ecd33e58c2721d2054047cf19eae12b4bab341c/README.md#L78-L88).

## CP-04

### Publication, revisions and comparison with the paper

Valery Alexeev and Stefan Schreieder, *Two proofs of the Cassels–Swinnerton-Dyer conjecture for cubic surfaces*, [arXiv:2609.15930v3](https://arxiv.org/abs/2609.15930v3), 16 pages. The submission history dates v3 to 25 September 2026. The first page of the PDF bears 28 September. Both [Alexeev’s publication list](https://www.math.uga.edu/directory/valery-alexeev) and [Schreieder’s publication list](https://www.iag.uni-hannover.de/institut/personenverzeichnis/schreieder) link the formalization.

The author listings and arXiv record identify a preprint. A title, author and correction search, including the [formalization issues](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/issues), located no journal version or correction affecting the theorem as of the check date. The DOI displayed on arXiv is the arXiv identifier. The paper is used for attribution and comparison. CP-01 is the cited external result.

| Location in v3 | Comparison |
| --- | --- |
| [Theorem 1.2, p. 2](https://arxiv.org/pdf/2609.15930v3#page=2) | CP-01 proves the descent direction of this assertion on cubic forms. The other direction takes $L=F$. |
| [Theorem 5.1, pp. 12–13](https://arxiv.org/pdf/2609.15930v3#page=12) | This is the smooth characteristic-zero case in degree-one cycle language. An integral cycle of degree prime to three can be combined with a line section of degree three by Bézout’s identity. |
| [Theorem 6.1, p. 13](https://arxiv.org/pdf/2609.15930v3#page=13) | The closed-point formulation stated as input B. CP-02 obtains the needed direction directly in coordinates. This bypasses any dependence on a formal comparison between different definitions of Chow groups. |

The [revision record](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/7ecd33e58c2721d2054047cf19eae12b4bab341c/paper/VERSION.md#L3-L43) compares the v3 text with the formalization. It identifies changes involving the zero Pfaffian, geometric reducedness of five points, a semilinear action, the relative Hilbert scheme and cycle pushforward. The [later verification entries](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/7ecd33e58c2721d2054047cf19eae12b4bab341c/paper/VERSION.md#L63-L101) distinguish the main comparison from subsequent checks. The additional discussion of other surfaces in Remark 1.5 is outside CP-01. The reduction steps for Coray and Voisin used by the formal theorem are supplied internally.

## CP-05

### Alternative in characteristic zero

The proof in this section is independent of the formalization. It gives the short extra argument needed if one starts instead from a published reduction. It is included to document the provenance of the degree-four step. CP-01 through CP-03 suffice for §11.4.

**Published reduction.** Claire Voisin, *Rank 2 vector bundles and degrees of points of del Pezzo surfaces*, J. Reine Angew. Math. **836** (2026), 303–327, [final journal text, Theorem 1.5 and §4, DOI 10.1515/crelle-2026-0025](https://www.degruyterbrill.com/document/doi/10.1515/crelle-2026-0025/html), compared with [arXiv v2, Theorem 1.5, p. 2](https://arxiv.org/pdf/2509.17996v2#page=2). Both statements apply to a smooth cubic surface over a characteristic-zero field with a zero-cycle of degree one. Such a surface has a base-field point or a point over an extension of degree four. The hypotheses hold here by smoothness, characteristic zero and the line-section argument in CP-04. A lower-degree image of a quartic point has degree one or two by the tower law.

No author-issued correction to this statement was located. Two notation slips in the final journal proof of Proposition 4.3(a) can be checked directly, as also noted for v2 in the [formalization’s companion notes](https://github.com/valery-uga/cassels-swinnerton-dyer-formalization/blob/7ecd33e58c2721d2054047cf19eae12b4bab341c/voisin-paper/README.md#L17-L38). For $h$ the degree-three hyperplane square and $\deg z=10$, put $z'=z+2h$, $z''=9h-z'$. The degrees are 16 and 11. The dimension difference in the application of Proposition 3.2 is $19-\deg z''=8$. The class of degree eight in the next line is $z''-h$. The two residual steps of Lemma 3.6 use $16\le19-2$ and $8\le10-2$, giving final degree $12-8=4$. These corrections leave Theorem 1.5 unchanged.

**Remaining lemma.** Let a smooth cubic surface $X=\{p=0\}$ over a characteristic-zero field $F$ have a point over a quartic extension. Then $X(F)\ne\varnothing$.

The proof below follows the twisted-cubic and Pfaffian strategy of [Alexeev–Schreieder, §§2–3, pp. 3–6](https://arxiv.org/pdf/2609.15930v3#page=3), including their frame matrix. We give details of two elementary substitutions. A kernel calculation descends the alternating matrix over the base field, and a generic pencil of alternating forms leads to a Galois-stable set of at most two common isotropic spaces. No Pfaffian presentation theorem or count of points on a Grassmannian is required.

First, a pair of quadratic conjugates on any cubic gives a rational point. Their line is defined over the ground field. Either it is contained in the cubic or the restriction of the equation has a remaining linear factor. Thus we may assume a closed point of degree four and argue under the assumption $X(F)=\varnothing$. A closed point of degree four or five lying on a rational plane would lie on a plane conic over $F$ since vanishing imposes at most five linear conditions on the six coefficients of a conic. If the conic and plane cubic share a component, their greatest common divisor over $F$ has degree one or two, giving a rational line as common or residual factor. Otherwise the intersection has degree six, leaving degree one or two after subtracting the given point. Indeed the cubic is a nonzerodivisor modulo the conic by coprimality, so the graded quotient has series $(1-t^2)(1-t^3)/(1-t)^3$, of eventual coefficient six. In each case there is a rational point.

For the noncoplanar quartic point its four coordinates form a basis of the residue field. Choose $\theta$ with distinct images under the four embeddings by avoiding finitely many proper linear subspaces. In the basis $1,\theta,\theta^2,\theta^3$, this puts the point on an $F$-projective transform of the twisted cubic with affine coordinates $[1:t:t^2:t^3]$. If this curve lies on $X$ we are done. Otherwise restriction of $p$ has degree nine and gives a residual effective cycle of degree five. With degrees one and two excluded, this must be one closed point of degree five. Its five conjugates form a projective frame. Indeed coplanarity of any four implies that of every four by transitivity on omitted points, giving the excluded rational plane.

For an alternating matrix on a $2n$-dimensional vector space we use the Pfaffian given by the coefficient of the ordered volume form in the $n$-fold exterior power of its two-form divided by $n!$. Expanding this product gives the signed pair expansion. Splitting off nondegenerate two-dimensional blocks successively shows that the rank is even and that the Pfaffian is zero exactly for a degenerate form.

Let $q$ be a column basis over $F$ of the quadrics vanishing on this degree-five point. Over an algebraic closure change coordinates to the four coordinate points and $[1:1:1:1]$, using variables $a,b,c,d$. A basis there is
$$
 q'=(ac-ab,\ ad-ab,\ bc-ab,\ bd-ab,\ cd-ab)^t .
$$
Indeed the squares are excluded and the coefficients of the six mixed terms must sum to zero. Every cubic through the frame is a linear combination of these quadrics with linear coefficients. Modulo the quadrics the six mixed quadratic monomials all agree, and their products with any variable represent one common cubic class. Indeed for distinct variables $x,y,z$ one has $x(yz)=y(xz)$. Thus every mixed cubic has the same class, and the sum of its coefficients must vanish after the pure cubes have been excluded. These are linear statements and descend to $F$.

Seek an alternating $5\times5$ matrix $T$ of linear forms satisfying $Tq=0$ and of rank four over the rational function field. The equations are linear over $F$. In the frame basis, take the following entries strictly above the diagonal, listed by rows, using the [matrix in the proof of Lemma 3.3, p. 6](https://arxiv.org/pdf/2609.15930v3#page=6).
$$
 (-b,-d,0,b),\qquad (0,c,-b),\qquad (a,-a),\qquad (a).
$$
Its column of signed principal $4\times4$ Pfaffians is $q'$, by the formula $t_{12}t_{34}-t_{13}t_{24}+t_{14}t_{23}$ on each ordered submatrix and alternating signs starting with plus. This column is in the kernel by alternating expansion with a duplicated row and column. For $q'=Cq$ use $C^tTC$ to transfer a solution back to the chosen basis over the algebraic closure.

The rank-four condition asks that at least one coefficient of one principal Pfaffian be nonzero, since these Pfaffians are the coordinates up to sign of the exterior square of the two-form divided by two. This nonempty open subset of a linear space has an $F$-point since $F$ is infinite. For such a $T$ the signed Pfaffian column is proportional to $q$ over the function field by the one-dimensional kernel. Its proportionality factor is a nonzero constant. Indeed the entries of $q$ have no common factor, as seen from $q'$, so there is no denominator and both columns have degree two. Writing $p$ as a linear combination of these signed Pfaffians and bordering $T$ by the linear coefficients and their negatives now expresses $p$ as a Pfaffian of size six, by expansion in the last column.

It remains to show that $\operatorname{Pf}(\sum_{i=0}^3 x_i A_i)$ has a nontrivial zero over $F$ for any four alternating forms on $F^6$. First take the entries above the diagonals algebraically independent and work over the resulting rational function field $K$. The form $A_0$ is nondegenerate and the cubic $\operatorname{Pf}(A_1-zA_0)$ has three distinct roots, as witnessed by choosing on three two-dimensional blocks the same standard symplectic matrix for $A_0$ and its multiples $1,2,3$ for $A_1$. Over a splitting field the operator $A_0^{-1}A_1$ has three two-dimensional eigenspaces. Indeed each singular alternating pencil member has even nullity at least two, and the three eigenspaces have direct sum. They are mutually orthogonal for $A_0$ by self-adjointness, and hence nondegenerate.

A common isotropic three-space for $A_0,A_1$ is Lagrangian for $A_0$, hence invariant under this operator, so is the direct sum of a line in each block. Conversely every such sum works. In these block coordinates the three cross-block pairings of $A_2$ are independent generic $2\times2$ matrices, since the change of basis used only $A_0,A_1$. Given the first line, its annihilators under the first two cross-block pairings determine the other two lines by projective linear isomorphisms. Their mutual orthogonality is one nonzero binary quadratic in the first line, since the last cross-block pairing is still generic. Over an algebraic closure there are therefore one or two common isotropic three-spaces for $A_0,A_1,A_2$. This set is Galois stable regardless of the ordering of the three roots. A space in it is defined over an extension of $K$ of degree at most two, as seen by normalizing any nonzero Plücker coordinate to one and taking the field of the resulting coordinates.

On this space $W$, $A_3|_W$ has a nonzero radical vector $v$ by odd dimension. All four covectors $A_i v$ annihilate $W$, so they are linearly dependent in its three-dimensional annihilator. A nonzero vector of coefficients gives a singular alternating form and hence a zero of its Pfaffian. Quadratic descent by the line argument above gives a nontrivial zero over $K$. Finally specialize the independent entries one at a time to the desired coefficients in $F$. At each step scale the four coordinates to have minimum valuation zero at the linear parameter minus its target value. Reduction retains a nonzero vector satisfying the specialized homogeneous equation. This proves the lemma and completes the alternative argument.
