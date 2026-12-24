# Theorem E in Lean

[Paper, §8.5](../manuscript/laver-consequences.pdf#page=33) · [Statements](TheoremE.lean) · [Build instructions](README.md) · [Axiom reports](../verification/theorem-e-axioms.txt)

What if an answer lets the next question use a longer proof? The formal result bounds **every legal history**, including choices made after seeing the answer, its tag and its running time. One short Hilbert derivation of the scan request suffices for all histories.

## Statements and remaining assumptions

Fix a [catalogue](TheoremE/Catalogue.lean) with three primitive recursive descriptions. They test the syntax of the program, premise and proof triple, simulate a program at a given step, and simulate the counterexample search at a given step. A reported counterexample must refute the specified predicate. The catalogue determines a single bounded arithmetic [matrix](TheoremE.lean). The matrix is independent of the Laver table and the client's choices.

Let $M=f_{\varepsilon_0}(120)$, $r=R^{\circ M}(M)$, $s=R(r)$ and $v=R^{\circ(3s+3)}(s)$. Assume the first-row period reaches 32. Supply a proof of the set-theoretic translation of the existential closure of this matrix in Goucher’s Hilbert calculus for ZFC with a proper class of 1-superhuge cardinals.

| Declaration | Sufficient proof size | Output |
| --- | --- | --- |
| `theoremE_original` | Expanded charge at most $M$ | $v+2<q(5)$ |
| `theoremE` | Expanded charge at most $f_{\varepsilon_0+2}(2047)$ | $v+2<C<q(5)-1$ |
| `theoremE_byHeight` | Height and largest local charge each at most $M$ | $v+2<C<q(5)-1$ |

Each statement also provides [`Result`](TheoremE/Bound.lean). It includes $M\le r\le s\le v$, the completed scans and [`Control`](TheoremE/Adaptive.lean). From $s$ an adaptive client can make up to $3s+3$ calls. At radius $y$ the triple may use up to $y$ bits and the input may be any $x\le y$. A move sets the radius to the maximum of $y$, the reply value and the elapsed step count. The radius stays below or equal to $v$. Every legal next request has a first response. For a true premise it is a program output.

**What remains.** The result is uniform in the catalogue. To specialize it to all ZFC proofs as in the paper, one needs a particular coding, its syntax test and timed simulators, and a verification of their intended meanings. The paper argues for termination by reflection. We have no formal Hilbert derivation of the generated scan request for that catalogue or estimate of its charge. A derivation for a different encoding would need its own size analysis. The code and proof sizes for the TREE and finite sums and products programs are also open.

## How the certificate works

1. [Race](TheoremE/Race.lean) represents a bit string by prefixing one. The scan covers $0<c<2^{n+1}$ and $x\le n$. Invalid strings and the unused code zero contribute zero. The program gets steps $2i+1$, the search gets steps $2i+2$. [Encoding](TheoremE/Encoding.lean) checks each first reply against all earlier instants. The maximum bounds every entry and must be attained unless zero. This gives the exact scan value $R(n)$ by adding $n+2$.
2. [Logic](TheoremE/Logic.lean) builds formulas in Goucher’s arithmetic signature and proofs of boundedness at the same time. All existential choices use the same cap $w$. A successful check implies the intended predicate. Conversely a true predicate passes for all sufficiently large caps. For a bounded universal quantifier the finitely many thresholds have a common upper bound.
3. [Loop](TheoremE/Loop.lean) verifies finite chains using remainders of $a$ modulo $(i+1)b+1$. Completeness uses Mathlib’s Gödel beta lemma. [Primitive](TheoremE/Primitive.lean) implements the seven unary primitive recursion constructors using the same pairing convention as Mathlib. The recursion case checks a chain of states containing the fixed parameter, index and value.
4. The starting value is computed. [Machine](TheoremE/Machine.lean) defines ten deterministic transition rules. [Realize](TheoremE/Realize.lean) proves by induction on finite types that applications implement Goucher’s operators. [Instructions](TheoremE/Instructions.lean) translates the transitions into arithmetic. [Seed](TheoremE/Seed.lean) builds the initial stack by iteration. The description of $M$ uses the numeral 120 and works uniformly at any index.
5. [Certificate](TheoremE/Certificate.lean) assembles the three phases and checks $v+2\le w$. The proof of `matrix_correct` gives an equivalence between existence of a standard witness and completion of the scans. [Termination](TheoremE/Termination.lean) proves the separate semantic existence result under the totality implications for valid triples and completeness of the counterexample searches. Neither is needed when extracting from a short proof.
6. [Adaptive](TheoremE/Adaptive.lean) retains the unused suffix of the scan after each legal play. [Bound](TheoremE/Bound.lean) applies the two witness theorems. For certified functions $f,g$ fitting $r$ bits, `Result.applications` checks the two-call iteration starting at $f(M)$ and all iterations of $f\circ g\circ f$ with input and count at most $s$, including input 32.
7. [Charge](TheoremE/Charge.lean) bounds the actual expanded cost of a tree of height $h$ and largest local charge $u$ by $(2^h-1)u$. Each node pays for its context, expanded conclusion, rule, annotations and substitutions. Lean separately proves $2^M M\le f_{\varepsilon_0+2}(2047)$. A small number of shared lemmas alone does not establish either size condition.

The [full checker](check.py) compiles these files and compares [AuditE](AuditE.lean) with the recorded output. The interface-only check stops before the reflection proof and skips E. For E alone, `python3 check.py /path/to/q5_bounds --replay-e` builds its dependencies, checks the fifteen reports and replays all sixteen E proof modules with Lean’s kernel.
