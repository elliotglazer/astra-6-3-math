# A finite charge criterion for an iterated reflection bound

Source is apgoucher/q5_bounds at 4997b0cf25f2ae8cf2633c07cab80b379aacd09c.
Paths below are relative to Q5Bounds/.

## What can be used directly

Write T for Q5/Lower/Superhuge.lean:109 and Z for its first disjunct
(PureZF or choice), in the SAME signature. Write M = fastEpsilon 120.
Q5/Lower.lean:214 and Q5/Lower/Request.lean:81–113 give the following rule,
assuming a period reaches 32. For one Bounded matrix p in the arithmetic
signature and one T derivation of translation(∃n p(n)) costing at most M,
if every standard accepting n is ≥ b then b < q5. To get b < q5−1 use
n ≥ b+1. No soundness hypothesis on T is needed.

The fixed bounded_reflection of Q5/Lower.lean:203 is a deduction in a
different calculus. Its grade bound does not bound a Hilbert derivation in
T of reflection for Z. Q5/Lower/ProofCode.lean:55–65,104–106 gives an
upper bound on the numerical input encoding of an already charged proof.
This implication does not construct a short proof of correctness of the
verifier in T.

## One computation, with no unrolling of its runtime

Fix a finite program computing M by Cantor.lean's recurrences on ordinal
terms, then computing the desired iteration count and iterating the specified
envelope. The iteration count may itself be M. For the ordinary Z envelope
at x list all well-formed bounded requests and proofs of size ≤ x, and
search for a witness for each, taking the maximum of the minima (include
0). A concrete alternative is to scan codes through expand(x) using
ProofCode.input_le, checking the decoded trees, syntactic size and matrix.
This needs an exact decidable parser for the chosen language and theory,
including the pure schemas. It must not rely on a decision oracle for
truth. For a uniform envelope with free inputs use the corresponding
proof predicate and reflect its universal-existential conclusions, looping
over the prescribed finite input box. For conditional requests use a
disjunctive conclusion allowing failed premises. No reflection for T itself
is involved.

Let R be the single arithmetized reflection sentence for exactly that
parser and conclusion class, saying every accepted proof supplies a witness
(for each input, when applicable). The existence proof for the program run
uses R, finite search and induction on the iteration count. The proof that
ANY completed run dominates the desired value needs no R. Each candidate
proof occurs in the finite scan and the successful search supplies an upper
bound on its least witness. Use monotonicity for iteration, or search in
increasing order to recover the exact envelope. This argument also works if
the envelope discards untrue sentences when taking a maximum. An untrue
accepted conclusion would prevent completion.

Use a fixed register machine and let p(n) assert existence of an accepting
run with output G(M)+1 (the machine performs the final increment). Require
output ≤ n and every certificate parameter ≤ n. In particular n need not
equal the output. A concrete bounded coding uses one pair a,b per register
and program counter with value r at time i given by
a = q·(1+(i+1)b)+r, r < 1+(i+1)b, q,r ≤ n.
Bound the time by n, check the initial state, every transition and the
final state. Fix the machine and expand its finite transition disjunction.
Use < n+1 for ≤ n. These are exactly the constructors of Theory.lean:14–34.
Every finite run has such a code by choosing b a large multiple of the
factorial of the time plus one, then using CRT (a common divisor divides
the time-index difference and is coprime to b). Increase n to fit all the
parameters. Conversely residues are unique, so an accepted run has the
advertised output by determinism. No numeral for M appears in p. To use
this route one must specify the machine and verify the one-sided standard
decoding bound, or supply an equivalent bounded trace formula and that bound.

## Three checkable Hilbert certificates suffice

Fix A saying there is a transitive set model of Z with standard internal ω
(ω of the ambient universe). The unused unary j can be interpreted as the
identity. Fix R as above and B = translation(∃n p(n)). All A,R,B are closed.
The following are explicit remaining size hypotheses, with E₀=2,
Eᵢ₊₁=2^Eᵢ and N=E₁₀₀.

1. A Hilbert DAG for T ⊢ A.
2. A Hilbert DAG for Z ⊢ A → R.
3. A Hilbert DAG for Z ⊢ R → B.

For EACH DAG require at most N lines, contexts of length at most N, and
expanded formulaSize at most N for each line and equality substitution
template, termSize at most N for each specialization, introduction or
substitution term. These conditions can be weakened to the exact additive
charge below. They are hypotheses, not estimates of proofs already built.

Every line must be an actual instance of Foundation/Logic/FirstOrder/
Derivation/Core.lean:21–169 with earlier premises. For line i compute
cᵢ = |context| + formulaSize(conclusion) + 1 + annotation, plus the sum
of c over its premise occurrences. Annotation is zero except for the
template, instantiation term, or sum of 1+termSize over the substitution.
By induction this is exactly proofSize after expansion
(Request.lean:27–75). Thus each local cost is ≤ N²+3N+1, each root charge
is ≤ (2^N−1)(N²+3N+1) by binary branching. Extend the two Z proofs to T
via Theory.lean:65ff and proofSize_extend. Two modus ponens nodes then cost
exactly formulaSize(R)+formulaSize(B)+2 more. The total is ≤
3(2^N−1)(N²+3N+1)+2N+2 < 2^(2^N) = E₁₀₂.
Alternatively check the three exact root charges plus those two nodes ≤ M.

Here E₁₀₂ < M follows without any general monotonicity theorem in the
ordinal index. Descend from t₁₂₀ by limit steps at input 120 until the first
successor. This terminates by strict ordinal decrease on Cantor normal
forms. The last limit step must append 121 copies of 1 (a descent inside
a limit exponent leaves a positive exponent). Thus the result is α+121.
For every ordinal under consideration f_α(x) ≥ x+1 by transfinite induction.
Consequently f_(α+1)(x) ≥ 2x+1 and f_(α+2)(x) ≥ 2^x for x ≥ 1.
The next successor at 120 dominates 121 iterations of exponentiation
starting at 120, and further successors only increase the value there.
See Q5/Lower/Cantor.lean for the exact n+1 conventions.

The intended first certificate can use the superhuge measure directly.
For λ>κ the fine κ-complete ultrafilter on order-type-κ subsets projects
to a uniform κ-complete ultrafilter on κ via s ↦ otp(s∩κ), on the large
set where κ∈s. Fineness and κ-completeness force every tail into the
projection. Regularity follows by excluding a short cofinal partition,
and 2^μ≥κ for μ<κ would separate κ many points by μ binary tests whose
measure-one halves have large intersection, impossible. Hence V_κ supplies
A. The second certificate uses satisfaction for this set model and
arithmetic absoluteness. These are proof plans only. No source theorem
located in this checkout supplies their charged Hilbert trees. In particular
the DAG bound and the size of M alone do not discharge the three hypotheses.
