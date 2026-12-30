# Theorems B, D and E in Lean

[Theorem B and the two-color example](TheoremB.md) · [Theorem E and its remaining hypotheses](TheoremE.md) · [One comparison orders exponentially many bracketings](Spines.md) · [One comparison through every length](Across.md) · [Shortest returns and exact test sizes through fifteen](Returns.md) · [A short equation with a long first counterexample](Period32.md) · [Build instructions](README.md#reproduction)

## Theorem D

At the first order $m=q(5)$ with first-row period at least 32, how large a proof can we use while keeping every witness below one smaller order $C$?

[Theorem D](../manuscript/laver-consequences.tex#L2231) raises the proof charge in Adam P. Goucher’s [witness theorem](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower.lean#L214) from $f_{\varepsilon_0}(120)$ to $f_{\varepsilon_0+2}(2047)$. It lowers the common ceiling to $C=R'(\theta_7)<m-1$. The row and its argument are evaluated at $m$.

We use Goucher’s [proof trees and charge](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower/Request.lean) for translated bounded existential requests in ZFC with a proper class of 1-superhuge cardinals. Each copy of a subtree counts. The proof provides a standard witness for each qualifying request **and** bounds the maximum of the least witnesses. The maximum alone would omit requests with no witness.

## Statements

* [`largerCharge`](TheoremD/Comparison.lean) proves the strict increase numerically by comparing diagonal iterations at finite types. It requires no table hypothesis. This does not assert a strict increase in the maximum least witness.
* [`theoremD` and `theoremD_range`](TheoremD.lean) give the displayed charge and the entire range $i\le 2^d-2$ for $d=f^{\circ4}(2)$ and $f(t)=t2^t$. The [successor operation](TheoremD/Renew.lean) iterates a function $n+1$ times starting at $n$. We apply it twice to Goucher’s `Hierarchy.fastEpsilon`.
* [`theoremD_extended`](TheoremDExtended.lean) takes $D=f^{\circ256}(8)$ and $d=g^{\circ 2^{D-8}}(8)$ where $g(t)=f^{\circ 2^t}(t)$. Only this extension imports the low configuration from [laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543). The required configuration follows from the same period condition.

The root files supply [`bounded_reflection`](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower.lean#L203) to the [basic](TheoremD/Statement.lean) and [extended](TheoremD/ExtendedStatement.lean) statements. The only mathematical hypothesis in those root statements is `∃ d, 32 ≤ period d 1`, besides the range restriction on a variable index. This work does not establish the crossing or the certificate sizes in Theorem E.

## Proof guide

1. [Paths](TheoremD/Paths.lean) constructs the starting line from Goucher’s rows. [Long](TheoremD/Long.lean) identifies the table actions in the two projects, splits off the last link and transports the prefix to get the longer line. [Extension](TheoremD/Extension.lean) checks its length.
2. [Renew](TheoremD/Renew.lean) uses one link to rebuild a grid below a new endpoint. Lean reserves $4p+8192$ indices to simplify the arithmetic. [Iteration](TheoremD/Iteration.lean) iterates the rebuild and doubles the outer path while retaining the first step. [Budget](TheoremD/Budget.lean) uses three initial links to pay for the start and reserves a final link for the compiler.
3. [Ceiling](TheoremD/Ceiling.lean) proves the strict bound on $R'(\theta_7)$. [Project](TheoremD/Project.lean) projects the grid, row identities and precision conditions **before** applying `liftGridOfRows` at $C$. The paper projects the output of the lift. Both arguments avoid assuming the period condition at $C$.
4. [Client](TheoremD/Client.lean) adapts the initialization and execution steps from Goucher’s Graph, Reduction and FiniteReflection. Batteries’ `open private` exposes his existing `programAt` proof before the order is chosen. [Compile](TheoremD/Compile.lean) reuses his uniform script and gives the witness bound at any funded charge. The source deduction has grade $2^{256}+101$ in each coordinate.

## Reproduction

Use Python 3, Git and Elan. This directory uses Goucher’s Lean 4.33.0-rc1 independently of the other [Lean supplement](../lean/README.md). From this directory run the following commands. Choose an empty directory for the external checkouts.

```sh
deps=$(mktemp -d)
git clone https://github.com/apgoucher/q5_bounds.git "$deps/q5"
git -C "$deps/q5" checkout --detach 4997b0cf25f2ae8cf2633c07cab80b379aacd09c
git clone https://github.com/hzyhhzy/laver-table-results.git "$deps/laver"
git -C "$deps/laver" checkout --detach d736642700645d84b608f9cf264a91f80889d543
(cd "$deps/q5" && lake exe cache get \
  Batteries.Tactic.OpenPrivate Mathlib.Data.Fin.Basic Mathlib.Data.Fin.Tuple.Basic \
  Mathlib.Data.Nat.Find Mathlib.Data.Nat.Pairing Mathlib.Data.Quot \
  Mathlib.Logic.Equiv.Basic Mathlib.Logic.Godel.GodelBetaFunction Mathlib.Logic.Relation \
  Mathlib.Order.Bounds.Defs Mathlib.Order.Fin.Basic Mathlib.Order.MinMax \
  Mathlib.Algebra.Polynomial.Taylor Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pigeonhole \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Order.Monotone.Basic Mathlib.Tactic.ByContra Mathlib.Tactic.Tauto)
python3 check.py "$deps/q5" "$deps/laver" --interface
python3 check.py "$deps/q5" "$deps/laver"
```

The [checker](check.py) verifies both clean revisions, builds Goucher’s modules with Lake, and compiles the imported Laver sources and this supplement in a fresh temporary directory. The interface check stops after [eight checks](TheoremD/Audit.lean) with the reflection deduction as a theorem parameter. The full build compiles several thousand upstream modules and adds [three checks](Audit.lean) with that parameter discharged. It also checks [Theorem E](TheoremE.lean) and compares [fifteen reports](AuditE.lean) with the [recorded output](../verification/theorem-e-axioms.txt). The full build also checks [B](TheoremB.md) and compares its [twenty-nine reports](AuditB.lean) with the [record](../verification/theorem-b-axioms.txt). The full build checks the [finite equation](Period32.md) as well as [short tests](Returns.md) and [mixed combs](Spines.md). It compares [184 reports](AuditPeriod.lean) with the [record](../verification/period32-axioms.txt). Both modes reject unexpected axiom reports. The allowed set is `propext`, `Classical.choice` and `Quot.sound`.

To check both finite equations and replay the 57 Period32 modules, run `python3 check.py "$deps/q5" --replay-period`. To check B and replay its fifteen modules, run `python3 check.py "$deps/q5" --replay-b`. To check E and replay its sixteen proof modules separately, run `python3 check.py "$deps/q5" --replay-e`. This mode builds the basic proof of D and skips the optional longer line, so it needs only the Goucher checkout. The second pass uses Lean’s own kernel with imported environments trusted.

Allow extra time and memory for [the fifteen-occurrence enumeration](Period32/Fifteen.lean). On the development host, compiling this module took about an hour. The Lean process used about 38 GiB of resident memory at one observation. The five blocks run sequentially. Kernel replay checks the reductions again.

The interface and full modes passed. See the [verification record](../verification/RELEASE.md) and [axiom output](../verification/theorem-d-axioms.txt). The new Lean files are AI-generated. These checks use the Lean kernel and the pinned definitions. Independent review of their mathematical interpretation remains welcome.
