# A short equation with a long first counterexample

The [seven-letter version](Seven.md) gives an equivalent shorter equation and the first large minimum for finite tests. The [extension through fifteen occurrences](Returns.md) gives eight further exact minima and a uniqueness theorem for shortest returns at every length. [One comparison](Spines.md) determines the order of all mixed combs at a given length whenever the two values differ.

Let $*$ be any left-distributive operation, so $a*(b*c)=(a*b)*(a*c)$. Pick $x$ and form

$$
x_1=x,\qquad x_{j+1}=x_j*x.
$$

Suppose the sequence returns to $x$. **Must $(x*x_{16})*x=x$?**

Assume some Laver table has first-row period at least 32. Let $q(5)$ be the least exponent of such a table. Then the answer is **no**, and the shortest possible return time in any counterexample is **exactly** $2^{q(5)}$. Here a return at time $n>0$ means $x_{n+1}=x$. Even allowing an infinite ambient set cannot shorten the time. See [`firstReturn`](Period32.lean).

The same hypothesis makes a specific arithmetic version of the proposed law false. [Theorem D](README.md#theorem-d) gives two lower bounds on how hard it is to expose the failure. Write $T$ for Goucher’s ZFC with a proper class of 1-superhuge cardinals and $L_i=f_{\varepsilon_0+2}(i)$ in the normalization of Theorem D.

* Every [refutation in $T$](Period32/Hardness.lean) has charge greater than $2^{L_{2047}}L_{2047}$.
* **Add the false sentence as an axiom.** Every [derivation of contradiction](Period32/Consistency.lean) in the enlarged theory has charge greater than $L_{2048}$. Its height or its largest single-node charge exceeds $L_{2047}$.

These are lower bounds in [Goucher’s expanded Hilbert proof trees](https://github.com/apgoucher/q5_bounds/blob/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Q5/Lower/Request.lean). They require only the one crossing. Neither totality of $q$ nor consistency of $T$ is an extra hypothesis. [`algebraic`](Period32.lean) states the implication with the existence of a finite counterexample as its sole premise.

## Why one entry suffices

Number the points of the shortest cycle by $1,2,\ldots,s-1,0$, with indices taken modulo $s$. Right multiplication by point 1 is cyclic successor. Point 0 fixes point 1 on the left, hence fixes every point by left distributivity. The delicate step is that two points on the cycle always multiply to another point on it. In row $i$, the first entry is $i+1$ modulo $s$. To get the next entry from a value $v$, multiply $v$ by point $i+1$. Either $v=0$ or the row of $v$ has a larger index. Descending induction on rows now proves closure and the same alternative for every entry. [`Orbit.closed` and `Orbit.restrict`](Period32/Orbit.lean) construct the finite table on this cycle.

The two table laws force $s$ to be a power of two. Here is the argument in [`Cyclic.binary`](Period32/Cyclic.lean). If $r=2^k$ divides $s$ with odd quotient greater than one, put $a=s-2r$. In rows $i>a$, projection modulo $r$ and row growth leave only two possible values at columns $r$ and $2r$, namely $0$ and $s-r$. If column $2r$ is zero, periodicity forces column $r$ to be zero since $s$ is an odd multiple of $r$. If both entries are $s-r$, the recurrence repeats that value at all positive multiples of $r$, impossible at column $s$. Thus every row above $a$ returns to zero at $r$. Since $r$ divides $a$, the recurrence makes row $a$ count through $a+1,\ldots,s-1,0$. Its return at $2r$ and failure to return at $r$ contradict the odd quotient.

On the cycle, $(x*x_{16})*x=x$ says precisely $1*16=0$. The first zero of row 1 is its period, a power of two. It divides 16 exactly when it is at most 16. Thus the first failure occurs in the table of size $2^{q(5)}$. The canonical table supplies equality in the bound. This argument uses the finite table results in [Goucher’s development](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c/Q5Bounds/Tables).

## What the proof bound measures

[`matrix`](Period32/Syntax.lean) is a fixed bounded arithmetic formula $P(w)$. It checks a candidate size $s>16$ and two parameters coding a square array by the arithmetic beta function. It checks closure, the two table laws and the single inequality $1*16\ne0$. All choices are bounded by $w$. The syntax contains no period function, exponentiation or proof predicate. [`orbit_iff`](Period32/Orbit.lean) identifies $\forall w\,\neg P(w)$ with the proposed orbit law in ordinary mathematics. [`leastSize`](Period32/Hardness.lean) proves $w\ge 2^{q(5)}$ for every successful code. The minimum return time concerns the orbit itself. The code can be larger.

For the Hilbert statements let $E$ be Goucher’s set-theoretic translation of $\exists w\,P(w)$ and let $B=\neg E$. The refutation has conclusion $\neg B$, and the enlarged theory is $T+\{B\}$. This choice fixes the syntax. An alternative encoding would require its own proof-length comparison.

Theorem D gives a witness below $C<q(5)-1$ for a sufficiently short proof of $E$, contradicting the lower bound on $w$. Passing from $\neg B$ to $E$ costs at most a factor of ten. For the second claim, [`deduct`](Period32/Deduction.lean) discharges a closed axiom from a tree of charge at most $S$ at cost at most $128S(S+1)$ when the axiom fits. If it does not fit, [`erase`](Period32/Deduction.lean) shows that the proof never used it.

More generally [`extract`](Period32/Consistency.lean) works for any bounded test and $S\ge16$. A witness bound for the original theory at charge $10(128S(S+1)+3S+10)$ suffices to extract a small passing example from a contradiction of charge at most $S$ under the universal denial of that test. In the unused-axiom case, a short contradiction in the original theory would give a short proof of an existential with identically false matrix. One step in the index of Theorem D pays for the entire transformation.

## Scope and verification

This gives a natural $\Pi^0_1$ sentence with a **conditional lower bound on refutation length**. Under the crossing hypothesis the sentence has a finite counterexample. A concrete counterexample could in principle be checked in arithmetic, so this does not establish independence. The Lean development leaves existence of the crossing open. It also makes no claim that the displayed sentence lacks a short proof in $T$ under that hypothesis alone.

With the [pinned Goucher checkout](README.md#reproduction), run the following from this directory.

```sh
python3 check.py "$deps/q5" --replay-period
```

The checker builds the basic proof of D, verifies [184 axiom reports](AuditPeriod.lean) against the [record](../verification/period32-axioms.txt), and runs Lean’s kernel replay on the 57 Period32 modules with the imported environments trusted.
