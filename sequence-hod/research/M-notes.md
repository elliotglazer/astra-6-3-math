# Working out the rank comparisons

These are the assembly notes for [§§1 and 19](../manuscript/sequence-hod.pdf). The [ledger](M-ledger.md) traces the hypotheses to the individual proofs. The problem is to move the truth of a fixed sentence between ranks. The two persistent pieces of information are a rank itself, on the realization side, and a certificate of a set-symmetric interpretation, on the reversal side.

## Carrying a rank

Let $R_\sigma$ say that a nonempty rank satisfies $\sigma$. Suppose the ambient theory has Choice and unboundedly many measurables, and $V_\alpha^H\models\sigma$. The countable lists of hereditary definitions present no external choice difficulty. Bound their possible codes by Collection first, choose them, and interleave. The same reasoning works in ZF with DC because the choice here is indexed by $\omega$. The class $H$ therefore has DC. To obtain measurables in a model with the very same rank, take the inner model of C:rank. A satisfaction test in a fixed structure is absolute, even if other ranks above the structure have changed. This proves the implication from $E_1$ to $E_3$.

For the passage from $E_3$ keep a record of the data available at each stage.

| Stage | Datum | Subsequent use |
|---|---|---|
| Choose $\alpha$ | $V_\alpha\models\sigma$ in $T_0$ | Fix the bound in C:prep. |
| C:prep | $M=D_0(A)$, $A$ a set of streams, $D_0$ a choice symmetric ground with unbounded measurables. The rank and its power set agree. | $M$ has SVC and the required stream surjections. It can be used directly for E:external. |
| E:install | A choice ground $D^*$, a model $N=D^*(A)$ and a common set extension. The rank in $N$ is the one in $M$. | The order is set-sized once the preparation of $D^*$ is complete. Apply E:internal to this presentation. |
| E:internal | $K=D^*(A^*)$ with $K=H^K$ and the prescribed rank. | This is the witness for $I$. The bounded stream generator $A^*$ and the choice extension of $D^*$ also allow F:exact. |
| F:exact | $H^U=K$ with $U$ generic over $D^*$ and over $K$ | Every internal assertion proved in $K$ holds literally in $H^U$. F:base adds the SVC conclusion there from the outside fixed parameter. |

E:external gives the shortest route to $E_2$. For simultaneous realization the last three rows are important. If we have separately realized an internal equation and an external rank, we still need the two objects to coincide. Security of $D^*$ in the trivial extension gives $V=\mathrm{HOD}$ there, and the preparation gives eventual GCH. These are the hypotheses on the ground for the last row. Unbounded measurability ascends past any one set-forcing size. The one model $K$ is therefore enough for both uses.

## Moving a certificate down

Suppose $T$ is either unbounded Woodinness or unbounded strength. With $U\models\mathsf{ZFC}+T$ write $D=\mathrm{HOD}^U$. By F:hod applied to $H^U$, a suitable rank of this class supplies the system in $D$. In particular the formula for the existence of the system has the form

$$
          \theta_\sigma=\exists t\ \forall u\ \varphi_\sigma(t,u),
$$

with bounded matrix. A witness consists of set data. For example, in certifying DC the test must range over the appropriate trees and branches in the symmetric model. The power-set tests are part of the certificate. They refer to all candidate subsets through the universal test. F:bounded proves the equivalence using the entire name pools, including the converses. It also gives a rank bound for protecting this assertion in the upward direction.

Choose such a $t$ in $D$. In $D$ enumerate its pointed transitive closure by an ordinal $\rho$, putting $t$ first. Code the edges by ordinals, recording $\rho$ independently of the edges. Even for $t=\varnothing$, the domain is the one-point ordinal. Use Hmodel with this ordinal set $q$ above the field and code bounds. From $q\in D$ we have $\mathrm{HOD}^U(q)\subseteq D$. The receiving model $N$ is transitive with $q\in N\subseteq D$. Every nonempty subset of the coded field in $N$ is among those already considered in $D$, so the relation is well founded there. The unique collapse gives the identical set $t$ at the first point. For $u\in N$ bounded absoluteness transports $\varphi_\sigma(t,u)$ from $D$. Thus $N\models\theta_\sigma$. The class assertion holds in $N$ by the construction itself. This is $A_2(T)$.

Two height choices enter in different places. To decode this certificate we need only the field, code and a height above the prescribed bounds. To obtain the class assertion at a set height we need the internal inheritance proof in H. Here “unbounded” means unbounded in the ordinals of $N$. A set height can suffice for both purposes.

## Moving a certificate up

Given the system in a choice universe satisfying $T$, restrict to a condition witnessing DC and the rank statement. The ordinal $\alpha$ is decided on a refinement. F:bounded fixes a rank containing the tests to protect. Carry out the preparations of G with this delay. In the prepared ground take a generic through the same condition. Its symmetric interpretation satisfies DC and has the specified rank statement. The preserved object is this bounded assertion about the interpretation. We do not need exact equality of all its high ranks with those in a different extension.

Apply F:common and F:exact. The model to be realized is generated by streams, has the desired rank and lies between the new ground and a set extension. This gives $A_3(T)$ and therefore $A_1(T)$. Conversely, from $A_3(T)$ take the common extension supplied by symmetric groundhood. It has Choice and gives SVC in $H$. The choice-ground theorem places a choice ground of $U$ inside $H$. The generator and intermediate-model calculations present $H$ by symmetry over a ground with $T$, using downward transfer. This gives the other route to $A_2(T)$.

## Which implication uses the additional comparison

The direct statement of F:general and the conditional observation [M13](M-ledger.md) have different hypotheses. The latter singles out a sufficient extra transfer for the one sentence $\theta_\sigma$. To see why it suffices, in the rank theory derive $\mathrm{HOD}\models\theta_\sigma$ by the rank and certificate construction. Apply the additional implication of M13, then read the resulting system by F:bounded. No general transfer axiom enters the two unconditional reversals, where the receiving model has just been constructed. The construction for measurables also stands on its own.
