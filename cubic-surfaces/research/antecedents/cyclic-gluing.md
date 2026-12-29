> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Cyclic punctured orders and a caution on coherent first classes

Root work note, 28 Dec 2026. Use e8-stop §20 notation. Over K write O=Z₃[σ], λ=σ²−σ, M=A[λ], T=T_λ A. Let L/K be cyclic of order n=3^J with generator g and exponent a. All bad places and three split.

## 1. Projection to an untwisted Selmer condition

For 1≤j≤J choose ε_i=±1, e_i=3^{i−1} and put
\[
 P_j(u)=\prod_{i=1}^j(u^{e_i}-σ^{ε_i}),\quad
 d_j=\deg P_j=(3^j-1)/2,\quad B_j=O[u]/P_j,\quad t=u-1.
\]
Descend a product with Tate module T⊗_O B_j by the action ρ_A(s)u^{a(s)}. The t-kernel identifies with T/λ^j T by multiplying a rational representative by t, then setting u=1, since P_j(1) generates (λ^j). Good unramified places have unramified Kummer images. At old split places these identify with the λ^j-Kummer images by elementary divisors of t over O.

At good ramified q away from three assume the decomposition and inertia in the order 3^j quotient coincide, inertia generator acting by u^{l c}, l=3^s, 3∤c, 1≤l≤e_j. Assume F_q−1=λ times an invertible operator on T. Choose a Frobenius lift with a=0 modulo 3^j. Local 3-primary points are
\[
 M\otimes\ker(t^l:\bar B_j\to\bar B_j),\qquad
 \bar B_j=\mathbf F_3[t]/t^{d_j}.
\]
First take Frobenius invariants (exactly λ-torsion) and then inertia. For j≥2 we have l<d_j. Modulo t these points are represented by m t^{d_j−l}, m∈M. Use m t^{d_j−l−1} as t-division inside λ-torsion. Its coboundary is zero on Frobenius and gives c m t^{d_j−1} on inertia. Under the t-kernel identification this last term has scalar −cP_j(1)/λ, by reducing t^{d_j} with P_j then setting t=0. Thus the full local t-image is purely ramified in the last λ digit.

Consequently a global t-Selmer lift on B_j with these local hypotheses gives an old λ^{j−1}-Selmer lift with the same reduction. This does not produce the punctured t-lift. The calculation uses l<d_j and the Frobenius condition.

## 2. Coherent primitive first classes need not give arbitrarily deep invariant lifts

An integral model, without any claim of arithmetic realization. Take n≥9, 2≤b≤2J, R=O[g]/(g^n−1), N=∑_{i=0}^{n−1}g^i, t=g−1 and
\[
 \Lambda=R+O P\subset R[1/3],\quad P=N/\lambda^b .
\]
Then Λ^G=O P and Λ/λΛ=(F₃[t]/t^{n−1})⊕F₃ P, since tP=0, λ^b P=N. So w=t^{n−2} mod λ is a non-old invariant. For both orientations at each level j let
\[
 a_j(g)=g^{e_j}-σ^{ε_j},\quad
 V_j=(g^n−1)/a_j(g),\quad
 Q_j=V_j/t-\lambda^b P/(1-σ^{ε_j}).
\]
These are polynomial divisions for V_j/t. We have a_j Q_j=0, t Q_j=V_j and
\[
 Q_j\bmod λ=t^{n−e_j−1},\qquad
 t^{e_j−1}Q_j=w\bmod λ,\qquad
 t^{e_{j+1}−e_j}Q_{j+1}=Q_j\bmod λ.
\]
The last formula holds for either sign at either level. Thus mod-λ matching through π^{e_j}, π=g−1 on each primitive factor, is compatible with this lattice. The involution conjugating O and inverting g preserves Λ and each primitive space. Since n−e_j−1 and n−2 are odd, project to the negative sign without changing the residues.

The maximum depth of an invariant lift of w is b. Indeed (N−n)/t is such a lift through b. Conversely write a lift as f+cP with f∈R. Then t f≡t^{n−1} modulo λR while λ^{b+1}Λ⊂λR. Thus no lift through b+1 exists. Equivalently Norm(Λ)=λ^b OP, with this defect independent of J. For b=1 the correction term in Q_j has a nonzero old residue and all-level matching breaks down. This tests only data on the free point lattice, not constraints on compatible Selmer lifts before restriction or on a dual family of isogenies.
