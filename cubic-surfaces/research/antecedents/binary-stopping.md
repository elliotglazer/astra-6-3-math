> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Binary coefficient orders for chart stopping

Argument for checking, 28 December 2026. I give the analogue of the socle test in [e8-affine §§14–15](e8-affine.md) for the **binary** order of [conductor_three §§27.1, 29](conductor_three.md). The nonprojective first form is different in this order. In particular it can be nonzero even on the socle of a cyclic factor.

## 1. Hypotheses

Over $K=k(\zeta_3)$ use $O,\lambda,M,\beta$ of [e8-stop §§1–2](e8-stop.md). Write $A$ for the **new scalar twist**, $a_i$ for the earlier characters, $\mathcal Q_i$ for the places of their ramification. Assume $r\ge1$, each $\mathcal Q_i$ nonempty with only good residual-split places off three, and there every other $a_j$ vanishes locally. At each place of bad reduction of $A$ and each place over three the $a_i$ vanish locally. Assume $B_q=(F_q-1)/\lambda\bmod\lambda$ invertible at the earlier ramified places. Use Frobenius with $a_i(F_q)=0$ there and inertia $a_i(I_q)=1$. Assume a prime of ramification of the new scalar at good residual-split reduction of the original variety, disjoint from all old supports, so old-extension rational three-primary torsion is killed by $\lambda$. Write $T=M^{G_K}$.

Put
\[
  \mathscr R=O[t_1,\ldots,t_r]/(t_i(t_i-\lambda)),\quad R=\mathscr R/\lambda,
 \qquad n=t_1\cdots t_r,\quad n'=n_{\widehat{\imath}}=\prod_{j\ne i}t_j.
\]
The integral representation extends scalars to $\mathscr R$ with extra action by the product of the powers $a_i$ of $\tau_i=1+u t_i$, $u=(\lambda-1)/2$. Use [conductor_three §29](conductor_three.md). On $R$ the $\tau_i$ reduce to $1+t_i$. Put $\bar t_i=-t_i$ together with scalar conjugation. The form $\ell(x\bar y)$ for $\ell$ extracting the coefficient of $n$ is perfect by tensoring one-variable matrices. It is Hermitian or skew-Hermitian according to $r$, and the $\tau_i$ are unitary. This gives a self-duality at three over $K$: pair by the old duality extended by the adjoint rule and compose with $\ell$. The matrix in the monomial basis gives the rational morphism to the dual after splitting, unitary invariance descends it, and integrality with unit determinant identifies the lattices at three. No positivity is needed. Modulo $\lambda$ the residual pairing is
\[
          \beta_R(x,y)=[n]\beta(x,\bar y)
\]
up to a unit. Write $S$ for the first Selmer space and $C$ for its first lifting pairing. Both radicals are the image of two-layer Selmer by self-duality of the extension up to sign. Multiplication by each scalar has its bar as adjoint. The rational torsion subspace is $n$ times the ordinary torsion first Kummers of $A$, since the only rational kernel vectors are $nT$ and the integral embedding of the untwisted factor uses $\prod_i(t_i-\lambda)$.

## 2. The cyclic calculation

Write $R'=R/(t_i)$, $U_i$ for the omitted-coordinate first group relaxed at $\mathcal Q_i$. Write $r_q,v_q$ for its inertia and Frobenius readings in $M\otimes R'$ at those places. Locally the first condition on $S$ is the unramified space with Frobenius in $t_i(M\otimes R')$. Indeed integral inertia-invariants have $i$-coordinate in $(t_i-\lambda)$ and reduce onto this space. These unramified cocycles are Kummer by taking a rational preimage under $F_q-1$ and a torsion boundary. They are half the local space by the local Euler characteristic and self-duality. Thus both generator readings lie in $t_i(M\otimes R')$, inertia being a coboundary.

One has
\[
                \ker(t_i:S\to S)=t_i U_i.                    \tag{1}
\]
Here $t_i$ on the right denotes inclusion. For $s$ with $t_i s=d b_i$, inertia at $q\in\mathcal Q_i$ forces $t_i b_i=0$, so $b_i=t_i c_i$. Then $s-d c_i=t_i x_i$ for an ordinary cocycle. Its local conditions and the converse follow from the calculation above and the splitting at the controls. At a different ramified place use the split direct sum in the $i$-th coordinate. The kernel of $x_i\mapsto t_i x_i$ consists of $a_i n'T$ by the connecting map on invariants.

If $x,y\in U_i$ with every $v_q(y)=0$, then
\[
 C(t_i x,t_i y)=
       \pm \sum_{q\in\mathcal Q_i}[n']\beta(B_q r_q(x),\bar r_q(y)).       \tag{2}
\]
Here and below use compatible inertia weights in the sum if the chosen local scalar parameters differ. Lift $t_i x$ globally by $(t_i-\lambda)\widetilde x$, with any lift of the omitted cochain. Its bottom differential belongs to $t_i$ times the omitted module and pairs to zero identically against $t_i y$. The same holds for the discrepancies off $\mathcal Q_i$ by using the same inclusion on Kummer lifts. At $q\in\mathcal Q_i$ take as local lift the sum of the coboundary of a lift of $r_q(x)$ and the unramified cocycle of value $(t_i-\lambda)\widetilde v_q(x)$. The inertia is correct modulo $\lambda$ since $u\equiv1$. After division by $\lambda$, the discrepancy modulo $t_i$ reads $-B_q r_q(x)$ at Frobenius. Its inertia reading includes $-r_q(x)$ but this pairs with $v_q(y)=0$. The cup on the two generators gives (2). Without the zero-Frobenius hypothesis there is a second term and it must be retained.

## 3. The binary socle test

Let $U$ be the original first group of $A/K$ relaxed at $\mathcal Q=\bigcup\mathcal Q_i$ and $Y$ the group strict there. Assume

* Each tuple $(r_q(y))$ subject only to $\sum_{q\in\mathcal Q_i}\beta(B_q v,\operatorname{aug}r_q(y))=0$ for all $v\in T$ occurs for some $y\in U_i$ with $v_q(y)=0$.
* The Frobenius image of $U$ at $\mathcal Q$ is $(B_q v)_{q\in\mathcal Q}$ with one common $v\in T$.
* Every element of $Y$ lifts by augmentation from $S$.

Then $C$ is nonsingular on the sum of nonfree indecomposables in any decomposition of $S$ modulo torsion Kummers.

Take $s$ in the socle of the quotient, orthogonal to the kernel of multiplication by $n$ there. Lift it to $S$. Each $t_i s$ is torsion but its localization at $q\in\mathcal Q_i$ vanishes. Torsion reads $n B_q v$ there, forcing $t_i s=0$. Also $nS$ misses torsion. Write $s=d c_i+t_i x_i$ as in (1). Since $n t_i=0$, (2) and the first assumption imply $r_q(x_i)=n' v_i$, $v_i\in T$ common across that batch, by nondegeneracy of the $[n']$ coefficient pairing. Subtract $a_i n'v_i$ and adjust $c_i$ so each $x_i$ is unramified.

For $i\ne j$, evaluation of $s=d c_i+t_i x_i$ at $I_q$ for $q\in\mathcal Q_i$ gives $t_i c_i$. Comparing with the expression for $j$ after multiplication by $t_j$ gives
\[
                      t_i t_j(c_i-c_j)=0.
\]
Hence there is a single $c$ agreeing with each $c_i$ modulo $(t_i)$, by taking the coefficient of each proper monomial from an omitted index. Thus $s-d c=n x$ for an ordinary cocycle $x$ of $M$. Its inertia at all $q$ vanishes by the same evaluation, and elsewhere it satisfies the old conditions by local splitting or unramifiedness. Subtract the first Kummer of a single torsion point by the second assumption to put $x$ in $Y$. The third assumption then puts $s$ modulo torsion in $nS$.

Now write $S/{\rm tors}=P\oplus U_*$ into a free part and a sum of nonfree indecomposables. One has $nU_*=0$ since an element not killed by $n$ generates a free summand by injectivity of $R$ and its simple socle. If the form on $U_*$ is singular its radical contains a nonzero socle vector, orthogonal also to $\mathfrak m P$ by adjunction. It is orthogonal to all of $\ker n$ and must belong to $nP$, impossible.

Finally $nS$ identifies with $Y$ by the multiplication-by-$n$ embedding of the residual module. Indeed augmentation lands in $Y$ by the local calculation. For injectivity on $Y$, if $n x=d c$, evaluation on every $I_q$ forces $c$ in $nT'$ with $T'=M$, so $x$ is a coboundary. On a free complement the first form against its socle is the ordinary first form on $Y$, by adjunction to the integral embedding by $\prod_i(t_i-\lambda)$. Thus a one-dimensional radical on $Y$ gives radical dimension at most $2^r$ modulo torsion in the binary order, by Nakayama.

## 4. Augmentation surjectivity without a ternary marked class

Use the hypotheses of [e8-affine §§16–19](e8-affine.md) with the same old local separation (including $9\mid Q_q-1$), primitive sums for pairs in $\Phi$, pointwise orthogonalities (18.1), an independent geometric $S_3$ and the span and probes **for binary coefficients** in §18. Assume split virtual tests and the unbalanced switches available for the binary order. Here are details for the transverse middle differential. The mark need only be a first **binary** cocycle $z$ with the indicated properties. The continuing second lift in switches is a separate hypothesis.

Write $R_3=\mathbf F_3[t_1,\dots,t_r]/(t_i^3)$, $R_2=R$ and $p:R_3\to R_2$ the quotient. Use the variable $t_i=(\sigma_i-\sigma_i^{-1})/2$ upstairs. Downstairs $\sigma_i$ maps to $1+t_i$, and $\bar t_i=-t_i$ on both rings. Make the first virtual tests of §18.2 with field of references determined by $(f,z)$ on the binary module. The transgression proof there uses only $\mathfrak m/\mathfrak m^2$, which is unchanged. Thus the residual space after testing is $\Phi\oplus\bigoplus_i a_iT$. Lift the virtual summands to equivariant free summands over $R_3$. These tests have graph zero and only a signed residue subspace at augmentation is prescribed. Splitting under the sign is possible since two is invertible. Apply the free transverse presentation of §17.2 to this **unmarked** problem over $R_3$. At a ramified slot this uses the two-term module with map $\sigma_i-1$ and zero Frobenius. After tensoring with $R_2$ this gives exactly the *transverse* condition, not the actual first Kummer condition of §2. The cone computes the binary group by base change of the complexes, without requiring that cohomology be flat.

Choose the basis upstairs as in (18.3) by straightening $\Delta$ first. For the distinguished element choose **any lift in degree one** of a cycle for $z$ over $R_2$. It is a basis element by Nakayama. Its column $Cz_*$ vanishes modulo $\ker p$ only. Relations $C\Delta=0=\Delta^\dagger C$ hold upstairs and involve only the $T$ slots. Computations (18.4) and (18.5) work upstairs: they use the residual basis, cyclotomic splitting and primitive sums, independently of $Cz_*=0$. In particular (18.5) uses $\Delta$ through degree two on $T$.

Delete the distinguished row and column over $R_3$. Apply §19.2 to the submatrix. The $\Phi'$ block uses (18.4) and each block involving a $T$ slot only (18.4), (18.5) and the two relations with $\Delta$. Thus this is a sum of adjoint products of rows from $\mathfrak m_3\otimes(\Phi')^\vee+\Omega_3\otimes T^\vee$, $\Omega_3=\ker((t_1,\dots,t_r):R_3^r\to R_3)$. Under $p$ the generators $t_i^2 e_i$ vanish. The required row module becomes
\[
 \mathscr W_2=0\oplus(\mathfrak m_2\otimes(\Phi')^\vee)
       \oplus\left(\sum_{i<j}R_2(t_i e_j-t_j e_i)\otimes T^\vee\right).
\]
Since the deleted row and column reduce to zero, this factors the *whole* binary middle differential. We need the image of $\Omega_3$, not all of $\Omega_2$. The extra binary syzygies $t_i e_i$ are not supplied by split tests.

## 5. Realization of the rows

For further probes in the **unmarked** ternary presentation, let $\widetilde L$ be the degree-one map to Frobenius differences in (17.5). One has $\widetilde L\Delta=0$ before reduction, since boundaries have zero Frobenius at split probes. Thus $T$ components of rows lie in $\Omega_3\otimes T^\vee$. The reduced map $L$ kills the marked element since $z$ splits there. Inflations have zero residual readings. Therefore every row, including dummy slots, lies in $\mathscr W_2$.

The required generators modulo $\mathfrak m_2\mathscr W_2$ occur solely in degree one. They are independent by the first half of §19.1. If a linear combination of the higher cochains $u_{i,x}$ in (19.2) vanishes on the kernel of $(f,z)$ inside the residual and old-scalar split group, it factors there as $A f+D z$. Equivariance makes $D$ factor through $\mathfrak m_2/\mathfrak m_2^2$. The transgression lies in the span of $[a_i]\otimes[\eta]$ by the independent $S_3$ calculation. But our cochains give independent $[a_i]\otimes[\Phi']$ and $[a_i]\wedge[a_j]\otimes T$ with $i<j$. Thus all coefficients vanish. This computation requires no ternary marked field. Nakayama gives full row generation. Average in adjoint and sign, extend invertibly with dummy slots and apply (17.6) downstairs. There is no need to lift the last graph.

This supplies (16.4) subject to the binary switch hypotheses. The ring-valued adjoint uses the bar and cyclotomic sign as upstairs. Extraction of $[n]$ changes semilinear sign by $(-1)^r$ but does not change this calculation. See prime_values, conductor_three §§29,34 and e8-affine §§20–21 for the actual implementation. This treats a single chart, not the compatibility of several positive faces.
