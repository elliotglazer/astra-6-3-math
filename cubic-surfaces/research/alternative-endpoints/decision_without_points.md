> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3779–3900*

## 80. Cancelling the common first obstruction on a totally ramified tower

There is a different consequence of the recurrence when the new supports are **not** deep. It applies to the strict tower inputs of [xu_reciprocity.md, §63](../antecedents/xu_reciprocity.md), considered here as hypotheses. This construction eliminates the common first obstruction without having to start with a prescribed regular class. The remaining obstruction is local.

### 80.1. Strict hypotheses and notation

Use a single high cyclic character. All ramified primes are good, residual split, totally ramified with scalar-trivial Frobenius chosen and with $F_A-1=\lambda B_q$ for a matrix invertible over $O$. Use the same notation $B_q$ for its reduction. The controls are split, and the higher primitive factors used have degrees at least three. Keep $K$ and combine both signs when computing over $K$. Suppose the whole common primitive first space is
$$
                   S_{\rm pure}=W\oplus aT_* ,
$$
where the classes in $W$ are old first classes literally zero at all the supports. The second summand is the torsion. Use both the old first pairing $C_f$ on $W$ and the higher primitive first pairing $C_a$ on $W$. Suppose both are nondegenerate modulo exactly $\langle\eta\rangle$ and the higher primitive primary groups are killed by their uniformizers. These are hypotheses on the same first space. Select one orientation with the same sign of $G_i(1)/\lambda\bmod\lambda$ for all subsequent factors. The polynomial products and degrees are as in §79, so $d_i<e_i$ at each step and $P_i(1)$ has valuation $h+i$ with $h\ge1$.

Start with an integral Kummer point $X_0$ on the first product $P_0$ and require it locally zero in the completed groups at all scalar supports. Use the polynomial lifts and notation (150), with $u=x-1$. For a point $X$ on a product $P$ call the relative obstruction of its old evaluation against $W$ the row $q_X$. It is computed by the cochain of the differential divided by $P$ at one, with the local comparisons of §78. Normalize $P\bmod\lambda=u^{\deg P}$ exactly. This normalization avoids any ambiguity from a unit in the comparison with the residual obstruction. The row is unchanged by the integral inclusion to a larger product that multiplies the cocycle by the new complementary factor and divides the differential by the larger product. The split local comparisons respect that inclusion as well.

### 80.2. The shift preserves zero local points

One can carry out (149) with $X_i$ locally zero at all the supports and
$$
                            b_i\in W .
$$
To prove this, suppose $X_i$ is locally zero and consider $u\mathcal X_i$ modulo $\lambda$ through degree $d_i$ inclusive. It is closed since its differential is divisible by $uP_i$. It is primitive Selmer through $d_i+1$. Indeed at the supports the entire polynomial $\mathcal X_i(F_q)$ is divisible by $\lambda$, as $X_i$ is the coboundary of an integral primitive. The primitive local Kummer condition through $d_i+1\le e_i$ holds at total inertia. To check the last statement when $d_i+1=e_i$, the representative just constructed has inertia divisible by $u$, so the primitive can be taken integral and its Frobenius is divisible by $u^{e_i}$. For general residues at length $e_i$ the last Frobenius coefficient need not vanish. At smaller lengths zero Frobenius suffices for arbitrary inertia. At controls and unramified places use the previous comparisons. Thus the projection through $d_i$ is genuine and one can glue as in §79.

The new primitive point has first class zero, so its local completed points at the supports are zero, by total inertia. Both its Frobenius polynomial and that of $X_i$ are therefore divisible by $\lambda$. On the new branch $G_i$, division by $P_i$ costs exactly $d_i$ uniformizer powers while $\lambda$ has valuation $e_i>d_i$. Thus $\mathcal D_i(F_q)$ has zero augmentation modulo $\lambda$ and $b_i$ is in the pure first space. Its component in $aT_*$ can be removed by actual torsion on the glued variety, preserving the old projection. Explicitly for a residual invariant $v\in T_*$ lift to a Tate vector and use the torsion parameter
$$
                       P_i u^{e_i-1}\widetilde v/\lambda
                           \quad\bmod\text{the lattice}.
$$
It is invariant since the numerator modulo $\lambda$ is the top socle with invariant coefficient. Its projection on the previous product is literally zero. The cocycle of its coboundary, divided by $P_i$ and read at the augmentation modulo $\lambda$, is a fixed nonzero multiple of $a v$. Indeed the old linear correction is multiplied by $u^{e_i-1}$ and the scalar difference begins with $u a$. Use $u^{e_i}/\lambda$ on the primitive ring, whose residue is a unit. Hence after adjustment $b_i\in W$. These arguments can be made over $K$ before taking signs.

Now the inertia evaluation of $X_{i+1}$ at one is $P_i(1)\mathcal D_i(I_q)(1)$, zero modulo $P_{i+1}(1)$ since $b_i$ has zero inertia. This proves local vanishing of the whole completed point: the local inertia generator acts by $x$, so the inertia value lies in $u$ times the integral lattice. Subtract the coboundary of its quotient by $u$. Multiplication by $u$ on the lattice is injective as none of the factors has root one. The remaining unramified cocycle is zero since the inertia invariants in the lattice vanish. This completes the induction.

### 80.3. A polynomial cancellation

On $W$ the formulas (151) apply to these points as well. At the supports one does **not** need that $\mathcal D_i(F_q)$ vanishes through all the higher coefficients, because the test is zero there. All other local comparisons are as in (151). Let $q_i=q_{X_i}$ and $c=G_i(1)/\lambda\bmod\lambda$, independent of $i$. On the quotient $W'=W/\langle\eta\rangle$ we obtain
$$
                q_{i+1}=D q_i,\qquad
          D=-c^{-1} C_f C_a^{-1}\quad\text{on }(W')^\vee.         \tag{152}
$$
Both pairings are viewed as maps into the dual, with the sign convention of (151). The rows annihilate $\eta$, already by the shift and the first equation of (151). The operator $D$ is invertible. Let $m(X)=\sum_{i=0}^n m_i X^i$ annihilate $D$ with $m_0=1$; for instance use the characteristic polynomial divided by its constant term, and use $m=1$ for the zero space. With arbitrary integral lifts of the coefficients, set
$$
           X^*=\sum_{i=0}^n \widetilde m_i(P_n/P_i) X_i
                              \quad\text{on }P_n .                \tag{153}
$$
Then $X^*$ is an integral Kummer point with zero local points at the support and $q_{X^*}|_W=0$ by the inclusion rule and (152). Its old evaluation is divisible by $\lambda^n$ as a cochain. In fact
$$
 X^*(1)=\left(\prod_{k<n}G_k(1)\right)\!
       \left(X_0(1)+
          P_0(1)\sum_{i=1}^n
             \widetilde m_i\mathcal D_{i-1}(1)/G_{i-1}(1)\right)  \tag{154}
$$
in the quotient modulo $P_n(1)$. If $h\ge2$ and $X_0(1)$ starts with $\eta$, division by the exterior factor retains that first class. If $h=1$ the new first class can be altered by the sum and no such assertion is automatic.

The full $X^*\bmod\lambda$ through $d_n$ is locally primitive Kummer on a next higher branch since the integral point is locally zero. Its obstruction to one further digit on $W$ is exactly $q_{X^*}$ by the cochain comparison. The other tests are torsion and have zero obstruction. Poitou–Tate and the primitive primary bound now give an integral point on the larger product $P_nG_n$ projecting to $X^*$ **without** the shift $u$. The resulting evaluation still admits the division by the exterior factor of (154), through old precision $h+1$. The new point is not asserted locally zero at the supports. Losing one old digit there could undo the gain. The next section describes this issue explicitly.

## 81. Exact local recurrence on the strict tower

Keep the hypotheses of §80. Use a consistent choice of a total inertia generator acting by $x$ at each prime in the support $Q$. Write $\mathscr A=\bigoplus_{q\in Q}M$, with the sum pairing denoted by brackets in the chosen local orientations, and $B=\operatorname{diag}(B_q)$. Work over $K$ with all the primes included in these conventions. The following calculation describes which kernels obstruct using (153) to correct an arbitrary local remainder.

### 81.1. Two readings of a local point

For a point $X$ on a product $P$ put $p=P(1)$ and $d=\deg P$. Define the defect in $\mathscr A$ by
$$
                r_X(q)=\lambda X(I_q)(1)/p \pmod{\lambda}.        \tag{155}
$$
This is defined because the inertia value at one modulo $p$ is killed by $\lambda$. In fact on the rational Tate lattice write the local Kummer cocycle as $X(I)=u a$, $X(F)=(F_A-1)a$. Such a primitive exists since the local primary completion is finite at these good primes. Invertibility of the first matrix gives $\lambda a$ integral, proving the assertion. Changing a polynomial representative alters (155) only by a multiple of $\lambda$. A coboundary makes no change, and inclusion by any complementary factor preserves (155) literally.

For the Frobenius reading in the integral polynomial basis one has
$$
                     X(F_q)\bmod\lambda=-u^{d-1} B_q r_X(q).
                                                                    \tag{156}
$$
Indeed write the inertia polynomial as $r_0+u H$, take $a=H+r_0/u$ and use $1/u=-(P-p)/(up)$ on the quotient. This gives (156) immediately. Vanishing of (155) is equivalent to a zero local completed point by the last argument of §80.2.

### 81.2. The local linear map

Write $\mathscr U$ for the full old residual first space with unrestricted conditions at $Q$ and the stated conditions elsewhere. Use $F,I:\mathscr U\to\mathscr A$ for the two residual readings. The image is Lagrangian under
$$
                   [F b,I b']-[I b,F b']
$$
by Poitou–Tate and the self-dual conditions away from $Q$. Let $\mathscr T$ be the diagonal $T_*$ and $\mathscr S_0=\ker I$ the old first Selmer space. Then $I(\ker F)=\mathscr T$ by the strict tower hypothesis. Consequently
$$
            F(\mathscr U)=\mathscr T^\perp,\qquad
            L:F(\mathscr U)\longrightarrow\mathscr A/\mathscr T,
                        \qquad L(F b)=I b\bmod\mathscr T
$$
is well-defined, symmetric, with kernel $F(\mathscr S_0)$ and image $F(\mathscr S_0)^\perp/\mathscr T$. In the first statement the equality follows by taking the annihilator of the Frobenius projection in the Lagrangian. Old torsion Kummers give $B\mathscr T\subset F(\mathscr S_0)$. In particular there is a nonsingular symmetric form $[r,B r']$ on
$$
     \mathscr D=(B\mathscr T)^\perp/\mathscr T,\qquad
                     D_{\rm loc}=c^{-1}L B:\mathscr D\to\mathscr D .
$$
The map is self-adjoint for this form, and
$$
 \ker D_{\rm loc}=B^{-1}F(\mathscr S_0)/\mathscr T,\qquad
 \operatorname{im}D_{\rm loc}=F(\mathscr S_0)^\perp/\mathscr T .   \tag{157}
$$

### 81.3. Effect of a single shift

Even when $X_i$ is not locally zero, the shift (149) is possible. Indeed $u X_i$ modulo $\lambda$ through $d_i$ is locally primitive Kummer by (156), since the Frobenius is then zero. Its global lift through $d_i+1$ by the polynomial $u\mathcal X_i$ is already closed. The only possibly exceptional places are in $Q$. Tests in $W$ are zero there and use the same coefficientwise Kummer or unramified lifts elsewhere, so their obstruction vanishes. The remaining tests are genuine torsion and have zero obstruction. Poitou–Tate supplies a Selmer lift and the primitive primary bound gives genuineness through $d_i$.

For the $b_i$ of (150) one now has
$$
                 F b_i=B r_{X_i},\qquad
                 I b_i=c r_{X_{i+1}}.                            \tag{158}
$$
Indeed the upper branch has first class zero and hence is locally zero, so on that branch the Frobenius polynomial of $X_{i+1}$ is divisible by $\lambda$. Dividing $(Y(G_i)-u\mathcal X_i)/P_i$ on the primitive factor, where $Y(G_i)$ means the projected cocycle there, and using (156) gives the first assertion with positive sign. The second follows by evaluating (150) at one. The cocycle $b_i$ is in $\mathscr U$ by the coefficientwise lift at controls. Thus every $r_{X_i}$ belongs to $(B\mathscr T)^\perp$, and
$$
                  [r_{X_{i+1}}]=D_{\rm loc}[r_{X_i}].            \tag{159}
$$
Brackets in (159) mean classes in $\mathscr D$. In every shift the actual diagonal ambiguity can be chosen arbitrarily by the torsion correction of §80.2.

It follows that a polynomial combination as in (153) with constant coefficient one can cancel the local defect exactly when its class lies in the stable image of $D_{\rm loc}$, with a minor convention on diagonal torsion. Indeed the available defect classes are precisely $m(D_{\rm loc})[r_X]$ by (155) and (159). A polynomial with nonzero constant term can kill a vector precisely when its primary component for the eigenvalue zero vanishes. On success use the torsion correction on an integral point on the last product to cancel the remaining diagonal. The correction can be taken directly from the invariant socle $u^{d_n-1}T_*/\lambda$ on this product just as in §80.2. It may change the old evaluated class by a last torsion term, so if retaining a specific old representative this change must be recorded. In particular a defect in the stable image can first be removed and the cancellation of §80.3 then applied to the resulting locally zero point.

### 81.4. Why the zero eigenspace matters

Suppose the starting locally zero point has been corrected by (153), and an unshifted next integral point $X'$ projecting to $X^*$ has been obtained. The old evaluation of $X'$ lifts that of $X^*$ by a single degree. Its extra local error at $Q$ has inertia given up to the common unit by $r_{X'}$ in (155). Therefore for every old first Selmer class $y$ the obstruction of the old evaluation of $X^*$ to lifting one more degree is, up to the common unit,
$$
                             [r_{X'},F y].                        \tag{160}
$$
Indeed the evaluated new cochain is a global cocycle and its local restrictions away from $Q$ are Kummer. At $Q$ subtract local lifts of the previous coboundaries. The target first tests are unramified there, so only the inertia part of the last coefficient enters the local pairing. This is (160). If the evaluation has a common scalar factor as in (154), use the same comparison after cancellation, since the new cocycle is still divisible by that factor and the normalized inertia reading is unchanged.

By (157), vanishing of all these old tests is necessary for $[r_{X'}]$ even to belong to the first image of $D_{\rm loc}$. A genuine terminal pairing therefore prevents any polynomial correction of the above kind with nonzero constant. This is a local obstruction separate from the common $W$ row, on which (152) always permits cancellation. No argument that the obstruction in (160) vanishes in general has been obtained.
