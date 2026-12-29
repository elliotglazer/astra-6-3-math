> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Exact comparison of the intrinsic pairing at deep glue

Calculation, 21 December 2026. This uses the hypotheses and the **pointed** convention of deep-glue.md, and the intrinsic isogeny pairing of prym-quotient.md §4. In particular the old local maps are identified by actual twist isomorphisms. The remaining primes where the twist multiplier has nonzero valuation modulo three are neutral, with \(F\) and its dual acyclic. We assume \(\chi=1\) at the neutral primes and the connecting isomorphism there as in [jet-neutral.md](jet-neutral.md) §1. All groups are taken 3-primarily, or completed at three as appropriate.

Use indices \(j=i+1\bmod2\) and the maps and notation of deep-glue.md. Write \(W'_j=Q_j[\lambda_j]\). The comparison assumes the residual *maps* on this module fixed as well, automatic for scalar cubic twists, since the scalar is the identity on the uniformizer kernel. Use \(\mathrm d\) for Galois differentials, so it is distinct from the maps \(d_i\). In particular the subgroup \(D'_j[\lambda_j]\) of \(W'_j\) is fixed.

For \(x\in J_{g_i}\) and \(y\in J_{f_i}\) the result under these identifications is
\[
 \rho_i^{\rm new}(x,y)-\rho_i^{\rm old}(x,y)
  = c_i\sum_q z_q\, B\bigl(\partial_q^{-1}x(\operatorname{Fr}_q),y(\operatorname{Fr}_q)\bigr).
\]
Here \(z_q\) is the multiplier valuation modulo three, \(B\) is the branch pairing, and \(c_i\ne0\) only reflects choices of conventions including signs. The nontrivial point is the absence of further terms from \(A[N]\) even on the old-by-old matrix. No growth step or compatible choice of global \(A[N]\) lifts is assumed.

## 1. An explicit global lift

Write \(H_i=K_i[g_i a_i]=T_i\oplus I_i A_i[N]\). Use the finite-module composition
\[
 0\to V_j^\star\longrightarrow E'_j=D'_j[\lambda_{C_j} b_j]
             \xrightarrow{\,f_j^0\,} H_i\to0 .
\]
Here \(f_j^0=d_j|_{D'_j}\), \(V_j^\star=\ker(s_j|_{U_j})\) is dual to \(V_i=U_i/J_iF_i\) and we identify \(I_i A_i[N]\) with \(A_i[N]\). As in deep-glue.md §3 one has
\[
 E'_j=\{(z,u)\in A_j[N\lambda_j]\oplus W'_j:Nz=-s_j u\}/
                 \{(w,-J_jw): w\in F_j\}.
\]
Indeed \((z,u)\) represents \(J_j z+u\) in \(D'_j\) and maps to \((d_j u,\lambda_j z)\) in \(H_i\). Conversely divide the \(A_i[N]\) coordinate by \(\lambda_j\) and subtract its image under \(J_j\). The remainder is killed by \(j_i d_j\), hence belongs to \(W'_j\).

Choose the lift \(X\) of \(x\) in the \(g_i a_i\)-Selmer in the special form of deep-glue.md §2,
\[
        X=(x,z_s+\partial_N M_x),\qquad z_s\in Z^1(k,A_i[m]).
\]
Here \(m=3^{c+2}\), \(m^2\mid N\), and the localizations of the image of \(z_s\) in \(H^1(k_v,A_i)\) are fixed at old places and zero elsewhere. The point \(M_x\) in the completed \(A_i(k)\) corresponds under the common data. Also choose \(M_y\) in the completed \(A_j(k)\) with \(\pi_i y=-\partial_{\lambda_i}M_y\) as in deep-glue.md §3. Use actual division cocycles with prescribed residual representatives, reducing sufficiently precise representatives of completed points throughout. Write
\[
 z_0=\partial_{N\lambda_j}M_x,\qquad
 \lambda_j z_0=\partial_N M_x,\quad Nz_0=\partial_{\lambda_j} M_x.
\]
The cocycles \(Nz_0,x,y\) are identical in the two twists. Take a common global cochain \(u\) in \(W'_j\) with
\[
                 d_j u=x,\qquad s_j u=-Nz_0.
\]
This is possible since \(W'_j\to T_i\) is onto, with kernel \(U_j\), and \(s_j|_{U_j}:U_j\to F_j\) is onto by duality with the injection \(J_i:F_i\to U_i\). Lift \(z_s\) to a cochain \(h\) in \(A_j[m\lambda_j]\) by \(\lambda_j h=z_s\). In particular \(Nh=0\). A lift of \(X\) is now
\[
           L=(z_0+h,u),\qquad \mathrm d L=\mathrm d u+J_j\mathrm d h .
\]
Here \(\mathrm d u\) lies in \(V_j^\star\), and \(\mathrm d h\) lies in \(F_j\).

## 2. A common primitive and a variable primitive

By functoriality the pairing on \(V_j^\star\times V_i\) restricts on \(J_j F_j\) to
\[
                B(J_j w,y)= e_{\lambda_j}(w,\pi_i y)
\]
up to the dual-isogeny sign. This follows by restricting the pairing of \(d_j\) along \(J_j\), using \(d_jJ_j=I_i\lambda_j\). Here \(e_{\lambda_j}\) pairs \(F_j\) with \(F_i\), identifying the dual map with \(-\lambda_i\). Let \(E=e_{m\lambda_j}\) be the corresponding pairing between \(A_j[m\lambda_j]\) and \(A_i[m\lambda_i]\), with the same convention. It restricts on \(F_j\) by multiplying the other argument by \(m\).

Take \(Y=-\partial_{m\lambda_i}M_y\) so \(mY=\pi_i y\), absorbing any dual sign in the definition of \(E\). In additive notation for roots of unity a primitive of \(B(\mathrm d L\cup y)\) is
\[
                       p+E(h\cup Y),\qquad
            \mathrm d p=B(\mathrm d u\cup y).
\]
Choose \(p\) once and for all, with values in \(\mu_3\), using 3-cohomological dimension two. The second term can use higher roots of unity. These are cochains in \(\bar k^\times\), as allowed in the [Morgan–Smith composition pairing](https://arxiv.org/pdf/2103.08530).

For each place take any local Kummer cocycle \(L_v\) lifting the actual cocycle \(X_v\), adjusting by a coboundary if needed. The sum of the local invariants of
\[
             B((L-L_v)\cup y)-p-E(h\cup Y)                    \tag{*}
\]
is the desired pairing up to convention. The first term uses the kernel \(V_j^\star\). A useful exact cancellation is that replacing \(h\) by \(h+w\) for **any local cochain** \(w\) in \(F_j\) leaves (*) unchanged with \(L_v\) fixed. Thus, solely in comparing the local expressions, we may choose convenient local lifts \(h\) of \(z_s\).

## 3. Old places

Fix an old place and use the identified local varieties. Write \(\Delta\) for new minus old. As the two small cocycles represent the same local image in \(H^1(A_i)\), there is a geometric \(D\in A_i(\bar k_v)\) with
\[
       \Delta z_s=\mathrm d D,\qquad mD\in A_i(k_v).
\]
Divide \(D\) by \(\lambda_j\), writing \(\lambda_j\widetilde D=D\). By §2 we may assume \(\Delta h=\mathrm d\widetilde D\), an ordinary \(m\lambda_j\)-Kummer. Moreover \(J_j\mathrm d\widetilde D\) is an admissible local Kummer in \(E'_j\). Indeed
\[
  s_j J_j\widetilde D=N\widetilde D=-(N/(3m))\,\lambda_i(mD)
          \in 3^c A_j(k_v)\subseteq s_j Q_j(k_v)
\]
in the 3-completion. Subtract a rational lift from \(J_j\widetilde D\) to make it a geometric point of \(D'_j\) with the same differential. The displayed inclusion can equivalently be taken before completion since the quotient is killed by \(N\) on the 3-primary part, and we discard the prime-to-three part.

Similarly \(\Delta z_0\) is the \(N\)-Kummer of the difference of the chosen local \(\lambda_j\)-divisions of \(M_x\). By the pointed hypothesis this difference is in \(m A_j(k_v)\), hence in \(s_j Q_j(k_v)\) 3-primarily. Thus \(J_j\Delta z_0\) is again an admissible local Kummer. Consequently we may take
\[
                 \Delta L_v=J_j(\Delta z_0+\Delta h).
\]
This transports the first term of (*) unchanged, and \(p\) already agrees.

For the last term in (*), \(\Delta Y\) is an \(A_i[m]\)-valued **coboundary in that module**. In fact the two pointed \(\lambda_i\)-divisions of \(M_y\) differ by \(m\) times a local rational point, so their chosen \(m\)-divisions differ by a rational point plus \(m\)-torsion. Write \(\Delta Y=\mathrm d Z\) with \(Z\in A_i[m]\). Then \(E(h\cup\mathrm d Z)\) is a coboundary because \(E(\mathrm d h\cup Z)=0\), by the restriction formula in §2. The remaining term \(E(\Delta h\cup Y)\) has invariant zero because both arguments are ordinary local Kummers for dual isogenies. Thus all old local invariants are unchanged.

## 4. Neutral and other places

At a new neutral place acyclicity implies vanishing of \(H^0,H^1\) for all the finite modules \(A[m],A[N\lambda],\ldots\) used here, by their filtrations by \(F\) in the two grades. Thus \(z_s=\mathrm d D\) with \(D\in A_i[m]\). Choose \(h=\mathrm d\widetilde D\) locally as before, now with \(\widetilde D\in A_j[m\lambda_j]\). Then \(E(h\cup Y)\) is a coboundary and \(J_j h\) is a coboundary in \(E'_j\).

Write \(z_0=\mathrm d H\) with \(H\in A_j[N\lambda_j]\). The point \(NH\in F_j\) is the unique point with differential \(Nz_0\), so is the same in the two twists. Choose the same \(U\in U_j\) with \(s_j U=NH\) in both. Then \(J_j H-U\) is in \(E'_j\), and
\[
             L=\mathrm d(J_j H-U+J_j\widetilde D)+(u+\mathrm d U).
\]

The first differential is an actual \(E'_j\)-coboundary. The second summand is the same in both twists, belongs to \(D'_j[\lambda_j]\), and maps to \(x\) in \(T_i\). Transport the first differential into \(L_v\) and use a \(\lambda_j\)-Kummer in \(D'_j[\lambda_j]\) lifting \(x_v\) for the rest. Such lifts exist by the connecting isomorphism. Namely
\[
                M=\partial_q^{-1}x(\operatorname{Fr}_q)\in U^{{\rm Fr}_q}
\]
is rational under the local grade identification, belongs to \(\ker s\) because \(F^{{\rm Fr}_q}=0\), and its polarization Kummer gives \(x_v\). This is the same connecting map on \(K_i[\lambda_i]\) and \(P_i[\lambda_i]\) at this prime by acyclicity. Its \(\lambda_j\)-Kummer therefore works. On a \(\lambda_j\)-division of \(M\) the new scalar inertia gives a fixed nonzero unit times \(z_q M\), while the old lift is unramified. Adjustments to match the actual \(T_i\) cocycle use coboundaries in \(D'_j[\lambda_j]\), hence add no inertia. Pairing against the unramified \(y\) gives exactly the term stated above, by the tame local cup formula in [jet-neutral.md](jet-neutral.md) §1.

At every other good prime choose unramified cochains throughout apart from the same common \(p\). This is possible since the small cocycles are locally Kummer there and the torsion modules unramified, so every representative has trivial inertia. Cochain lifts may initially be taken by sections of finite sets and hence factor locally through the unramified quotient when their arguments do. The difference of the local expressions (*) then factors through that quotient and has zero invariant by unramified cohomological dimension one. This concludes the comparison.

The calculation only removes the potentially unknown old-by-old term of prym-enlarge.md §7 under the deep-glue hypotheses. Realizing the arithmetic twists, proving the antiduality conventions for any different geometric model, and supplying sufficient independent evaluations to vary the matrices are separate issues.



## 5. Exact precision at the pointed divisions

Assume the weaker common-data condition of deep-glue.md §5. Namely, for each corresponding Mordell–Weil point choose a pointed \(\lambda\)-division whose Galois cocycle is the common residual representative, and assume the changes of these divisions belong to \(sQ(k_v)\) at the old places. Then §§1–4 above still apply with exactly one possible extra term. If \(D_{y,v}\) denotes the pointed division of \(M_y\), the correction up to sign is
\[
       \sum_{v\in\Sigma}\langle\beta_{x,v},\Delta D_{y,v}\rangle_{A_i,v},
\]
where \(\beta_{x,v}\) is the image of \(z_s\) in \(H^1(k_v,A_i)\). Indeed the two changes of lift in §3 still give local Kummers there. The only remaining term is \(E(h\cup\Delta Y)\) with \(\Delta Y\) represented by the ordinary \(m\)-Kummer of \(-\Delta D_{y,v}\) in \(A_i[m]\). Restricting \(E\) to this module on the right side turns the first argument into \(\lambda_j h=z_s\), giving exactly the local Tate expression.

Every \(\beta_{x,v}\) is in \(G^Q_{i,v}\), because the \(g_i a_i\)-Kummer vanishes in \(H^1(K_i)\) and applying \(j_i\) kills the \(T_i\) part. Its coset modulo \(G^P_{i,v}\) depends only on \(x_v\) and vanishes when \(x_v\) is an ordinary \(j_i\)-Kummer. The correction therefore uses only
\[
     G^Q_{i,v}/G^P_{i,v}
            \quad\text{paired with}\quad s_iQ_i(k_v)/r_iP_i(k_v).
\]
In particular it vanishes if all changes of the pointed divisions can be made in \(rP\), or if one can use that precision on just the points \(M_y\) required by \(-\pi_i y\).

Here is an additional useful check at the split pure-permutation \(\Gamma_2\) marking of vertex-bad-prime.md, vertex-bridge.md §7 and prym-affine.md. One has, in the notation \(F=\langle i\rangle\oplus\mathcal R\) of neighbor-skew.md,
\[
               rP(k_v)\subseteq\langle i\rangle,\qquad D\,rP(k_v)=0,
\]
where \(D\) is the simultaneous internal rotation difference. The first inclusion is on the pro-3 part of the local group, which identifies with the Frobenius-fixed \(\lambda\)-torsion on \(A\) since inertia is a primitive cubic scalar. It also follows by duality from the exact local excess calculation in prym-affine.md.

For a direct proof, reduce over the tame good-reduction extension and denote the split special cyclic cubic cover by \(\pi:C\to D_{\rm base}\). Use \(\delta\) for the inertia rotation, \(\sigma\) for the deck generator. All \(\delta\)-fixed points on \(C\) lie over \(\Gamma_2\), with one \(\sigma\)-orbit above each such downstairs point. There is also a fixed point downstairs over \(\Gamma_3\) without any \(\delta\)-fixed lift. Every \(\delta\)-invariant line-bundle class on the geometric special \(C\) has a \(\delta\)-invariant divisor representative. Indeed it has a linearization by rescaling, and Hilbert 90 at the generic point supplies an invariant meromorphic section. Take such a representative for a specialization of a \(P\)-point. Its norm divisor downstairs is principal and invariant. The generating function thus transforms by a character of \(\delta\). Its multiplicity at the displayed \(\Gamma_3\) point is a multiple of three since all orbits above that point have size three. The inertia action on the tangent at that fixed point is primitive, so the character is trivial. Hence the sum of the multiplicities above **each** \(\Gamma_2\) point is a multiple of three.

Translate the specialization of the incidence map \(C\to A\) to send one \(\delta\)-fixed point to zero. It intertwines \(\delta\) and a primitive CM scalar by equivariance up to translation, so free \(\delta\)-orbits sum to zero and fixed points have values killed by \(\lambda\). Within one triple of fixed points the values differ by elements of the scalar line \(\langle i\rangle\): the three line evaluations give the three flexes, while the root differences vanish and their divisions are unchanged by the deck generator, as in prym-affine.md. Alternatively the differences are independent of the triple since the map intertwines \(\sigma\) with a CM scalar up to a constant, and the scalar is trivial on \(\lambda\)-torsion. The multiplicity statement now gives the inclusion. Specialization on prime-to-residue-characteristic torsion is injective. Finally \(D\) kills \(i\) by its lattice formula.

Consequently when the needed residual global Kummers are spanned by \(\theta\) and its integral image \(D\theta\) in the corresponding grades, the following precision suffices at this prime. Use the actual projected pointed condition for \(\theta\), so its division changes by an element of \(rP\). This holds if the pointed local representatives are projections of actual \(P\)-divisions with **the same** differential \(\tau_v\) on \(W\). The difference of those divisions before projection is then rational. For \(D\theta\) take the corresponding \(D\)-image of the division. Its change is zero. Residual coboundaries changing the chosen common representatives can be handled by the same torsion points in both twists. Away from this prime, the original \(m\)-precision on \(\theta\) is of course inherited by the \(D\)-image.
