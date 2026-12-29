# Signed Selmer conditions and the two isogenies

Reviewed SHA-256 **9db67b13a45891d593caaad6cb92d6932e1777f474334833770f4eee99a31e7a**.

**Scope and verdict.** I checked §§10.1–10.3, including the use of (27), (29) and the scalar action of §9.5, and tested the dimension formulas on the changes of §§11.2–11.3. I found no counterexample or required mathematical correction in this part. The two sign reversals in §10.3 occur at different steps. The quotient in the second row of (33) reverses one sign and the evaluation at tame inertia reverses another.

This conclusion takes the construction of the covers, their local starting points, the image (29), and the availability of the prescribed primes and scalars as inputs. I have not verified those existence proofs, the special reduction in §10.4, the finiteness or Cassels–Tate inputs in §11.4, or the rest of the decision procedure.

## Isogenies, marks and the actual translations

Put $i=\pi^*$ and $n=\pi_*$. On geometric divisor classes $ni=3$, $in=1+\rho+\rho^2$ and $\lambda^2=in-3$. A nonzero element killed by $i$ would have order three. Its cyclic étale cover would have a section after pullback to $Y$, since a trivialization can be rescaled over the algebraic closure to respect the cube. This would give a degree-one morphism from $Y$ to the étale cover, impossible by ramification. The adjunction between $n$ and $i$ under the Jacobian polarizations now gives connected kernel $B$ and $A=B^\vee$. Explicitly, $n$ is onto on three-torsion by the adjunction. If $x\in\ker n$, divide it by three and correct the third by three-torsion to have norm zero. Then $x\in\lambda J$. This also shows connectedness directly.

For the inclusion $j$ of $B$ and the quotient $\alpha$ to $A$, under this identification one has $\alpha=j^\vee\theta_J$ and $\lambda=j\varphi\alpha$. The deck automorphism is adjoint to its inverse, so $\psi=\alpha j$ is symmetric and $\varphi^\vee=-\varphi$. On the moving varieties $\lambda^2=-3$. Since $\lambda=\rho(1-\rho)$, its kernel equals the deck invariants. The modules in both rows of (33) are therefore unchanged by any of the scalar twists. This does not require the twisted abelian varieties to be isomorphic over $k$.

For (32), a principal divisor comparing a branch combination to a pullback is deck invariant. Its function transforms by a character. Uniform tangent weights give a single residue modulo three for the orders at all the ramification points. Conversely the tautological root gives $\sum P_i\sim i(L|_D)$, killing the diagonal after correcting degree. The resulting injection from $M_s$ has the correct order since
$$
\deg\varphi=3^{\dim B-2g(D)}=3^{s-2}.
$$
The argument over the line gives $M_d$. The identifications have the literal permutation action because they use the points themselves.

Use left cocycles $z(gh)=z(g)+g z(h)$ and boundaries $g y-y$. The class $P_1-iq_1$ has norm $p$. Its difference cocycle takes values in $B$ and becomes $\eta_Y$ in $A$. Thus local norm classes put the mark in the $\varphi$-Kummer condition. For $C$ the same assertion uses $P_1$ directly. Both marks have sign plus **in cohomology**. Transport by a lift $s_0$ of $c$ changes the displayed representative by the coboundary of $[s_0P_1-P_1]$. No lift fixing the first label is necessary. For an isogeny sent to its negative the boundary itself reverses signs, as one sees by taking $-s_0y$ for a lift of the transported target point.

For an integral degree-zero representative $a$ define $w(a)=\sum a_iP_i-i(\sum a_iq_i)$. It has norm zero and is deck fixed. Changes by $3(e_i-e_j)$ vanish. The representative $\mathbf 1-se_j$ also gives zero because both terms are $i(L|_D-(s/3)Q_j)$. With the indexing of (29),
$$
g w(a)-w(ga)=-i\sum_r(ga)_r b_r(g).
$$
If $F$ is lower arithmetic Frobenius, $G=F^2$ and $Fa=\sigma a$ in $T$ for $\sigma=\pm1$, this gives, identifying $U$ with its pullback,
$$
D_G(a)=-\left[(1+\sigma F)\sum_r a_r b_r(F)\right]\in U_G.
$$
Indeed the second summand of $b(F^2)=b(F)+F b(F)$ includes permutation of the indices. Moving that permutation onto $a$ gives $F^{-1}a=\sigma a$ up to constants, which disappear since the translations sum to zero. The leading minus is immaterial for rank. The factor two on the matching eigenspace is essential.

## Pairings and local conditions

Write the values in $\mu_3$ additively via a primitive root. For an isogeny $f:P\to Q$ here take $h$ with $hf=fh=[3]$ on the respective varieties. One convention for its kernel pairing is
$$
e_f(x,y)=e_{3,P}(x,z),\qquad h^\vee z=y.
$$
A preimage $z$ is killed by three, and the ambiguity $f^\vee Q^\vee[3]$ pairs trivially with $x$. The alternating form associated to the Poincaré bundle on $P\times P^\vee$ gives $e_{3,P^\vee}(z,x)=-e_{3,P}(x,z)$. Writing $x=h x'$ and using naturality gives $e_{f^\vee}(y,x)=-e_f(x,y)$. Also $e_{-f}=-e_f$. This yields the alternating coefficient pairing for $\psi$ and symmetric ones for $\varphi$ and $\lambda$ on $J(C)$. This proof uses [Milne, Abelian Varieties, Lemmas 16.1–16.2](https://www.jmilne.org/math/xnotes/AVs.pdf#page=29) and [Proposition 16.6](https://www.jmilne.org/math/xnotes/AVs.pdf#page=32). The neighboring Lemma 16.7 as displayed appears to lack an inverse in the second factor, since the displayed product would violate alternation. The proof here and the argument in SL-04 avoid that display.

For $\lambda_B=\varphi\psi$ its dual is $-\lambda_A$. The formula above gives
$$
e_{\lambda_B}(x,t)=e_\varphi(\psi x,t),\qquad
e_{\lambda_B}(u,y)=e_\psi(u,\varphi^\vee y)
$$
for $x\in W$, $y\in W'$, $u\in U$, $t\in T$. Thus $T$ annihilates $U$ exactly. Transport over $K$ negates root-of-unity values outside $G_k$. For the anti-equivariant maps the additional sign from replacing $f$ by $-f$ cancels that negation. In particular $W'$ is the ordinary dual of $W$ over $K$, while $\varphi$ identifies $W'/T$ with $U\otimes\epsilon$. For $\psi$ the cyclotomic multiplier survives.

Local Kummer images of dual isogenies are exact annihilators, including at places over three. This follows directly from [Česnavičius, Proposition B.1](https://www.math.uni-bonn.de/people/kestutis/selmer-growth.pdf#page=17). Dualizing these maps gives the same local subspaces, since negating a boundary preserves its image. Interchanging degree-one cup factors contributes a minus. The local form on $H^1(U)$ is symmetric and $c$ preserves it. The forms on $H^1(V)$ and $H^1(T)$ are alternating and $c$ negates them by invariance of the local invariant under transport. At split primes this concerns the sum over the two places. Thus each sign on $U$ is separately nondegenerate, while the two signs pair perfectly with one another on the branch modules.

## Good places, ramification and signed dimensions

Outside the fixed finite exceptions, including all primes over three, the division fibres of integral points on the good models are finite étale. Unit twists become trivial over unramified extensions and retain good reduction. The Kummer condition lies in the unramified space and equals it by self-annihilation and the unramified duality theorem. [Milne, Arithmetic Duality Theorems, I.2.6](https://www.jmilne.org/math/Books/ADTnot.pdf#page=38) The point bound is uniform since the genera stay fixed. The connected norm kernel over the residue field gives surjectivity by Lang and smooth lifting. A local point can then be translated to degree one and norm $p$.

At a newly ramified prime, inertia acts on the original three-power torsion by a deck generator. Thus the new rational three-primary points on $B,A,J(C)$ are $W^G,(W')^G,V^G$ respectively, now writing $G$ for upper Frobenius. The unit part of the scalar cannot change this calculation. The local quotient by rational three-primary torsion is uniquely three-divisible, by the finite index open pro-residue-characteristic subgroup and the finite quotient. The isogeny and its complementary factor of $[3]$ are therefore invertible on these quotients, so the rational torsion suffices.

For $\psi y=x\in(W')^G$ we have $\lambda_B y=\varphi x\in U$, whence $3y=0$. On tame inertia the boundary is $\pm\varphi x$ because $\rho-1=-\rho^{-1}\lambda_B$ and the result is deck fixed. The image is $\ker E_G$. Vanishing occurs exactly for $x\in T^G$, with lifts in $W$ giving $\operatorname{im}D_G$ at Frobenius. For $\varphi y=x\in W^G$ one has $\lambda_Ay=\psi x$, so the inertia image is $\ker D_G$ and the unramified intersection is $\operatorname{im}E_G$. For $C$ the inertia image is all $V^G$ and the intersection is zero. At a fixed upper label the branch point survives every twist. A fixed third gives the desired norm class directly. If $U^G=0$, then $U_G=0$ and the unramified Kummer obstruction to a local third is automatically zero.

At an inert prime put $G=F^2$. On both $M^G$ and $M_G$, the sign-$\sigma$ dimension equals $\dim\ker(F-\sigma)$ by coprimality of $F-1,F+1$ as polynomial factors and rank-nullity. This remains true for nontrivial Jordan blocks. The multiplier-minus form on $U$ gives equal dimensions $d_*$ in the two signs. Write $e'_\sigma$ for the rank of $E_G$ on the ordinary sign-$\sigma$ part of $U^G$. Ordinary duality between $W,W'$ gives
$$
d_*+t_\sigma-e_\sigma
=\dim(W^G)_\sigma
=\dim((W')^G)_\sigma
=t_\sigma+d_*-e'_{-\sigma}.
$$
The last subscript uses the twisted quotient. Hence $e'_{-\sigma}=e_\sigma$, and $\operatorname{im}E_G$ has sign-$\sigma$ dimension $e_\sigma$.

The value of an unramified class at $G$ in coinvariants has the sign of its class. The inertia value has the opposite sign because $F$ conjugates cubic tame inertia by the residue cardinality, which is $-1$ modulo three. Combining both calculations gives the following dimensions for each sign.

| Module | Old Kummer | Intersection | New Kummer |
| --- | --- | --- | --- |
| $U$ | $d_*$ | $e_\sigma$ | $d_*$ |
| $T$ | $t_\sigma$ | $e_\sigma$ | $e_\sigma+t_{-\sigma}-e_{-\sigma}$ |
| $V$ | $v_\sigma$ | $0$ | $v_{-\sigma}$ |

This proves (34). The phrase “total local dimension” following (34) means the Kummer subspace. The ambient sign on $H^1(U)$ has dimension $2d_*$.

## Global comparison and the switches

For $M=V,T$, the lower Cartier dual equals $M\otimes\epsilon$. Restriction identifies the two lower problems with the upper signs because the relative degree is two. The upper sum of local pairings on restrictions is twice the lower pairing, also at split places. The induced lower conditions are exact annihilators. For an independent verification of the change in (35) one can work entirely over $k$.

Fix a finite $c$-stable set containing the archimedean places, those over three, all module ramification and all exceptional and changing places. Write $H$ for the sum of local degree-one cohomology, $R$ for the localization image of cohomology unramified outside the set, and $D$ for the sum of local Kummer conditions. Poitou–Tate gives $R=R^\perp$ under the upper self-duality. [Milne, Arithmetic Duality Theorems, I.4.10(b)](https://www.jmilne.org/math/Books/ADTnot.pdf#page=64) Also $D=D^\perp$. For either branch module,
$$
R^-\cap D^-=\operatorname{Ann}(R^++D^+).
$$
Consequently
$$
\dim(R^+\cap D^+)-\dim(R^-\cap D^-)
=\dim R^++\dim D^+-\dim H^+.
$$
The strict kernel and $R,H$ stay fixed for the comparison. Hence only the change of $\dim D^+$ enters the global signed difference. The table gives $v_--v_+$ and $t_--t_++e_+-e_-$, precisely (35), with no factor of two.

For the relaxed image $P$ at changing places, write $H=H_1\oplus H_2$ and keep $D_2$ on the second summand. A vector $(x,0)$ annihilates $R\cap(H_1\oplus D_2)$ exactly when it lies in $R+(0\oplus D_2)$. This is equivalent to $x\in P$. Thus $P=P^\perp$, also separately on each $U$ sign. With common intersection $I$ the reduced image $((P\cap I^\perp)+I)/I$ is self-annihilating by the same operation. Intersecting with either reduced condition subtracts the same $\dim(P\cap I)$ from the unreduced intersection dimension. In residual dimension two the old reading must be nonzero **modulo** $I$. Then the reduced image is the old line and the transverse switch removes one dimension.

In §11.2 the alternating vector on the even cycle contracts with the two opposite translations to twice a minus eigenvector. For the other switch one can take $a=e_2-e_1$ and put opposite plus translations at label 2 and on the long cycle. In both cases the matching eigenvector survives in coinvariants by the chosen semisimplicity at $\pm1$. The first fixed translation stays zero. Thus $e_-=1$ removes the plus $U$ reading and $e_+=1$ removes the minus reading. The relevant $I$ is zero in either case, and the entire $T$ condition is unchanged.

In §11.3 each listed lower permutation has a cycle of length prime to three. A constant displacement must vanish on that cycle, including the length-two case. Augmentation and quotient by the diagonal give $o+h-2$ plus dimensions. Adjusting by a constant makes a minus representative genuinely alternating on the even cycles, giving $h$ dimensions. This reproduces both tables. Finally at a split pair the two readings $(a,ca)$ and $(b,-cb)$ with $a,b$ nonzero in the first old line span the whole old condition. It has half the local dimension and hence equals the relaxed image. Transversality at both places removes precisely one dimension in each sign. Neither this argument nor the inert changes require a choice of angular unit.
