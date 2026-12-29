> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# A special-fibre obstruction to the ninth-power determinant construction

Independent check, 28 December 2026. This concerns the attempted lifting of the determinant in [xu_tower_orbit.md, §§45–46](xu_tower_orbit.md). The argument detects an obstruction **on the special fibre** using only the diagonal and first off-diagonal of a prospective lift. The more general Euler obstruction in §§47–48 of that note was developed independently and also applies to determinant choices outside the special-fibre construction considered here.

## 1. Setting and conclusion

Use a good auxiliary place $p$ of residue characteristic greater than three, ramified in the cyclic cubic constant field $L/k$, with the nodal parameters all of residue degrees divisible by three. Write $\kappa$ for its finite residue field. Assume good reduction of the pencil, its covers and all the étale label descriptions away from the nodes, with the indicated full geometric monodromy. The cover of the parameter line by nonzero marked labels is $D$, the complement of the labels above nodes is $U\subset D_\kappa$, and $Y_0\to U$ is the smooth family of plane curves after this base change. All missing places on the base have degree divisible by three. Write $\pi$ for a uniformizer below, and take an eigen-uniformizer $\varpi$ upstairs, with $\varpi^3$ a unit times $\pi$. This is tame cyclic ramification, and the ground field contains the cube roots of unity.

Consider the two rank-three twisted bundles of [§45.3](xu_tower_orbit.md), the first with three split summands and zeroth summand trivial, the other from the cubic étale algebra of partners. A common line multiplier and a common threefold multiplier give honest descent on their Hom bundle. Allow also a common scalar pole divisor, absorbed by twisting the **target** by any line bundle $H$ on the unramified model. Suppose the prospective intertwiner is an integral morphism on the good locus, with determinant nonzero generically on the special fibre. The assertions below concern the determinant as a section, including its actual multiplicities after absorbing the pole divisor.

It is impossible to arrange both of the following.

1. The divisor of the determinant on $Y_0$ is a multiple of nine.
2. At every closed point of this divisor of residue degree prime to three the first $\pi$-correction is a unit. More intrinsically, the determinant has valuation one at an unramified lift of each such point, measured below $L$.

In particular reduction locally of the form $h^9+\pi c$ with $c$ a unit at the indicated points, including the proposed product form, cannot hold on this whole locus. The proposed valuation conclusion **would** follow from this congruence. A point of degree prime to three even after passing to $L_p$ has value group containing no $1/9$ in the normalization below $L_p$. The obstruction is to producing the congruence globally.

The integral bundle description used here is the one with the natural horizontal closures. To see why the projective gluing persists at the generic point of the special fibre, note that the anti function $m$ has valuation zero there. Its negating involution preserves that irreducible special fibre. Likewise all its entries after full label pullback have valuation zero. The functions of (80)–(82), after the allowed power-of-two scaling, therefore have zero vertical valuation at $p$. The divisor identities extend by closure on the smooth good model. The components omitted over nodal parameters are not needed. One may equivalently take existence of the integral projective identifications on that good model as a hypothesis. A rational intertwiner with arbitrary nonintegral presentation is covered by the different Euler argument in §§47–48 there.

## 2. The eigenline cover and the discrepancy

On reduction the generator of $L/k$ acts trivially on the base. The two descent operators become cyclic monomial operators with the same scalar cube, interpreted as maps into the same line twist. Choosing an eigenvalue gives a degree-three étale cyclic cover
$$
                              f:V\longrightarrow Y_0.
$$
In local frames this is the cubic equation for the common eigenvalue, with right side a unit. A change of frame scales the eigenvalue compatibly, so these equations glue. The three eigenspaces in each bundle are line bundles over this cover. For the first bundle the eigenline is trivial, by projection onto the zeroth summand. That projection is nowhere zero, since the three entries are cyclically permuted by isomorphisms. For the second bundle write $B_*$ for the eigenline.

The map reduced modulo $\varpi$ intertwines the operators, hence is diagonal on the eigenlines. It gives one section $h_0$ of
$$
                    \mathscr L=B_*^{-1}\otimes f^*H
$$
on $V$. The divisor of the determinant on $Y_0$ is $f_*\operatorname{div}(h_0)$. This is ordinary étale norm on the good locus and follows also by diagonalizing there. Let $\tau$ be the rotation on $V$ with the orientation chosen so that the first order off-diagonal moves a source label $v$ to $\tau v$.

Put $K=\kappa(D)$ and $E$ the generic Jacobian over $K$. Write $e$ for the marked nonzero point. The generic fibre of $V$ over $D$ is a geometrically integral genus-one curve. Over geometric constants the cubic eigenvalue cover is defined by a cube root of a trivialization of three times the nonzero line class $e$ or $-e$. Indeed the line multiplier in §45.3 has class $2\Delta$ with $\Delta=sA_1$, and the normalized summand $2A_1$ has class $e$. Thus the connected covering is the isogeny dual to the quotient by $\langle e\rangle$, up to choices of origins. Its Jacobian is $E'=E/\langle e\rangle$, its deck rotation is translation by a generator $q$ of the dual kernel, and the pullback on degree-zero Picard groups identifies with $E\to E'$.

Projection of $B_*$ onto any of its three geometric partner coordinates is an isomorphism on that eigenline. The partner classes are $-w-e-i e$, for a partner $w$. Consequently on the generic curve the class of $B_*^{-1}$ is a generator $Q=f^*w=\pm q$ of this kernel. In particular it has degree zero and norm zero as a Picard class. This conclusion is unaffected by changing the common scaling by a unit modulo three.

Two useful local facts follow already at **one** unramified label above a geometric nodal parameter. There $E$ has Tate type $I_1$, the marked $e$ is in $\mu_3$, and the inertia action on $E[3]$ is a nontrivial transvection. Thus $E[3](K)=\langle e\rangle$. The quotient $E'$ has type $I_3$ since its Tate parameter is the cube of the old one. The image of a partner point has nonidentity component in the cyclic group of order three. Therefore $Q$ is not divisible by three in $E'(K)$, even over the geometric base field with algebraically closed constants.

Let $A_0=\operatorname{div}(h_0)$. By condition 1 write $f_*A_0=9D_0$. Norm of the generic line bundle then gives $3H=9[D_0]$ on the generic Picard group. The difference $H-3[D_0]$ belongs to $\langle e\rangle$, hence dies after pullback. In particular
$$
       [\mathscr L]_{\rm gen}=Q+3 f^*[D_0]\quad\text{on the generic curve}.   \tag{1}
$$
The argument with divisor classes also works before choosing any origin on this curve.

## 3. The forced first off-diagonal

For every prime divisor $\Gamma$ on $V$ such that $\Gamma$ and $\tau\Gamma$ both occur with positive multiplicity in $A_0$, the coefficient of $\varpi$ from the first eigenline to the next defines a section
$$
                             h_1\in H^0(\Gamma,\mathscr L|_\Gamma).        \tag{2}
$$
The assertion is on this incidence locus. It does not require a global choice of first derivative of an arbitrary lift.

Here are local details. Work in a strictly henselian neighbourhood below the ramified field. Trivialize the common line multiplier. Its threefold scalar is an invariant unit, so we can extract a common invariant cube root étale locally and normalize both semilinear operators to have cube one. This normalization is common to source and target. Choose frames lifting eigenvectors modulo $\varpi$ and project them to eigenvectors using the three-character averaging operators. They are still bases. In these frames an invariant map has diagonal entries in the unramified ring, entries in the next cyclic direction divisible by $\varpi$ with unramified quotients, and opposite entries divisible by $\varpi^2$ with unramified quotients. This follows by decomposing the ramified coefficient ring as the sum of the three characters with bases $1,\varpi,\varpi^2$. A change of lifted frames changes the first off-diagonal modulo $\varpi^2$, after division by $\varpi$, by terms involving the two diagonal reductions at its ends, in addition to the ordinary change of reduced eigenline frames. Both diagonal reductions vanish on $\Gamma$. The resulting section thus belongs to the Hom of the reduced source line at $v$ and target line at $\tau v$, tensored by the scalar twist. Both target eigenlines before twisting are canonically trivial by the zeroth projection. This proves (2), including descent on the stated locus.

At a closed point of $\Gamma$ of degree prime to three its image has degree prime to three too. The first off-diagonal in (2) cannot vanish there. Indeed at an unramified lift of the image the two corresponding diagonal entries are divisible by $\pi$. In the determinant expansion the degree-one coefficient in $\pi$ can then come only from the triple of first off-diagonal entries, or from the transposition between the two vanishing diagonal positions times the remaining diagonal entry. Both terms contain the first off-diagonal from $v$ to $\tau v$. If all three diagonal entries vanish only the first possibility remains. This proves nonvanishing by condition 2. Thus on the normalization of any such $\Gamma$, a nonzero section (2) has zeros in degrees divisible by three. If the section vanishes identically, all the points there already have degrees divisible by three.

## 4. Incompatible intersection degrees

On each $\tau$-orbit of prime components of $A_0$ write, modulo three,
$$
                              A_0=(\tau-1)Z_0                           \tag{3}
$$
with $Z_0$ supported only on the $\Gamma$ of §3. Indeed an invariant component maps down with residue degree three at its generic point by étaleness, so its multiplicity is divisible by three by condition 1. For an orbit of three components the sum of their multiplicities is zero modulo three. If all occur, use the ordinary augmentation relation in a three-cycle. If just two occur, write their combination as a multiple of $\tau\Gamma-\Gamma$ for their unique adjacent pair in that order. If just one occurs it has multiplicity zero modulo three.

In the generic Picard group the difference in (3) is $\deg(Z_{0,\rm gen})q$ modulo three, since the deck transformation is translation by $q$. Equations (1) and (3) and the nondivisibility of $Q$ thus imply
$$
                       3\nmid\deg Z_{0,\rm gen}.
$$
The generic genus-one curve already has a divisor of degree a multiple of three, and in fact has one of degree a power of three in the setting needed here. To check the latter assertion, the plane hyperplane class on the original genus-one fibre has degree three, and pulls back along the cover to degree nine. Combining with $Z_{0,\rm gen}$ gives a divisor of degree one over $K$. Riemann–Roch gives a point. Consequently over $U$ the surface $V$ identifies with the corresponding elliptic surface of $E'$ by extending the section over the smooth proper family.

Use its minimal regular semistable compactification $\overline V$ over $D_\kappa$. Translation by $q$ extends over this model. Degrees of intersections of line bundles on $V$, calculated modulo three on $\overline V$, are independent of extensions. All boundary points have degree divisible by three. In particular (2) gives $\mathscr L\cdot\Gamma=0\bmod3$ for each of the components allowed in (3), by taking the divisor on the normalized closure. Hence
$$
    \mathscr L\cdot Z_0=0,\qquad
    \mathscr L^2=(\tau Z_0-Z_0)^2=-2\mathscr L\cdot Z_0=0\bmod3.          \tag{4}
$$

On the other hand let $O$ denote the chosen zero section. Equation (1) says that modulo three $\mathscr L$ differs from $\pm(\tau O-O)$ by a vertical class on $V$. All fibres on $U$ are smooth and integral, so this vertical class has square zero and pairs trivially with the degree-zero difference of the sections. The Hodge degree of $E'$ is eight. Indeed at the $24$ unramified labels over nodes we have $I_3$ as above, and at the $24$ ramified labels the old type is $I_3$ and the marked subgroup meets the nonidentity components, giving quotient type $I_1$ by Tate uniformization. The minimal discriminant degree is $24\cdot3+24=96$, twelve times the Hodge degree. Equivalently, the two separable isogenies identify the invariant differential lines up to units since their composite is multiplication by three. Each section therefore has square $-8$ by the relative tangent line. The distinct sections $O,\tau O$ are disjoint on $U$. Consequently
$$
                        \mathscr L^2\equiv -16\ne0\bmod3,              \tag{5}
$$
contradicting (4).

### Scope and a global cross-check

The local argument treats an integral presentation and a ninth divisor over the whole indicated good special locus, together with unit first correction there. It does not allow deleting additional vertical fibres of degree prime to three while retaining the same conclusion. The stronger global calculation in [xu_tower_orbit.md, §§47–48](xu_tower_orbit.md) addresses meromorphic poles and the contribution of those vertical fibres on a negative input.

An independent numerical check on the integral-presentation obstruction uses $\operatorname{ch}_2$ over $L$. On the smooth good locus the two nontrivial split summands have relative classes $\pm e$. On a resolution each can be given the component degrees of the difference of a nonzero torsion section and the old zero section, up to vertical corrections. Their squares modulo three are $-16$ each. On the full label cover the analogous square is $-48$, since its base degree is $24$. The pushforward for the partner bundle on this locus is finite étale, so Grothendieck–Riemann–Roch gives a degree difference of $-16$ modulo three for these two rank-three bundles. Equivalently one can directly use the signed reflexive extensions and integral Euler calculation of §47, which gives $8\equiv-16\bmod3$. The common determinant is pulled back from a degree-zero vertical class geometrically, so a scalar twist adds zero modulo three. The good-place orbit hypothesis makes all degrees of boundary points multiples of three even over $L$. If an integral map were an isomorphism off a locus all of whose closed points over $L$ had degree divisible by three, the Euler difference would vanish modulo three by localization and curve Riemann–Roch. For arbitrary poles of determinant order a multiple of three the cancellation by $(\det\mathscr V)^{-r/3}$ in §48 is essential. Mere support of a determinant **modulo** cubes does not support this simpler integral argument.

## 5. Check of the reduction in §§44–46

I checked the symbol calculations independently. They are compatible with the given sign conventions and no division by the nonsplit cubic degree occurs. The following checkpoints isolate where the hypotheses enter.

* In §44 use $H=h-1$, $X_s=s-1$. Modulo three one has $H^\dagger=-H$, $X_s^\dagger=X_s^2-X_s$ and $X_s^2=N$. Thus the alternating pairing of $\psi$ with $HX_s\psi$ is its pairing with $\tfrac12HN\psi$. The latter vanishes using $H\psi=X_s\phi-d$ and $N\psi=c$, with $c,d$ vertical. Expanding $N_t m$ gives $c+X_sd-Hd-HX_sd$, hence $(H-X_s)d=c+Hc$. These are identities in the coinvariants. For (78) the horizontal part of the residue contracts $H^\dagger H=3$. At a smooth fibre the vertical part instead contracts $h^\dagger(H^\dagger-H)\equiv-H^\dagger$. The latter gives the class of $-F_*$ on this fibre with weights from $V$, as claimed.
* In (83) the three coefficients before reduction are $4,8,-4$. The contribution of $\Sigma=\kappa+(s-1)v$ vanishes in coinvariants. Its quadratic part is $3\{v,sv\}$ there by alternation and $s^3=1$, and its linear parts vanish since $s\kappa=\kappa$. In the normalized triple the first coordinate of the norm of $a$ is $sm-h^2s^2m$ at the marked label. Adding $D_*=(h^2-s^2)m$ gives $sN_tm=0$, fixing the sign in $\operatorname{div}\kappa=-NP$.
* [Brylinski–Deligne §§7.5–7.6](https://www.math.ias.edu/files/deligne/del-bryl.pdf#page=56) identify the commutator on an arbitrary maximal torus with the invariant bilinear form, and [§§9.8–9.9](https://www.math.ias.edu/files/deligne/del-bryl.pdf#page=69) compare its reduction with the Kummer cup product also for nonsplit tori. Under Shapiro the contraction on the permutation module is the transfer of the diagonal products. The product of coordinate sums is the product of transfers. Hence (86) applies over the original field. Given this commutator, $\sigma(uv)=\widetilde u\sigma(v)\vartheta(\widetilde u)^{-1}$ gives the difference $2C(u,v)$ with the stated sign. In the threefold products the second correction only depends on the common determinant and the scalar $\kappa$. For the scalar $\kappa^2I$ the commutator with $Z$ contributes $2(2+2\cdot3)\{\det Z,\kappa\}$, and $16\equiv1$. The cubes of the rotation lifts defined over $k(D)$ vanish after extending constants by Tsen and the norm-residue theorem. This verifies (85), conditional on the balanced input. It does not show the symbol is zero.
* In §46 the key integral identity is $X_s^2-N=-3s$. A representative of $V_d$ has divisor $ND_d$. Therefore the divisor of $X_sg_b-(V_d)_b$ equals $-3s(D_d)_b$ on each geometric smooth fibre. One must make this calculation before reducing modulo cubes. It yields the unramified class $-T_b$, and consequently (88) by taking the difference of the third-divisor class under a lift of $s$ fixing $b$. Such a lift exists for an orbit of degree prime to three by linear disjointness with $L$. At the chosen place the local degree can also be chosen prime to three. The inertia character remains nonzero and the nonzero unramified marked label then gives a ramified class. This is incompatible with local Kummer descent on the good elliptic curve. The final degree argument uses the integral lift of $\operatorname{div}U_h$, whose degree modulo nine is $-3\deg z_0=-24$. Any ambiguity by three times a rational cycle has degree zero modulo nine on a negative input.

The direct Euler argument in §48 also supplies the implication in §46 without (85) when full geometric level monodromy is available. I find no extra vanishing criterion in the symbol comparison itself.

## 6. A second cubic field for the fixed obstruction

Let $F_0=k(B)$ with $\mu_3\subset k$, $C/F_0$ the generic plane, $E$ its Jacobian, $V=E[3]$, $\xi=[C]$, and
$$
               \varepsilon=\partial_{[3]}\xi\in H^2(F_0,V).
$$
Assume full geometric monodromy $\mathrm{SL}_2(3)$ on $V$. Write $\rho:G_{F_0}\to\mathrm{SL}_2(3)$ for the representation. Use the character
$$
       \theta:G_{F_0}\xrightarrow{\rho}\mathrm{SL}_2(3)
                         \longrightarrow \mathrm{SL}_2(3)/Q_8=\mathbf F_3
$$
normalized to send the transvection $w\mapsto w+e$ fixing $e$ to $1$, with $e_3(e,w)=\zeta$. This normalization is independent of the symplectic basis by conjugation. For a nonzero constant cubic character $\chi$ use the twist by $h^\chi$ as in [hecke-point.md](hecke-point.md). The convention for the sign in the mixed character below is that the action of $(s,h)$ on the partner coordinates is $b_i\mapsto s b_{i-1}$. In the opposite convention replace $\chi$ by $-\chi$.

**Mixed splitting.** A genuine twisted mark implies that $\varepsilon$ vanishes both over $L_\chi(B)$ and over the cyclic cubic field $R_\chi/F_0$ of character $\theta+\chi$. The latter is a nonconstant cubic extension ramifying at all twelve nodal parameters. Thus the generic plane class is divisible by three in the Weil–Châtelet group over each of these two fields. This is not an assertion that the class itself vanishes there.

The starting input from [twist_point_seed.md, §25](twist_point_seed.md) is the existence of $\beta_\chi\in H^1(F_0,\mathcal T_\chi)$ with $\partial_\lambda\beta_\chi=\varepsilon$, where $\lambda=h-1$ on the twisted signed-label torus with kernel $V$. Take $F=k(D)$, marking $e$. By [xu_tower_orbit.md, §45.1](xu_tower_orbit.md), over $F$ the torus is, up to powers of two,
$$
   T_\chi=\{(a,b):N a=N b\}/\mathbf G_m,\qquad
   a\in\operatorname{Res}_{F L_\chi/F}\mathbf G_m,\qquad
   b\in\operatorname{Res}_{M'_\chi/F}\mathbf G_m.
$$
The denominator is the simultaneous scalar. The Galois action on coordinates of the partner triple over a separable closure reads
$$
                   (g\cdot b)_i=g(b_{i-\theta(g)-\chi(g)}).
$$
Indeed $g(w_i)=w_{i+\theta(g)}$ before twisting. This identifies $M'_\chi=F R_\chi$. In particular this field is pulled back from $B$ and is not just a cubic field constructed after choosing the label. Both cubic algebras are fields here, by the full geometric action and the nonzero constant character.

Consider the scalar boundary of the class $\beta_\chi|_F$ in $\operatorname{Br}F$, obtained by lifting through the equal-norm product before quotienting. Projecting to the first or second factor shows that this boundary is split by **each** of $F L_\chi,M'_\chi$. The boundary is exactly the evaluation of $\varepsilon$ at $e$ under the Weil pairing, up to the common orientation and a unit at three. To see this directly, lift $\lambda:T_\chi\to T_\chi$ to the equal-norm product by
$$
              (a,b)\longmapsto ((a_{i+1}/a_i)_i,(b_{i-1}/b_i)_i).
$$
This is independent of the scalar, equivariant and of norms one. On $V$ its value is a simultaneous scalar whose first coordinate is $a_1/a_0$, the $e$ entry of the signed function. Thus it is precisely the kernel map given by evaluation against $e$. Naturality of the two boundaries proves the assertion. If the torus descriptions were first taken up to a two-isogeny, one clears denominators throughout and the evaluation changes by a unit at three.

Over $R_\chi$ the labelling algebra is $F R_\chi$ since the displayed cubic and the degree-eight field are disjoint. The vanishing of the evaluated obstruction there implies $\varepsilon|_{R_\chi}=0$. In detail, in the **untwisted** torus the torsion inclusion $V\to \mathcal T$ induces an injection on $H^2$ by Hilbert 90 on the signed-label summand and the exact sequence for $\lambda$. The next map from that summand to the full label Brauer group is injective at three by the anti-projector. The composite is the evaluation just used. The same argument works over $L_\chi(B)$.

For the geometric ramification, every nodal inertia acts by a transvection, hence nontrivially under $\theta$. The remaining inertia acts trivially. Riemann–Hurwitz gives genus ten for the smooth projective curve of $R_\chi$. In particular this new splitting cannot simply be specialized at a rational branch point on an input of index three. Such a branch parameter would already supply its nodal point. Over the degree-twenty-four label field the usual numerical torsion-section square is $-48$, divisible by three. The basic degree argument over that field alone therefore does not reproduce the untwisted obstruction.

## 7. The cup with the geometric character and a secondary obstruction

There is a limitation on inferring vanishing merely from the two cubic fields. Write $\theta$ as in §6, and regard $\mathbf F_3$ and $\mu_3$ as identified by the chosen $\zeta$. Then for **every** extension $K/F_0$,
$$
         \theta\cup H^1(K,V)=0\qquad\text{in }H^2(K,V).             \tag{2}
$$
In particular any class of the form $\chi\cup z$ for $z\in H^1(F_0,V)$ vanishes over *all* the fields with characters $\chi+a\theta$, $a\in\mathbf F_3$. Two splittings by themselves do not distinguish this phenomenon.

For a proof put $W=\mathcal T[3]$, i.e. the anti functions on the eight labels with values in $\mathbf F_3$. Let $\langle v,T\rangle$ denote the exponent in the Weil pairing $e_3(v,T)$. The maps
$$
       i(v)(T)=\langle v,T\rangle,\qquad
       \mu(f)=\sum_{\{\pm T\}} f(T)T
$$
give $0\to V\xrightarrow i W\xrightarrow\mu V\to0$ and $\lambda=i\mu$. Indeed at $e$ both $\lambda f$ and $i\mu f$ have value $-\sum_i f(w_i)$ by (80), and conjugation gives every other coordinate. Exactness follows either directly or by dimensions and $\mu i=0$.

The group $\mathrm{SL}_2(3)$ extension class of $W$ belongs to
$$
 H^1(\mathrm{SL}_2(3),\operatorname{End}V)
 =H^1(C_3,(\operatorname{End}V)^{Q_8})=\mathbf F_3\theta.
$$
Here $Q_8$ has order invertible at three, and its centralizer consists of scalars. For instance two anticommuting elements of order four generate the full matrix algebra on $V$. To identify the coefficient write the action in a linear splitting as $(u,v)\mapsto(gu+c\theta(g)gv,gv)$. For the generator $g$ fixing $e$ and sending $w$ to $w+e$, choose the lift of $w$ with value one at $w$ and zero at $e,w_1,w_2$. Applying $(g-1)^2$ gives $i(e)$ in $W$. In the linear splitting it gives $2c\,i(e)$ independently of the lift. Thus $c=-1$. The boundary on $H^1(K,V)$ is therefore $-\theta\cup(-)$. Its image maps to zero in $H^2(K,W)$, whereas the composite induced by $V\to W\to\mathcal T$ is injective on $H^2$ by untwisted Hilbert 90 as in §6. This proves (2).

For the twisted module $W_\chi=\mathcal T_\chi[3]$ the extension class becomes $\chi-\theta$ since $h=1+i\mu$ on $W$. The connecting map in the torus sequence therefore satisfies
$$
         \partial_\lambda i_{\chi,*} z=\chi\cup z .
$$
This uses the pullback of $\lambda:\mathcal T_\chi\to\mathcal T_\chi$ along $i_\chi:V\to\mathcal T_\chi$, namely $W_\chi$, since $\lambda^2=-3h$. Let $\beta_\chi$ be any lift of $\varepsilon$ as in §6. There is a well-defined secondary class
$$
   b_\chi=\lambda\beta_\chi\in H^1(F_0,\mathcal T_\chi)[\lambda],\qquad
   b_\chi=0\quad\Longleftrightarrow\quad
               \varepsilon\in\chi\cup H^1(F_0,V).                    \tag{3}
$$
Indeed $H^1(F_0,\mathcal T_\chi)$ localized at three is killed by three, since the untwisted group over $L_\chi(B)$ vanishes. Thus $\lambda^2$ kills it, and changing $\beta_\chi$ by the image of $\lambda$ has no effect on $b_\chi$. Exactness and the preceding boundary formula give the equivalence.

After restriction to $F=k(D)$ the class $b_\chi$ lies in the image of
$$
   F^\times/(N_{FL_\chi/F}(FL_\chi)^\times
                  N_{M'_\chi/F}(M'_\chi)^\times).
$$
Indeed $\lambda$ on $T_\chi$ lifts to the equal-norm product by the explicit ratio map in §6, and Hilbert 90 identifies the first cohomology of that product with this quotient via the ratio of norms. This records precisely one possible obstruction to deducing the cup expression from a genuine twist. Even vanishing of this secondary obstruction would not itself prove $\varepsilon=0$.
