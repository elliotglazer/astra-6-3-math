> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Global sections and the mark of the cubic fivefold

Research note, 26 December 2026. The input is an arbitrary smooth cubic surface $X/\mathbf Q$. All transfers below concern the full fivefold. No assumption on a prime value or a Tate–Shafarevich group enters. The result is an obstruction to several proposed constructions and a sufficient geometric certificate of solubility. It does not give a general negative stopping rule.

## 1. A point on the quotient and a genuine class

Use the geometric facts in paper/general.tex, section “The class of the Fano surface”. For $F=0$ defining $X$, take the Fano surface $S$ of $Y:F=z^3$, its principally polarized Albanese $(J,\Theta)$, and $T=\operatorname{Alb}^1(S)$. Write $\sigma$ for $z\mapsto\zeta z$ and

$$
 Q=T/\mu_3,\qquad M=J[1-\sigma],\qquad \mathcal E=T^{\mu_3},
 \qquad \eta=[\mathcal E]\in H^1(k,M).
$$

We may adjoin $\zeta$ and pass to any extension $k/\mathbf Q$ of degree coprime to three in which the construction is carried out. Restriction on $H^1(-,M)$ is injective for such extensions by corestriction. The module $M$ has dimension five over $\mathbf F_3$, the affine set $\mathcal E$ has $3^5$ points geometrically, and $\eta$ depends only on the lines. These statements hold for arbitrary arithmetic line group by the geometric monodromy argument in the cited section. In particular $M=H^\perp/3(H^\perp)^\vee$ with $H=-K_X$. The symmetric theta divisor is the image of the difference map on $S\times S$.

A point of $Q$ over a field $L$ is either the image of an $L$-rational fixed point or gives a $\mu_3$-torsor over $L$ and a point on the corresponding twist $T_t$. In both cases the map from $M$ into $J_t$ kills $\eta$ in cohomology, equivalently the marked first class is genuine. All these assertions also hold with $t$ inverted according to twist conventions. A point of $T_t$ identifies it with $J_t$. Pullback of the theta divisor to $S_t$ then gives a self-intersection of degree $5!/3!=20$ by the class of the Fano surface. A line in $Y_t$ intersects the branch hyperplane in a point on $X$, or is contained in it. Thus a zero-cycle on $Q$ of degree coprime to three suffices for $X(\mathbf Q)\ne\varnothing$ by [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/abs/2609.15930). This argument handles singular points of $Q$ directly.

Conversely, suppose $x\in X(\mathbf Q)$. In the projective line of tangent directions at $x$ choose a zero of the binary second fundamental form. This costs degree at most two, including the identically zero case. With a representative $v$ of the direction, polarization gives

$$
 F(a x+bv)=b^3 F(v).
$$

If $F(v)=0$ we have a line on $X$. Otherwise $(a x+bv,b)$ gives a line on $Y_{F(v)}$. In either case there is a point of $Q$ over a field of degree at most two. Consequently
$$
 X(\mathbf Q)\ne\varnothing
 \quad\Longleftrightarrow\quad
 Q\text{ has a closed point of degree at most two}
 \quad\Longleftrightarrow\quad
 3\nmid\operatorname{ind}(Q).
 \tag{1}
$$
The middle assertion bounds the field degree, with no bound on its discriminant or the twist. The reverse construction starts with a point, so (1) alone does not decide solubility.

## 2. Transfer through an auxiliary curve

Let $D/k$ be a smooth projective geometrically connected curve with a faithful order-three action, $C=D/\langle\sigma\rangle$, and let $f:D\to T$ be equivariant. Write $u=f_*:\operatorname{Jac}D\to J$ for the map on differences and $u^\dagger$ for its adjoint with the principal polarizations. Put

$$
 d=\deg_D(f-a)^*\mathcal O_J(\Theta)
$$

for any geometric $a\in T$. The degree is independent of the translation. Write $T_v$ for the pushout of the $\operatorname{Jac}D$-torsor $\operatorname{Pic}^1 D$ by an equivariant homomorphism $v:\operatorname{Jac}D\to J$. It is a $J$-torsor with compatible order-three action. Its fixed locus is an $M$-torsor since $1-\sigma$ is an isogeny on $J$. Write $\eta_v$ for that class. In particular $T_u=T$ equivariantly by the universal property of the Albanese torsor.

**Transfer assertion.** Under these hypotheses,
$$
             (v u^\dagger)_*\eta=d\,\eta_v
                \quad\text{in }H^1(k,M)
                \quad\text{for every such }v .
 \tag{2}
$$
Moreover there is an actual line bundle on $C$ of degree $d$. Thus, if $3\nmid d$, there is already a point on $X$ over $\mathbf Q$. If $3\mid d$, all transfers in (2) kill the mark, whether or not $X$ has a point.

**Proof of (2).** The difference map $D\times T\to J$ and the $k$-rational theta divisor give an equivariant affine map
$$
 T\longrightarrow\operatorname{Pic}^d D,\qquad a\longmapsto(f-a)^*\mathcal O_J(\Theta).
$$
Its linear part is $u^\dagger$. Indeed, with the convention $\phi_L(x)=t_x^*L\otimes L^{-1}$ it is $-f^*\phi_\Theta$. Under the canonical principal polarization of the Jacobian, pullback by the Abel map is minus the inverse polarization, so this is $u^\dagger$. Equivalently the entire argument works with $-f^*\phi_\Theta$ as the definition of the linear map. Compose with the natural affine map $\operatorname{Pic}^d D\to dT_v$ of linear part $v$. Here $dT_v$ is the $d$-fold torsor sum, also defined for degree zero. The map can be obtained by adding images of a divisor of degree $d$, with multiplicities, or by pushing out $\operatorname{Pic}^d D$ along $v$. Its fixed locus represents $d\eta_v$, as seen by taking $d$ times a geometric fixed origin of $T_v$. Restricting the composite to $\mathcal E$ now proves (2). There is no requirement that $\operatorname{Pic}^1 D$ itself have a geometric fixed point.

**Proof about the degree.** The morphism
$$
 p:T\longrightarrow J,\qquad a\longmapsto a-\sigma a
$$
is equivariant and sends every fixed point to zero. The line bundle of $\Theta$ admits the linearization of its invariant divisor, adjusted by a character to make the action at zero trivial. Thus $p^*\mathcal O_J(\Theta)$ descends to $Q$, since its stabilizers act trivially on the fibres. One can also descend just its pullback to $D$ along $D\to C$. Locally at a fixed point average a section nonzero there to produce a nonvanishing invariant generator. Off the fixed locus use ordinary finite étale descent. Geometrically the linear part of $p$ satisfies
$$
 (1-\sigma)^\dagger(1-\sigma)=(1-\sigma^2)(1-\sigma)=3 .
$$
The pullback on $D$ therefore has degree $3d$, and the descended line bundle on $C$ has degree $d$. A nonzero rational section over $k(C)$ gives a divisor of that degree over $k$. Its image on $Q$ suffices by (1). This is a divisor, with no Brauer obstruction to its realization.

The same proof allows $v$ with values in another abelian variety $B$ with order-three automorphism satisfying $1+\sigma+\sigma^2=0$. Replace the target $M$ in (2) by $B[1-\sigma]$, again killed by three. Composing with further equivariant homomorphisms cannot recover the mark when the right side is zero.

### Consequences for several auxiliary factors

* If $\eta\ne0$ and $\sum_i v_i u_i^\dagger$ acts nontrivially on $\eta$, then some $d_i$ is prime to three and the associated quotient curve already proves solubility. This includes a prime-to-three isogeny or a retraction up to a scalar prime to three. For maps over different fields one can first use the identity over each field and then corestrict. Sums of zero transfers remain zero.
* In particular $H_f=u u^\dagger$ sends $\eta$ to $d\eta$. Its trace on $M$ is $d$ modulo three. To see the latter equality, over $\mathbf C$ use a symplectic basis for $H_1(J,\mathbf Z)$. The degree of the pulled-back principal polarization is the sum of the symplectic pairings of the pulled-back dual basis pairs on $D$. This is half the trace of $u u^\dagger$ on $H_1(J,\mathbf Z)$ by the adjoint matrix formula. Modulo three the latter trace is twice the trace on $M$, using the two subquotients $M$ of $J[3]$ and commutation with $\sigma-\sigma^2$. Thus if $H_f$ acts by a scalar $m$ on $M$, (2) gives $m\eta=5m\eta$, and $\eta\ne0$ forces $m=0$ in $\mathbf F_3$.
* The same obstruction applies when auxiliary abelian varieties are reached through Jacobian correspondences that start with these adjoints. For a higher-dimensional smooth parameter space one can restrict to invariant complete-intersection curves or normalize the components of an invariant one-cycle. Within an orbit of three geometrically permuted components the total theta degree is divisible by three. On a stable component with trivial action the map to the finite fixed set is constant. On a stable component with faithful action the result above applies over its field of definition. Thus any invariant curve cycle of total theta degree prime to three already yields a component over a field of degree prime to three to which the certificate applies. A step dividing a cycle or a correspondence by three would require a separate integral argument.
* A curve of genus $g(C)\not\equiv1\bmod3$ mapping to $Q$ also proves solubility directly by pushing its canonical divisor. This criterion and the degree criterion are distinct. In particular a rational curve defined over $k$, or a genus-zero form of one, would suffice even when every transfer in (2) is zero.

## 3. A stronger obstruction to splitting a single auxiliary Jacobian

There is a complementary statement on endomorphisms, even on a soluble surface with $\eta\ne0$.

**Assertion.** If $\eta\ne0$, then $u v$ acts singularly on $M$ for every equivariant $v:J\to\operatorname{Jac}D$. Thus the map from this auxiliary Jacobian to the fivefold has no equivariant section up to a prime-to-three isogeny. This is a statement about the whole module. Equation (2) concerns the particular class.

### An order-three element

First the arithmetic line group contains an element of order three with no fixed point on $\mathcal E$. Here are details to avoid assuming that a general affine action without a common fixed point has this property.

In the blowup marking, the affine set is the degree-one part of $(\operatorname{Pic}\bar X/3)/\langle H\rangle$. Indeed projection off $H$ realizes this as the degree-one fibre of $\Lambda/3\Lambda\to\Lambda/H^\perp$, where $\Lambda=(H^\perp)^\vee$. Write representatives as
$$
 (t,x,y),\quad x,y\in\mathbf F_3^3,\quad s_x+s_y=1,\qquad
 s_x=\sum x_i,\quad s_y=\sum y_i ,
$$
with $t$ the coefficient of the plane class and $x,y$ the coefficients of the two triples of exceptional curves. Quotient by simultaneous constant addition to $x,y$. Use rotations $a=(123), b=(456)$, and $c$ the product of reflections in $h-e_1-e_2-e_3$ followed by $h-e_4-e_5-e_6$. These generate a group $A$ of order $27$ acting independently on three mutually orthogonal real root planes of type $A_2$. Modulo three,
$$
 c(t,x,y)=\big(t-s_x+s_y,\ x-(t+s_x)\mathbf1,\ y-(2t+s_x+s_y)\mathbf1\big).
$$
In $A$ the nonidentity elements with an affine fixed point are exactly those supported on one axis. If $a$ occurs in a product fixing a point, the cyclic difference in $x$ must be constant, so $s_x=0$. Likewise $b$ forces $s_y=0$. If $c$ occurs, equality of the first coordinate forces $s_x=s_y=2$. These exclude every product on two or three axes. Each single rotation fixes points by the same formulas, taking $t=1$, $s_x=s_y=2$ for $c$.

Take a Sylow three-subgroup $P$ of $W(E_6)$ containing $A$. Its order is $81$, hence it normalizes $A$. The conjugation permutes the three axes by their fixed-point property. The action on axes is transitive. Otherwise a three-group fixes each axis and acts trivially on each cyclic factor, hence centralizes $A$. A centralizer preserves the three real rotation planes individually. On each plane its three-part has order at most three, since the preserved rank-two root lattice precludes a rotation of order nine and odd finite subgroups of the orthogonal plane are cyclic. This would bound $|P|$ by $27$.

Conjugate a Sylow three-subgroup $P'$ of the arithmetic group into $P$. It has no affine fixed point by restriction and corestriction. If $P'\cap A$ contains a vector on at least two axes we are done. Otherwise it is trivial or lies on one axis, since it is a subspace. The latter nontrivial case forces $P'\subset A$ by transitivity of the action of $P/A$, leaving a group fixing an affine point. In the trivial case $P'$ injects into $P/A$, so is cyclic of order three and its generator has the required property. This proves the assertion about the line group. It remains applicable after adjoining $\zeta$ and any extension of degree prime to three.

### Branch-point computation

Fix such an element and lift it to $\gamma\in G_k$. In a geometric affine origin $o\in\mathcal E$ its action is $x\mapsto (1+A_0)x+c_0$. The notation $A_0$ here denotes the nilpotent linear map on $M$. We have $A_0^3=0$ and $A_0^2 c_0=0$. Crucially
$$
                 \operatorname{rank}A_0\le2 .
 \tag{3}
$$
Indeed the linear part $g=1+A_0$ is orthogonal for the nondegenerate five-dimensional intersection form. The skew-adjoint $g-g^{-1}$ has even rank and the same rank as $A_0$ since $1+g^{-1}$ is invertible. A nilpotent with cube zero in dimension five has rank at most three. This proves (3).

For $v:J\to\operatorname{Jac}D$ put $w=v^\dagger$, and let $f':D\to T_w$ be the equivariant Albanese map pushed out along $w$. Take geometric fixed origins $o,o'$ on $T,T_w$. For a geometric fixed point $p$ of $D$ put
$$
 x_p=f(p)-o,\qquad y_p=f'(p)-o',\qquad
 \sigma|_{T_pD}=\zeta^{\epsilon_p},\quad \epsilon_p\in\{1,-1\}.
$$
Then up to a common sign the matrix of $uv$ on $M$ factors through the tensor
$$
                     Z=\sum_{p\in D^\sigma}\epsilon_p^{-1}\, x_p\otimes y_p .
 \tag{4}
$$
For completeness take $m\in M$ and $N=\phi_\Theta(m)\in\operatorname{Pic}^0(J)$. Rigidify its order-three linearization at zero. The weights of $N$ on $M$ form an additive function $b_m$, because addition pulls a rigidified algebraically trivial line bundle back to the exterior product, and the rigidified isomorphism is equivariant by uniqueness. The weights also vary additively with $m$. The class $v(m)$ is up to sign the pullback of $N$ by $f'-o'$. Choose an invariant rational section of the linearized pullback on $D_{\bar k}$, possible by Hilbert 90 on the function field. At $p$ its order modulo three is $\epsilon_p^{-1}b_m(y_p)$ by the action on a uniformizer. The divisor has degree zero. Every free orbit contributes zero under $u$, by $1+\sigma+\sigma^2=0$ on $J$ and the fixed origin. The fixed points give (4), contracted against $b_m$ on the second coordinate. In particular if $D$ has no fixed points the resulting endomorphism vanishes on $M$.

On $T_w^\sigma$ the chosen $\gamma$ acts as $y\mapsto(1+A_0)y+c'$ for some $c'$. Its cube is translation by $A_0^2 c'$. If this vector is nonzero, the paired coordinates $(x_p,y_p)$ have orbits of length nine. On each triple of terms three steps apart, $x_p$ is constant and the second coordinates sum to zero. Thus $Z=0$. Otherwise the paired coordinates have orbits of length three, because the first coordinate has no fixed point. Multiplicities and $\epsilon_p$ are constant along these orbits. The sum of the second coordinates of a triple is $A_0^2 y+A_0 c'$.

Take $\ell\in M^\vee$ annihilating $A_0 M+\langle c_0\rangle$. These $\ell$ form a space of dimension at least two by (3). On every triple $\ell(x_p)$ is constant, so
$$
 (\ell\otimes1)Z\in A_0^2 M+\langle A_0 c'\rangle .
$$
The latter space has dimension at most one. If $A_0^2=0$ this is direct. Otherwise $c'\in\ker A_0^2$ and $\dim A_0(\ker A_0^2)=\operatorname{rank}A_0-\operatorname{rank}A_0^2\le1$, containing both terms. Thus some nonzero $\ell$ kills (4). This proves singularity.

The same calculation handles a sum of tensors when the second targets have the same affine class, by taking compatible origins. Singularity of each summand alone would not imply singularity of an unrestricted sum. For transfer of the mark the unrestricted sum in §2 is the relevant stronger statement in the insoluble case.

## 4. Several parameters and rational subvarieties

A genuine marked section with freely varying parameters has a stringent ramification condition. Suppose $t\in k(z_1,\ldots,z_n)^\times$ and there is a point of $T_t$ over that function field. Over $s^3=t$ it gives an equivariant rational map to $T$ up to the inversion convention. If $P$ is an irreducible polynomial with $\operatorname{ord}_P t$ nonzero modulo three, the extension at this valuation is totally ramified of degree three. Properness extends the map over the valuation ring. The residue point is fixed by inertia and therefore belongs to $\mathcal E(k(P))$, with $k(P)$ the residue field at the divisor. The same argument applies to divisors on a regular compactification.

Let $k_P$ be the algebraic closure of $k$ in $k(P)$. Since $\mathcal E$ is finite étale, $\eta|_{k_P}=0$. Thus every such $P$ is up to a scalar the norm of an absolutely irreducible polynomial over a constant extension splitting the affine mark. Indeed normalize a geometric factor to have a chosen leading coefficient one. Its conjugates are exactly the geometric factors of $P$, and the field of definition of the factor is $k_P$ up to embedding. In particular, when $\eta\ne0$ every ramified factor has geometric orbit size divisible by three. This conclusion requires the **affine** mark to split. Merely splitting selected linear factors of $M$ is insufficient. It concerns a rational section, and places no corresponding condition on polynomials whose specializations are tested arithmetically one at a time.

For a nonconstant rational map $\mathbf P^n\dashrightarrow Q$ over $k$, restriction to a general $k$-line gives a nonconstant map from $\mathbf P^1$ into $Q$. The generic fibre of $T\to Q$ there yields a geometrically connected cyclic cover $D\to\mathbf P^1$. If it were geometrically split, the lifted map from a projective line into an abelian torsor would be constant. After normalization the map $D\to T$ is regular. Ramification occurs only above the fixed-point images. When $\eta\ne0$, the number of geometric branch points of each inertia type is divisible by three by the residue-field argument. With total branch count $r$, Riemann–Hurwitz gives $g(D)=r-2\equiv1\bmod3$. These covers are subject to §§2–3 regardless of the number of original parameters.

A twisted rational subvariety with a known zero-cycle of degree prime to three would settle the positive case by (1). A form of a projective space does not automatically have such a cycle. The same warning applies to a higher-genus curve with a rational Picard point when lifting its class to an actual divisor has a Brauer obstruction.

## 5. The generic obstruction to a uniform algebraic construction

There is a separate obstruction that does not invoke the residual module. Let $B=\mathbf P^{19}$ be the space of cubic forms up to scale and $K=\mathbf Q(B)$. The generic smooth cubic surface has index exactly three. Indeed its universal incidence variety $\mathcal X$ is a projective bundle over $\mathbf P^3$, since vanishing at a point is one linear condition on the form. Every zero-cycle on the generic fibre spreads by taking closures to a codimension-two cycle on $\mathcal X$. By the projective bundle formula the codimension-two Chow group is generated by
$$
 h^2,\qquad hH_B,\qquad H_B^2 ,
$$
where $h$ is the hyperplane of $\mathbf P^3$ and $H_B$ comes from $B$ and is the relative hyperplane for the projective bundle. On the generic fibre only $h^2$ remains, of degree three. That degree is attained.

The obstruction persists after independent transcendental parameters by the same proof over their rational function field, and after any subsequent finite extension of degree coprime to three by pushforward of zero-cycles. The theta intersection argument of §1 transfers any prime-to-three point on the generic quotient to such a zero-cycle on the cubic, already a contradiction before descent to a rational point. Consequently no uniform construction over that generic field, even with those extra parameters and extensions, can furnish any of the following.

* A genuine marked section on one common twist of the full fivefold.
* A curve mapping to the quotient with an actual divisor of degree coprime to three, including a genus-zero curve or a curve of genus different from one modulo three.
* An auxiliary abelian construction yielding a transfer in §2 that preserves a nonzero mark.

This is an obstruction to a single algebraic construction at the generic point. Arithmetic choices that depend on the individual rational coefficients need not produce such a construction. The generic calculation supplies no negative answer for an individual input.

## 6. What is missing for termination

One can decide the finite test $\eta=0$ from the line action, and this case is positive by §1. For $\eta\ne0$ the transfer formulas exclude replacing the integral compatibility on the fivefold by a prime-to-three Jacobian splitting. They do not exclude a point obtained by an arithmetic choice of a twist or a curve carrying an independently constructed divisor. In particular, singularity of an auxiliary map in §3 is not an insolubility certificate for the surface.

Even a local-global criterion for zero-cycles on generalized Kummer varieties must be checked for effectivity here. In [Balestrieri et al., §§6–7](https://arxiv.org/pdf/2605.08972), the refined obstruction uses local lifts over finite extensions and twists of the cover, and the sufficiency argument uses finiteness of the relevant Tate–Shafarevich groups. In the present setting one can adjoin $\zeta$ to put the automorphism over the base. The union over twists still has no supplied effective cutoff for detecting emptiness. The degree-two bound in (1) does not bound those twist parameters.

For an arbitrary smooth cubic surface over $\mathbf Q$ the remaining problem is to produce a field- and twist-compatible marked point by arithmetic means when the negative tests do not apply, or to supply a terminating negative test in all remaining cases. The constructions above establish neither assertion.
