> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Governing fields and local adjustments in the ordered abelian case

22 December 2026. Research note for the pure plane configuration of [§102](aone.tex). All references such as `aone:four` are TeX labels in the working compilation. This note does not assume the mixed row $(h,g\beta)$ exists.

## Scope

These five conditional reductions concern the configuration with a single residual additive direction. Compare C14’s alternative (earlier note `scalar-audit.md`) and C15’s positive-index construction (earlier note `positive.md`). The [rank-one example](alderliefste-mixed-example.md) explains why a two-dimensional radical requires more.

1. The fourth-letter test for $\beta$ comes from a Brauer class on the tangent-direction variety. A Brauer–Manin family pays it for its original tangent data. The local data subsequently used for the comparison must keep this sum unchanged.
2. Once the first spaces and the pure two-letter trials of §102 exist, a preliminary change of twist can set both the lower $\beta$ test and the fourth-letter $\gamma$ test. It preserves the fourth-letter $\beta$ test and the two third-letter tests. Do this **before** creating the private pair.
3. At a tame place the $\beta$ third-letter contribution can be made zero under the local hypotheses below, with the choice of the local value of $y$ made **before** choosing the global $y$. The same argument applies to $\gamma$ wherever $\gamma$ is locally proportional to $\beta$.
4. Under the extra independence and finite tests of §5, two new split primes replace the third scalar generator by one with vanishing third cost. The first spaces have the required dimensions and generators after replacement.
5. At the original places above three, §6 narrows the $\beta$ third cost under the signed diagonal hypotheses to one combination of branch depth, coefficient and sign field. Each local adjustment there can preserve the initial fourth $\beta$ cost.

The remaining problem includes constructing the indicated first spaces with these local choices, proving the pure trials where required, and paying the residual third-letter tests. No conclusion about arbitrary surfaces follows from these reductions alone.

The useful analogy is [Alderliefste, v2, Definition 1.1, Lemmas 4.1–4.2 and Proposition 5.1](https://hexagonmath.org/pdf/2612.00633v2#page=9). Its constant-character governing extension simultaneously controls several alternating entries by commutators with prescribed abelian readings. Here both variable readings will be in **one** such block. We use the first-space preservation argument of [the preliminary switch](middlefour.tex) and the moving odd character of `aone:mixed`. Proposition 5.1 itself only compares fixed classes locally zero at every new prime. It cannot be applied verbatim to the moving $y$. Alderliefste's Theorems A and C put the nonzero fixed characters in the isogeny Sha kernels and obtain the rational Kummers from explicit points using moving primes, as shown in (44)–(46), (54)–(57) and the succeeding rank calculations.

## 1. A Brauer class for the fourth-letter test

Use the graph and the marked representative of `aone:action` over the field $k_0$ carrying the Brauer–Manin family. Write $M$ in the order dual plane, middle, plane. The residual bilinear form is
$$
 [(d,m,p),(d',m',p')]=d^t p'+p^t d'+mm'.
$$
Let $f,g$ be the two plane basis vectors of §102, identified with columns when in dual coordinates. Write
$$
 x=x_\beta= ((-\beta^2,-\beta)^t,0,-g\beta),\qquad
 \eta=((\alpha\beta,\alpha)^t,\beta,-g\alpha).
$$
Here products inside a vector are pointwise. Since $d(-\beta^2)=-\beta\cup\beta$ in characteristic three, $x$ is a cocycle for $M$. For arbitrary group elements $a,b,c$ one has
$$
 [x(a),R_b\eta(c)]=[R_bx(a),\eta(c)]=0 .
$$
Indeed $R_b$ changes only the first dual coordinate of either vector, and their plane components are supported on $g$. The other two contributions are $\beta(a)\alpha(c)$ and its negative.

Let $\eta+\lambda X$ be the two-letter lift from a geometric tangent direction on $Q$, as in [basejoint.tex](basejoint.tex). Separate the common scalar digit $\tau$ as in `middlefour:local`, so $d_M X=C-\tau\cup\eta$ with fixed $C$. Put $d\Lambda=-[x\cup C]$, choosing a primitive over $k_0$ by cohomological dimension. The right side is closed by the preceding orthogonality, since $dC$ vanishes (equivalently use the normalized first digit action). Then
$$
                     \mathcal B=\Lambda-[x\cup X]
$$
is closed on $k_0(Q)$, including the transported triple cup $[x\cup\tau\cup\eta]$, which vanishes identically.

Here is a check of descent and ramification. On $V=\mathbf F_3\oplus M$ use the affine action $(s,z)\mapsto(s,R_a z+s\eta(a))$. The functional $\widetilde x(a)(s,z)=[x(a),z]$ is a cocycle for $V^\vee$ by the second orthogonality above. In the convention of `basejoint:equation` put
$$
 B=(\tau,\tau\eta-X)\in C^1(V\chi).
$$
The scalar digit includes any fixed initial elliptic digit, absorbed by the choice of $C$. One has $\widetilde x\cup B=-[x\cup X]$. A change in a division or twist frame is a coboundary change in $B$, hence changes $\mathcal B$ by a coboundary. Equivalently a compatible scalar frame change alters $X$ by a multiple of $\eta$ and a bottom coboundary. Rescaling a direction by a base scalar gives the same interpretation because it changes the parameter by a cube.

The construction is étale off the line divisors by the finite division argument in `basejoint:section`. Over the stabilizer of a line $\ell$ we have $\eta=(1-R)w_\ell$ for a constant vector $w_\ell$, also after changing the marked origin. The top equation forces $\alpha=0$ on this group. The middle equation then forces $\beta=0$, so $x=0$ there. At the henselian generic point of a line divisor its line is defined. The cup term vanishes and the remaining constant cochain $\Lambda$ restricts to an unramified cocycle. Thus the residues vanish there too. Purity extends $\mathcal B$ to $\operatorname{Br} Q[3]$.

Corestrict to $X_{\rm surf}$ by the degree-two direction map as in `basejoint:section`. At each original place use both directions over a point in a Brauer–Manin family, with the local degrees counted by corestriction. Their sum of invariants over all places is zero. Passing to sign algebras and equal multiplicities modulo three multiplies that sum by a common factor. Extra places where $\beta=0$ and $\Lambda$ is unramified contribute zero, as do fully unramified data. Choose the finite original support to include the ramification of $\Lambda$ and the other fixed cochains. If another primitive is used, the global invariant sum is unchanged by reciprocity.

Consequently the $\delta=\beta$ equation of `aone:four` holds for these data. Changes at line-split places, changes from the two lemmas `aone:cyclicchange` and `aone:unramchange`, and the changes below preserve the sum under the hypotheses of those arguments. A replacement of a tangent comparison at a place with independent local $\alpha,\beta$ needs its own verification.

## 2. A simultaneous change of the two remaining lower costs

Work over the eventual number field $k$ with independent quadratic sign $\chi$. Assume the configuration `aone:groups` **before** adjoining $w_1=(\mu_1,0)$ and $(n,0)$ as in `aone:privatepair`. Thus
$$
 \begin{split}
 A_E&=\langle\alpha,\beta,\gamma\rangle,\qquad B_E=\langle\tau,y\rangle,\\
 A_P&=\langle t_f,t_g,u_*,v_*,w_2,\ldots,w_j\rangle,\qquad
 B_P=\langle t_e,(0,g\alpha),(0,g\beta),(0,g\gamma)\rangle .
 \end{split}
$$
Assume all the independence, intersection, old local comparison, pure two-letter, pivot and detection hypotheses there except those referring to the omitted rows. Assume also $\rho,\tau,y$ independent and $b=B_1g$ independent of $y$, as required for the subsequent private pair. Enlarge the old set $\Sigma$ as in §102, including any unramified auxiliary data and all fixed primitives used below. Write $H_0,H_1$ for the full additive and odd groups unramified off $\Sigma$. We use their old localization injectivity and degree-two injection from [middleprobe.tex](middleprobe.tex).

Let $L$ denote the sum in `aone:beta`, $F_\delta$ the sum for $\delta$ in `aone:four`, and $N_\delta$ the sum in `aone:vthird`. Then **one can prescribe $L,F_\gamma$ arbitrarily, keeping $F_\beta,N_\beta,N_\gamma$ fixed**. The first spaces retain their stated forms and all the indicated hypotheses persist. This assertion does not assume vanishing of any of these five costs.

### A single new split prime

Take a good split prime $p$ outside $\Sigma$ with all evaluations on $H_0$ zero and with a specified evaluation on $H_1$ satisfying
$$
       \tau(p)\ne 0,\qquad(\tau+\rho)(p)\ne 0.
$$
The line action is trivial there. At a split prime the local scalar and middle lines after a ramified change are generated by $\tau+\xi$ and $\tau+\rho+\xi$ respectively, with additive annihilators, by division of the kernel vectors as in [frozensplit.tex](frozensplit.tex). Here $\xi$ is odd, locally zero in cohomology at every old place, of residue one at $p$ and unramified elsewhere. Poitou–Tate gives $\xi$ because the unramified-coordinate freedom at $p$ leaves precisely the old $H_0$ tests, all zero. Choose compatible tame residue and Frobenius coordinates throughout.

For either $\theta=\tau$ or $\tau+\rho$, the new relaxed additive group is exactly $H_0$. In fact pairing a putative new class with $\xi$ globally forces its residue $m$ to satisfy $m\theta(p)=0$ by the new line equation, so $m=0$. Every old class survives since it is zero locally at $p$. Each old odd class $a$ has the unique continuation
$$
                       a' = a+\frac{a(p)}{\theta(p)}\xi .
$$
This satisfies the new line. Conversely subtracting the new residue times $\xi$ gives an old class, and the line equation forces the indicated coefficient. Thus these continuations are bijective and preserve the old localizations. Apply this separately on each coordinate, using the middle denominator only on the middle coordinate. In particular $\mathcal U$ is unchanged, since its new local test is the additive annihilator for the middle line. The $w_i$ keep their additive middle components, and their odd plane entries continue in this formula. The torsion rows continue to the new torsion rows, while $u_*,v_*$ have $y$ replaced by
$$
       y'=y+d\xi,\qquad d=y(p)/\tau(p),\qquad \tau'=\tau+\xi .
$$
The two pivots and the detection conditions persist at the old places. The independence of $\rho,\tau',y'$ and of $b,y'$ follows by taking the new residue and then comparing the old characters.

### Choosing the odd evaluations without an extra independence assumption

The restrictions of $H_0,H_1$ to the sign kernel are injective, with opposite actions by conjugation. The combined evaluation onto the dual of their direct sum is surjective, by linear independence over $\mathbf F_3$. All of these are finite quotients, so we may prescribe representatives by Chebotarev, including their places above $p$.

First, if needed, apply the single-prime operation once with $\tau(p)=1$, $\rho(p)=y(p)=0$, with no condition on $b(p)$. Here $d=0$, and the marked comparison at the new place is zero. All five costs are unchanged, as is also clear from the formulas below. This makes the current $\tau$ independent of $\langle b,y,\rho\rangle$ by its private residue. Include this prime in the old set. In the next operation choose
$$
                       b(p)=0,\qquad y(p)=1 .
$$
These are possible because $b,y$ are independent. Complete to a functional on $\langle b,y,\rho\rangle$ and then choose $\tau(p)\ne0,-\rho(p)$, possible even over $\mathbf F_3$. Thus $d\ne0$. This also covers the case $b\in\langle\rho,y\rangle$ where requiring $\rho(p)=0$ could incorrectly prevent the choice. The argument uses no pairwise disjointness of the fields of $b,\rho,\tau,y$.

### Local trials and frame changes

At the new prime $p$ we have $y'=d\tau'$ as local cocycles and $\eta=0$. In the graph use the coboundary of the vector with top plane $df$ and zero middle and bottom. Its reduction is zero and it is Kummer. Its scalar projection starts with $\lambda f d\tau'$. Its threefold middle starts at $\lambda^2$ because $\alpha=0$. Its two projected planes agree through order $\lambda^2$ since $D=0$ on the local group in `aone:action`. This supplies the comparison, with $Y=W=0$ and the requisite middle correction at order $\lambda^2$. The pure trial for $y'$ uses $d$ times the division of the $g$ first-kernel point. Its second middle vanishes by $b(p)=0$, and its plane agrees with the scalar through two letters by the same $D=0$. All three additive trials can be zero. In the preliminary operation with $d=0$ take all trials zero.

At each old place one may keep the old cochains literally by choosing the local embedding. A local odd coboundary has the form $\xi(a)=(\chi(a)-1)c$ for a constant $c$. Conjugate the local embedding by an element $s$ of inertia at $p$ with $\xi(s)=c$. It has positive sign, so
$$
           \xi(sas^{-1})=\xi(a)+(1-\chi(a))c=0.
$$
Inertia at $p$ acts trivially on all the old fixed fields. This leaves every old restriction in those fields unchanged, and the old local twist identifications and division choices can be used. The embeddings for distinct places can be chosen separately. Equivalently one may restrict to the local sign field and use compatible divisions before projecting to signs.

In particular the middle and plane comparisons and the difference defining $c_v$ are unchanged at old places. This preserves both $N_\delta$, whose new terms are zero because $\beta,\gamma$ vanish at $p$.

### The two readings

Take supported primitives
$$
                    dz=\beta\cup\alpha,\qquad
                    da_\gamma=-\beta\cup\gamma.
$$
They exist by the local elliptic isotropy on the sign-split groups, degree-two vanishing at nonsplit groups and the old degree-two injection. All choices are made before choosing $p$. The change of $C_0$ in `aone:differentials` is $d\,\alpha\cup\xi$ where $d$ denotes the scalar above. Hence we can take
$$
                \Theta_\beta'=\Theta_\beta+d\,z\cup\xi .
$$
At the new prime the terms with $\beta$ and $z_\beta$ are zero. The old primitive has invariant zero there by unramifiedness. At old places the added term is zero on sign restriction and the preceding local comparison applies. Thus $L'-L$ is $d$ times the reading of $z$ at $p$, up to a fixed unit in $\mathbf F_3$.

Neither $x_\delta$ nor $\Lambda_\delta$ needs to change. At $p$ the cocycle $x_\beta$ is zero, while $x_\gamma$ has only first dual entry $a_\gamma$. Therefore the only possible new contribution to $F_\gamma$ is
$$
               -\operatorname{inv}_p(a_\gamma\cup y')
               = -d\,\operatorname{inv}_p(a_\gamma\cup\xi),
$$
since $a_\gamma,y$ are unramified there. This is $d$ times the reading of $a_\gamma$ up to a fixed nonzero unit. The fourth $\beta$ cost is unchanged.

Finally commute positive elements dual respectively to $(\beta,\alpha)$ and to $(\beta,\gamma)$, chosen zero on the odd characters and dual on a basis of $H_0$. For a primitive of $a\cup a'$ its commutator reading is the alternating determinant of the evaluations up to sign, by comparing the two multiplication orders. These two commutators change the two displayed readings separately by units. They preserve every first evaluation, including the line action, and act additively on the readings at the proposed representative since the first evaluations on a commutator vanish. The new prime can therefore be selected in a single finite Galois quotient before $\xi$ is chosen. No condition on the unramified part of $\xi$ at $p$ enters either formula.

With $L,F_\gamma$ set to zero, one can next invoke `aone:privatepair` under its original hypotheses. Its two new primes have $\alpha=\beta=\gamma=y=0$ and zero trials. The new terms in the five costs are zero, and the same frame arguments apply to the old terms. Adding the private pair first would require a check of its $\kappa'$ reading under the change in $y$.

## 3. The tame third-letter test for $\beta$

This local lemma concerns the choice of comparisons **before prescribing the localizations of global $y$**. Assume the ordered diagonal case of [alocal.tex](alocal.tex), the local hypotheses of §102 on the pure trials, $\alpha,\beta\in D_v$, and the scalar normalization and anisotropic plane of [scalaraway.tex](scalaraway.tex). Keep the scalar twist fixed. We may choose the local comparison so that $\operatorname{inv}_v(\beta\cup c_v)=0$ without changing the local fourth $\beta$ cost. This also kills the third-letter contribution for any $\delta\in\langle\beta\rangle$ locally.

If $\alpha\ne0$, the local additive condition is at most one-dimensional away from three, so `aone:vtransfer` applies. If $\beta=0$, there is nothing to do. Otherwise $\alpha=0,\ \beta\ne0$. Here $\rho$ is unramified by `aone:oppaway`. Pass to the local sign field for the inertia computation. It is unramified over the original local field. Normalize the common scalar action away on inertia by an auxiliary cubic twist as in [inertiadefinite.tex](inertiadefinite.tex).

Let $\mathcal P=\mathcal O e\perp F$ be the unimodular threefold lattice. Its normalized tame inertia generator $R$ is $1\bmod\lambda^2$, by the first digit formulas, $\alpha=0$ and unramified $\rho$. Inertia is pro-three since it acts trivially modulo $\lambda$ and the residue characteristic is different from three. All eigenvalues of $R$ are three-power roots of unity, and the congruence modulo $\lambda^2$ forces all to be one. Indeed a nontrivial such root differs from one by valuation at most one in the normalization $v(\lambda)=1$. Semistable monodromy gives $(R-1)^2=0$ as in `inertiadefinite:pair`. The image is totally isotropic by isometry, hence of rank at most one over the fraction field. The leading second-digit matrix $(R-1)/\lambda^2\bmod\lambda$ is skew-adjoint for the reduced symmetric form by $\bar\lambda=-\lambda$. Its rank is even, so it vanishes. In particular
$$
                            R=1\bmod\lambda^3 .
$$
The plane block at the second digit relative to the scalar is the bottom action of the graph on the top plane, up to the invertible plane metric and a sign. Since $\alpha=0$, its off-diagonal entry detects $\beta$ by `aone:action`. Thus $\beta$ is unramified. Because $\beta\ne0$ and $\beta\in D_v$, the original scalar character $\tau$ must be unramified as well. Indeed the opposite torsion Kummer $\tau$ annihilates the nonzero unramified additive class $\beta$, and local reciprocity forces zero valuation modulo three. The elliptic curve has good reduction at this place, and the preceding congruence holds on the original threefold lattice too.

If the sign is nonsplit, the unramified odd group is zero. We can take $y=0$ locally in cohomology. To see the third-letter vanishing directly, restrict to the sign field. There the actual scalar letters are unramified. The first letter $y$ is zero and the remaining two letters of the pure trial through length three can be obtained by multiplying a pure two-letter trial by $\lambda$. For the second letter $Z_v$ use that the restricted unramified scalar space is a line generated by the restriction of $\beta$, with its given pure trial. The difference at the last scalar letter is unramified, so its cup with $\beta$ vanishes. This also works at any split place where $y$ is already zero. Equivalently one may use zero and a scalar multiple of the pure two-letter trial, since only the specified second letter must be matched.

Now work at a split place. If $R\ne1$, let $v_0$ be a primitive generator of the saturated image line of $R-1$. Its orthogonal complement is the inertia-fixed space. Use a signed orthogonal basis lifting $e,f,g$, and write $v_{0,g}$ for its $g$ coefficient.

* If $R=1$ or $v_{0,g}\equiv0\bmod\lambda$, the third $g$ difference is unramified. Indeed every finite-level Kummer can be represented by the boundary of a local three-primary torsion point away from three. For a rational Tate-space lift $t$ its inertia value is $(R-1)t$, lying in the saturated image line. A division change contributes $(R-1)\mathcal P\subset\lambda^3\mathcal P$ there. Since the prescribed first two letters are unramified, $(R-1)t\in\lambda^2\mathcal P$. Its $\lambda^2$ coefficient has zero $g$ component by the hypothesis. The scalar comparison is unramified by good reduction. Thus the cup with $\beta$ has invariant zero.
* If $v_{0,g}$ is a unit, we may change $y$ and its specified local second letter $Z_v$ to zero. In $\mathcal P^I$ take $u$ with middle coordinate zero and arbitrarily prescribed $f$ coordinate, solving the equation $\langle u,v_0\rangle=0$ for the $g$ coordinate. The coefficient of the latter is a unit. On the integral graph use the vector
$$
                        (d,m,p)=(0,0,\lambda u_F),
$$
where $u_F$ denotes the plane projection. Its two projections under the graph map are $\lambda u$ and $\lambda u_F$. It is inertia fixed, and divisible by $\lambda$ in the graph. The unramified Tate cocycle with this Frobenius value is locally Kummer at every finite level. For example, solve $(\operatorname{Fr}-1)t$ equal to this vector in the inertia-fixed rational Tate space. Frobenius minus one is invertible there by finiteness of local three-primary torsion. The class of $t$ modulo the lattice is a local torsion point giving this cocycle. Add it to the current comparison. Its scalar $f$ coordinate can cancel the given scalar $f$ cocycle through order $\lambda^2$ on Frobenius, hence everywhere by unramifiedness. This makes $y=Z_v=0$. The new $g$ second letter over $\alpha=0$ is unramified and its pure trial remains Kummer by $(0,gD_v)\subset L_v$, since the grades identify here. The new pure $y$ trial can be zero. The graph has changed by an unramified cocycle zero modulo $\lambda$, so the change in the fourth $\beta$ invariant is zero by unramifiedness of $x_\beta$. This argument does not require every unramified two-letter Kummer to admit an unramified continuation.

These alternatives prove the local assertion. The change in $y$ is part of the initial local schedule. One must still obtain global $y$ and the first Selmer groups for that schedule. At a place where $\alpha=\beta=0$ the lemma gives no conclusion for a nonzero $\gamma$. At places above three, local dependence gives the vanishing in `aone:vtransfer` when applicable. The case of independent local additive characters there is not settled by the inertia argument.

## 4. Implications and remaining restrictions

For a system of first spaces as in §2, the simultaneous change and the private pair reduce the five costs in §102 to $F_\beta,N_\beta,N_\gamma$. Section 1 deals with $F_\beta$ for the specified tangent schedule and its justified modifications. Section 3 removes tame contributions to $N_\beta$ with the stated freedom. The switch in §2 preserves the other third-letter contributions exactly. It cannot make a nonzero sum of them vanish.

This gives no argument that the pure configuration always exists. In particular, $(0,g\beta)\in B_P$ follows from the pure-plane inclusion and $\beta\in A_E$. If a row $(h,g\beta)$ also belongs to $B_P$, subtraction forces $(h,0)\in B_P$. This prevents using the three-dimensional mixed configuration of `aone:zerogroups` with independent rows and $h\ne0$ under the pure-plane inclusion, since the plane projections of its three proposed rows are independent. The common-twist comparison still needs either the pure tests or different local conditions.

### A parity issue in the mixed-row variant

The scalar step in the **pure** criterion uses the actual point for $y$ and the torsion Kummer to exhaust $B_E$. Let $A,C$ denote the finite three-primary Sha groups in the scalar grades, with maps $\phi:A\to C$ and $\psi:C\to A$ and compositions multiplication by three. Thus $C[\psi]=0$, so $A[3]=A[\phi]$. Its alternating pairing has rank two after the prescribed primary entries, whereas $\dim A[\phi]\le3$. By the perfect alternating pairing on finite $A$, $\dim A[3]$ is even. It must equal two. The single radical row on the Selmer group side is therefore Kummer. This uses parity as well as the opposite kernel.

There is a gap in the analogous inference in `aone:mixed`. When the additive space has dimension two with zero primary form, even the actual vanishing $C[\psi]=0$ permits two non-Kummer additive rows. For example, take $A=(\mathbf Z/9)^2$, $C=(\mathbf Z/3)^2$, with standard alternating forms given by determinant divided by nine and three respectively. Let $\phi$ be reduction and $\psi$ multiplication by three. They are adjoint, their two compositions are multiplication by three and $\psi$ is injective. Yet $A[\phi]=3A$ has dimension two and its restricted form vanishes.

The [rank-one calculation for $D=1783\cdot31^2$](alderliefste-mixed-example.md) realizes the failure of the **scalar inference** arithmetically. In the notation of [Lemma 3.1, (36), Proposition 3.2 and Theorem B, (19)–(20)](https://hexagonmath.org/pdf/2612.00633v2#page=8), write $q_\phi,q_\psi$ for the dimensions of the actual Kummer images. Both first spaces have dimension two, both first pairing ranks are zero and $q_\psi=2$ by the torsion and the independent point. The elementary isogeny index formula gives
$$
                  q_\phi+q_\psi=r+1=2,
                   \qquad q_\phi=0 .
$$
Thus **neither additive mark is genuine**, even though each belongs to the first radical. The rank upper bound from the two pairings is three, with defect two. This calculation needs no assumption about the exact exponents of the two Sha groups. It does not instantiate the mixed threefold, exclude different terminal twists, or disprove the desired assertion on cubic surfaces.

For the proposed mixed scalar step, assuming finiteness, a single nonzero additive Kummer would suffice. Indeed $A[3]=A[\phi]$ then has dimension at most one and hence zero by parity. Equivalently a rank lower bound of two would suffice, as $q_\psi=2$ and $q_\phi+q_\psi=r+1$. The ordered odd point alone gives only rank one. A higher descent establishing genuineness of one nonzero additive class would also work. Merely producing another lift to the full three-Selmer group repeats the first radical condition. The pure scalar step above uses a different configuration and avoids this defect.

Adding a third scalar generator and a pure row $g\gamma$ to the mixed configuration is also insufficient by itself. If $w$ and $g\gamma$ form a nonsingular primary pair while $v_*$ is the only remaining grade-$A$ radical row, then one row survives on each side when the marked comparison lifts through three letters. For example take both groups $(\mathbf Z/9)^2$, with determinant pairing divided by nine, and maps $\operatorname{diag}(1,3)$ and $\operatorname{diag}(3,1)$. These maps are adjoints with the required compositions, both kernels have dimension one, and both kernels are contained in the images of multiplication by three. Thus the primary and secondary restrictions on the two surviving lines are zero. Additional nonsingular primary summands can be added orthogonally. This example concerns the inference from the pairing dimensions alone.

## 5. Prescribing the local values of the third additive character

Here is a finite criterion on the **old** first spaces for arranging $N_\gamma=0$ by replacing the third scalar generator. Moving that generator entirely off the old places onto good split primes with trivial lines fails because it introduces an extra class $(0,f\gamma)$.

### The criterion

Begin with the pre-private configuration of §2, writing $\delta$ instead of $\gamma$ for the current third scalar generator. Assume the pure trials for $\alpha,\beta,y$. A trial over $\delta$ is unnecessary. For simplicity assume $\rho,b,y$ independent, an additional hypothesis. Keep the old comparisons for $\alpha,\beta,y$. For $v\in\Sigma$ let $\Pi_v$ be the plane projection of $L_v$ and put
$$
  W_0=\{p\in F\otimes H_0:p_v\in\Pi_v\text{ at each old place}\}.
$$
For $p\in W_0$ choose $l_v$ with $(l_v,p_v)\in L_v$ and set
$$
  T(p)(\mu)=\sum_\Sigma\operatorname{inv}_v(\mu_v\cup l_v)
                  \quad(\mu\in\mathcal U).
$$
This is well defined by the definition of $\mathcal U$. Its kernel is the image of $B_P$ on the plane, by Poitou–Tate for the middle coordinate.

Choose $j\in H_0^*$ vanishing on $\mathcal U$ with $j(\delta)=1$ and extend it coordinatewise to plane vectors. Put $W=\ker(j:W_0\to F)$. Choose coefficients $c_v$ and put $d_v=c_v\alpha_v$. Then $f d_v$ has a middle lift by $t_e$, and $g d_v$ has lift zero. Define the middle test for $f d$ by
$$
        t_d(\mu)=-G_{ff}\sum_\Sigma
                  c_v\operatorname{inv}_v(\mu_v\cup(\tau+\rho)_v).
$$
Suppose
$$
              j(W_0)=F,\qquad t_d\notin T(W).
\tag{5.1}
$$
For the second condition we only need a single place giving a nonzero image in $\mathcal U^*/T(W)$. If $f\alpha_v$ is already pure everywhere, this particular method cannot work.

Then a pair of new split primes, preceded if needed by one preliminary prime as in §2, gives the same pre-private configuration with a new third scalar generator $\gamma$ satisfying
$$
                         \gamma_v=d_v\quad(v\in\Sigma).
$$
In particular $N_\gamma=0$. The costs $N_\beta,F_\beta$ are unchanged. One can now use §2 and the private pair of §102. The unspecified extra rows $(\mu_i,\omega_i)$ may be replaced.

### Choosing the pair and the two characters

First suppose $\tau$ independent of $\langle b,y,\rho\rangle$ by the optional preliminary operation of §2 with $y(p_0)=\rho(p_0)=0$, $\tau(p_0)=1$. The space $W_0$ is unchanged because the fresh plane projection is the direct sum of the scalar lines, whose relaxed additive group is unchanged. The middle tests remain the same using zero lifts there. Extend $j$ to the enlarged $H_0$ and take $d_{p_0}=0$. This operation does not require an old two-letter trial over $\delta$.

For $a\in H_1$ set
$$
                  D_d(a)=\sum_\Sigma\operatorname{inv}_v(d_v\cup a_v).
$$
It kills $\tau,y$ by elliptic isotropy. It kills $\rho$ by locally pairing $t_f$ with $t_e$ and using elliptic isotropy. It kills $b$ since the third middle equation of the pure trial over $\alpha$ has differential $-b\cup\alpha$. Take $\ell$ on $H_1$ with
$$
        \ell(\tau)=\ell(\rho)=1,\qquad \ell(y)=\ell(b)=0.
$$
Use split primes $p,q$ of good reduction with the following evaluations.
$$
\begin{array}{c|cc}
       &H_0&H_1\\\hline
 p     &j&\ell\\
 q     &-j&\ell-D_d .
\end{array}
$$
The lines of the surface are trivial at both. Fix compatible unramified and residue coordinates $(u,m)$ such that the local invariant of additive cup odd is $u_a m_s-m_a u_s$. Construct additive $\gamma$ and odd $\xi$ unramified outside $\Sigma,p,q$ with
$$
    (\gamma,\xi)|_\Sigma=(d,0), \qquad
    (m_p(\gamma),m_q(\gamma))=(1,-1),\qquad
    (m_p(\xi),m_q(\xi))=(1,1),
$$
such that $\gamma$ belongs to the scalar lines of $\tau+\xi$ at $p,q$.

Choose $p$ first. Take additive $A_p$ and odd $S_p$, each with residue one at $p$ and unramified off $\Sigma,p$. They exist by vanishing of the strict old kernels, with free old localizations. At $q$ take analogous characters with old localizations
$$
               A_q|_\Sigma=A_p|_\Sigma-d,\qquad
               S_q|_\Sigma=-S_p|_\Sigma .
$$
Poitou–Tate gives them. Indeed the sums at old places against a test in $H_1$ for the additive prescription are $\ell-D_d$ by reciprocity for $A_p$. For the odd prescription they are $j$ against $H_0$ by reciprocity for $S_p$. These are precisely the negatives of the contributions at $q$.

Set $\gamma=A_p-A_q$ and $\xi=S_p+S_q$. Write
$$
 K=\sum_\Sigma\operatorname{inv}_v(A_p\cup S_p),\qquad
 J=\sum_\Sigma\operatorname{inv}_v(d_v\cup S_p).
$$
Reciprocity for $A_p,S_p$, $A_p,S_q$ and $A_q,S_p$ gives
$$
 u_{A_p}(p)-u_{S_p}(p)=-K,\quad
 u_{S_q}(p)=A_p(q)-K,\quad
 u_{A_q}(p)=S_p(q)-K+J .
$$
Thus the required line equation at $p$ is
$$
                       A_p(q)+S_p(q)=K-J-1.
$$
Impose it when choosing $q$, before taking $A_q,S_q$. It is compatible with every specified reading by private ramification at $p$ and the two opposite signs. The line equation at $q$ follows by reciprocity of $\gamma,\tau+\xi$ and $d_v\in D_v$. Chebotarev with specified representatives supplies both primes.

### First spaces after the switch

Twist by $\xi$. At the fresh places the scalar lines are generated by $\tau+\xi$, the middle lines by $\tau+\rho+\xi$. Their old unramified readings are $1$ and $-1$, respectively, at each prime. For either line a global additive class satisfying it has residues summing to zero at the two primes by pairing with $\xi$. For the scalar line subtract the corresponding multiple of $\gamma$ to get a class in $H_0$ killed by $j$. Since $d_v\in D_v$ this gives exactly $\langle\alpha,\beta,\gamma\rangle$ after the old scalar conditions. For an odd scalar class the two residues agree by pairing with the old $\delta$, since $\delta$ annihilates its localizations at all old places. Subtracting a multiple of $\xi$ gives an old odd scalar class. The fresh equations show the new space is exactly $\langle\tau+\xi,y\rangle$.

For the middle test group $\mathcal U'$ subtract $m\gamma$ from an arbitrary new test of residues $(m,-m)$. The result is in the old $\mathcal U$ since $d_v\in E_{0,v}^\perp$. Hence it has zero evaluation at both fresh primes. But the scalar and middle lines there differ by the nonzero reading of $\rho$, forcing $m=0$. All old tests survive, so $\mathcal U'=\mathcal U$. By Poitou–Tate the dimension of the dual pure middle group also stays fixed, since at the fresh split primes we replaced a line by a line. Thus it is still zero.

The new space of admissible plane projections before imposing middle tests is exactly
$$
                         W'_0=W\oplus F\gamma .
$$
Indeed subtract the multiples of $\gamma$ coordinatewise as above, using $f d_v,g d_v\in\Pi_v$. On $W$ the new test is $T$, as there is zero localization at the fresh primes. On $f\gamma,g\gamma$ the tests are $t_d,0$. By (5.1) the kernel is
$$
      (\ker T\cap W)\oplus\langle g\gamma\rangle
       =\langle -G^{-1}f\alpha,g\alpha,g\beta,g\gamma\rangle .
$$
This is the required $B_P$ projection. Its actual lifts are the new torsion row and the three pure rows.

The rank condition in (5.1) gives $\dim W'_0=\dim W_0$. Its dual Selmer group is the pure plane kernel in grade $A$, since locally the annihilator of $\Pi_v$ consists precisely of the plane coordinates of rows $(0,\omega)$ in $L_v^\perp$. By Poitou–Tate its dimension too stays fixed. The same argument applied to the entire threefold first spaces preserves the dimension of $A_P$, since that of $B_P$ is fixed. These applications replace subspaces by subspaces of the same dimension at good split primes, in dimensions two for the plane and three for the whole threefold.

The pure plane kernel in grade $A$ was generated by $t_g,v_*$. The corresponding new rows persist and are independent, hence still exhaust it. The rows $t_f,u_*$ also persist with the new torsion convention since $y,\alpha,\beta$ vanish at the two primes. Every remaining middle component lies in $\mathcal U'=\mathcal U$ by pairing with $E_{0,v}$. As $\mathcal U'\cap A_E'=\langle\alpha,\beta\rangle$, completing the basis now gives exactly the required independence modulo $A_E'$. The pivot conditions remain true and detection for the three additive rows follows from the old detection for $\alpha,\beta$ and either new prime for $\gamma$. Independence for the private pair follows from the fresh residues of $\tau+\xi$ and the old independence.

Finally use zero comparisons at both fresh primes. There $y=\alpha=\beta=0$. The scalar $\gamma$ is a signed multiple of $\tau+\xi$ locally. Its pure $g$ trial to length two is obtained from division of the $g$ kernel vector since $b=0$ there, exactly as in §2. Use the multiples $c_v$ of the pure trials over $\alpha$ at old places. Thus $N_\gamma=0$ by the transfer lemma of §102 and zero new terms. The comparisons for $N_\beta,F_\beta$ are unchanged at old places, and at the new ones $\beta=0$ and the fixed primitive is unramified. This proves the replacement.

The stronger independence used in §5 does matter in this argument. At these fresh places a nonzero $\rho$ keeps $\gamma$ out of $\mathcal U$, while $b=0$ gives the pure second trial. If $b$ is a nonzero multiple of $\rho$, those two prescriptions conflict. No such stronger independence is needed in §2.

## 6. Local changes at three

Choose local comparisons **before** scheduling the global $y$. Work at an original completion above three, in the ordered diagonal case of [alocal.tex](alocal.tex), with its signed frame and the hypotheses of the pure criterion. The ground completion $k_v$ is $\mathbf Q_3$ or a quadratic field, and $H=k_v(\zeta)$ is $K=\mathbf Q_3(\zeta)$ or $K(i)$. At a sign-split place either sign factor suffices. As in §102, local Kummer pairings may be read over the sign field and their invariants divided by the extension degree.

### Three comparison rules

**Zero first letter.** If $y=0$ then $N_{\beta,v}=0$, even if $Z_v$ has not been set to zero. Indeed $Z_v$ is a scalar additive first Kummer. Continue $(0,gZ_v)$ to two letters, multiply by $\lambda$, and do likewise on the scalar side. Pair the two-letter continuation against the pure trial over $\beta$ and subtract the scalar pairing with the same metric. The coefficient of $\lambda$ shows that the difference of second $g$ letters pairs trivially with $\beta$. This is the required assertion. One may use zero representatives after sign restriction.

**Zero scalar digit.** If the scalar coefficient $C$ of [scalarplane.tex](scalarplane.tex) is zero in cube classes then $N_{\beta,v}=0$. Normalize by a local cube to the common untwisted signed models over $\mathbf Q_3$. Over $K$ the elliptic Kummers $\mathscr D(0)$ form the two-dimensional anti-invariant space in cube classes. Indeed the unramified line is obtained near $u=1$ in $z^3=u(u-1)$ using $z=\lambda$. The unit $u=-4+\lambda$ yields a ramified class since its first unit digit is nonzero, and $u(u-1)=17-9\lambda$ is a cube. This class is anti-invariant since its norm $19$ is a cube over $\mathbf Q_3$. Thus the odd scalar condition over $\mathbf Q_3$ is zero. If $k_v=\mathbf Q_3$ this gives the assertion. For a quadratic completion add the pure $y$ trial and its conjugate over $\mathbf Q_3$, doing likewise with the actual continuations and the matching scalar data. Their summed first letter is zero by restriction and norm. The two invariants agree since $\beta$ and the signed comparison are defined over $\mathbf Q_3$. The preceding rule gives $2N_{\beta,v}=0$. A common deck frame does not affect the third difference since it starts at that letter.

**Preserving the fourth cost.** Suppose at a fixed twist we can add a comparison with zero mark on the $f$ axis of the scalar, with free middle, making $N_{\beta,v}=0$. We can also preserve the previous $F_{\beta,v}$. If the third cost was already zero do nothing. Otherwise add an arbitrary multiple $t$ of $\lambda$ times the old $V_2$ with actual local continuation, and the matching scalar multiple along $g$. This leaves $y,Z_v$ untouched and sends $Y_v$ to $Y_v-t y$. The trial over $\alpha$ remains pure by subtraction. In $X_v$ the change in the top plane is $t g y$, and in the dual $g$ coordinate it is $-tG_{gg}c_v$ by the difference of the two projections. There is no transport correction to that coordinate since $D_{gg}=0$ and the top change has zero $f$ entry. Thus the change in $F_{\beta,v}$ is a nonzero metric multiple of $tN_{\beta,v}$, since $\operatorname{inv}_v(\beta\cup y)=0$. The two adjustments add linearly at the fixed twist. The second adjustment affects only $f$ on the scalar side and preserves the changed pure $\alpha$ trial. Choose $t$ to cancel its fourth cost. This uses the old $y$ only as an initial local trial.

### Vanishing when $\alpha=0$

Suppose $\beta\ne0$. Then $\beta$ is unramified by the first proposition of [alocal.tex](alocal.tex). The scalar coefficient $C$ is a unit class since $\beta$ annihilates the scalar torsion $\tau$. All Picard first Kummers over $H$ have unit classes in all three coordinates. Here are the valuation details. In the normalization there the finite labels are $0,1,x,y_{\rm br}$, with $y_{\rm br}$ denoting the branch parameter. All four cross differences have the same class since $\alpha=0$. In the integral case they have valuation divisible by three since at least one is a unit, and the two internal differences are cubes. In the nonintegral case $\beta\ne0$ leaves only pole depth three by the proof of the same proposition. Scale by the inverse of a pole to make the labels integral. This preserves valuations of differences modulo three. In these charts each residue disk has at most two labels. Indeed for integral labels and a nonunit $s$ the moving pair reduces to $1/2$, and for a unit $s$ its two residues differ. In the pole case the fixed and moving pairs reduce to different centers. The Picard coefficient has unit class too by $C=[c]+[x\bar x]$.

Over any finite extension, for a point on the Picard curve away from the branches, every valuation of a linear factor is divisible by three. Outside the integral disk the four are equal. Inside it at most two are positive. For two unequal ones the smaller is the valuation of the gap, and for equal ones their sum fixes them modulo three. The equation gives the divisibilities in all cases. Taking divisor differences and norms proves the unit assertion. Local self-duality over $H$ puts the unramified class independently on every coordinate of the first Kummer space. In particular $(\beta,0)$ is Kummer in grade $A$, by restriction and norm. Subtract it from $u_*$ to get the pure first row $(0,fy)$ there.

It remains to handle $\tau\ne0$. If $y=a\tau$, divide the $f$ first-kernel vector and take $a$ times that local torsion Kummer. Its first middle vanishes, its second $f$ entry agrees with the scalar torsion lift, and its second $g$ entry is a multiple of $\beta$ by the graph since $\alpha=0$. Remove this last entry by a first Kummer on $g$ at the second letter. Subtract $\lambda$ times the result and its matching scalar on $f$ from the original comparison. This makes $y=0$ with some scalar $Z_v$ over zero. Its pure trial exists by $(0,gD_v)\subset L_v$, so the first rule applies.

Suppose instead that $\tau,y$ are independent. In grade $A$ the pure plane subgroup has basis
$$
                          f y,\ f\tau,\ g y,\ g\tau .
$$
They belong to it by the preceding argument, the given pure trial and the torsion rows. Over $K$ itself they give the maximal possible dimension since the first pairing on the plane is symplectic of dimension eight. At a nonsplit quadratic $k_v$ the odd unit classes over $k_v$ have dimension two, so the unit assertion gives the same bound. Over $\mathbf Q_3$ the odd unit space has dimension one and this case cannot arise.

Take any local two-letter lift of $(0,fy)$ in grade $A$. Let its second plane be $fZ_v+r$. Here $r$ is a cocycle since through the first digit the action is scalar on the plane and $\alpha=0$. It pairs trivially with each of the four displayed first rows.

* For $f y$ use the coefficient of $\lambda$ in the self-pairing and subtract the scalar counterpart. The two contributions from $r$ add because conjugation negates $\lambda$ and the cup is skew.
* For $f\tau$ use the $f$ torsion lift from the dependent case and subtract the scalar pairing.
* For $g y$ use the prescribed pure trial $V_2$.
* For $g\tau$ use the $g$ torsion lift. Its possible second $f$ entry is a multiple of $\beta$, pairing trivially with $y$.

A second middle entry pairs with zero throughout. By local duality the annihilator of this pure plane subgroup is exactly $\Pi_v$. Correct $r$ by a first Kummer at the second letter with free middle, obtaining the $f$ lift with plane $f(y+\lambda Z_v)$. Subtract $\lambda$ times this lift and its scalar counterpart from the marked comparison. Both $y$ and $Z_v$ become zero. The fourth cost is preserved by the last comparison rule above.

### The ramified $\alpha$ case with coefficient outside $\langle\alpha\rangle$

Assume the deep paired configuration and the signed frame of the last two local results before the donor construction in [alocal.tex](alocal.tex). In particular the twist-independent odd digit $b$ is taken in the signed model over $\mathbf Q_3$, and every scalar two-letter trial gives the pure $g$ trial in this frame. Write $h=[y_{\rm br}]$, so $\langle h\rangle=\langle\alpha\rangle$ on $H$. Write $U$ for the unramified line. The first space over $H$ is a direct sum on $g$ and the two internal axes $e\pm f$, with respective spaces
$$
           D=\mathscr D(C)=\mathscr D(-C),\qquad D_\pm=\mathscr D(C\pm h)
$$
in some order on the inner axes. These are Lagrangians of unit classes containing $U$. The finite calculations of [scalarkummer.tex](scalarkummer.tex) and [alocal.tex](alocal.tex) give, for $C\notin\langle h\rangle$,
$$
                         D_+\cap D_-=U,\qquad D_++D_-=U^\perp .
$$
The finite check (earlier note `alderliefste-local-check.py`) repeats the membership and intersection tests using the original cube coordinates (earlier note `scalar-plane.py`). It finds 12 nonparallel cases over $K$ and 6 over $K(i)$, using one representative for each line of $h$. It tests the finite spaces only. The hypotheses identifying those spaces for a surface are still needed.

Here are details of that deduction. Over $K$ both spaces have dimension two. If equal, they contain $C+h,C-h$ and hence $h$, excluded by the last lemma of the former section. Over $K(i)$ one has $D=\langle h,C,U\rangle$ by the list of admissible $C$ in the latter section. An involution fixing $C$ and negating $\lambda$ interchanges $D_+,D_-$ and negates $h$. Thus neither contains $h$ since both cannot. The common space annihilates $U,C+h,C-h$ and hence lies in $D$. Within $D$, the two intersections with $D_\pm$ are exactly $\langle U,C\pm h\rangle$, proving the assertion. The sum follows by taking annihilators.

Divide the $g$ first-kernel generator and compare to the pure two-letter trial over the scalar torsion. The first letters agree. After division of the difference by $\lambda$, its components are
$$
                          (b,\ G_{ff}^{-1}f\beta)
$$
up to the common torsion convention, by the second action digit and $D_{gg}=0$. In fact the plane block of the threefold minus the scalar block at that order is $-G^{-1}D_{\rm action}$ by applying the graph to a top vector. Thus this row is a first Kummer, and in particular $b$ is a unit class. Since $b$ is odd over $\mathbf Q_3$, it is the restriction of a rational local unit class. It annihilates $\alpha$ by the same pure trial used to obtain $d\kappa$. A ramified additive character over $\mathbf Q_3$ is nonzero on the one-dimensional unit quotient modulo cubes. The extensions have degree prime to three, so $b=0$ locally. Consequently $\beta\in D_+\cap D_-=U$.

Now the middle row $(\beta,0)$ is Kummer. Subtracting from $u_*$ shows $fy$ is pure, hence $y\in U$ too. At nonsplit places this gives $y=0$ because an unramified odd class is zero. Over $K$ take any two-letter lift of the pure first row $fy$. Its second plane is $f Z_v+r$. By pairing with the pure $g$ trials over all $D$, the $g$ component of $r$ lies in $D$. By the self-pairing with the scalar counterpart subtracted, its $f$ component annihilates $y$. Indeed the first middle vanishes, and the first-digit action coupling to the middle gives no term in these plane pairings. If $y\ne0$ the latter annihilator is $U^\perp=D_++D_-$, the full $f$ projection of the inner axes. We can therefore correct both plane entries simultaneously using a first Kummer at the second letter, with free middle. Subtract $\lambda$ times the result and the scalar counterpart as above to arrange $y=Z_v=0$, preserving the old fourth cost.

### Remaining depth

When $\alpha\ne0$ is unramified, $\beta\in\langle\alpha\rangle$ by the first proposition of [alocal.tex](alocal.tex), so the transfer lemma of §102 applies. For ramified $\alpha$ write $n=v_\lambda(y_{\rm br})$. It is a multiple of three at least six. In fact if $n>6$ then $\beta\in\langle\alpha\rangle$ again. To see this, normalize the first scalar digit to zero and pass to $K'=K(\sqrt[3]{y_{\rm br}})$. All differences and the coefficient are cubes there. The computation of the skew entry in the first proposition of [alocal.tex](alocal.tex) then applies over $K'$ with the same proof using the two branch points. Since $x=1-\overline y_{\rm br}$, the character there equals, up to a unit,
$$
 -L(y_{\rm br}/x)-L(\overline y_{\rm br}/(1-y_{\rm br}))
                    -L(\overline y_{\rm br})-L(y_{\rm br}).
$$
Each fractional linear value defining $L$ is one to depth $1+n/3>3$, hence a cube. The restriction kernel to $K'$ is $\langle h\rangle$.

At $n=6$ the same calculation gives a nonzero unramified restriction. Indeed each argument has the same leading residue $a$ after division by $\lambda^6$. The cubic extension is totally ramified since $h$ is ramified. Thus each cube root has leading residue $a$ after division by $\lambda^2$, so all four values agree with $1-a\lambda^3$ up to relative depth strictly greater than three, using $\lambda=\zeta-\zeta^2$. This represents a nonzero unramified class whose restriction persists. Thus a local independence issue is real at this depth.

Under these local hypotheses the unresolved possibility for $N_{\beta,v}$ on the original completions has been narrowed to ramified $\alpha$, $n=6$, $H=K$, $C=\pm h$. The results here do not assert that such a marked comparison exists or has nonzero cost. The argument using $D_++D_-$ no longer suffices there.

## 7. What transfers to other configurations

The relevant distinction in [v2, Lemmas 4.1–4.2 and Proposition 5.1, pp. 9–13](https://hexagonmath.org/pdf/2612.00633v2#page=9) is between the choice of the first characters and the choice of pairings on them. For the rational elliptic pair the multiplier is positive, cube-free, prime to $6D$, and a local cube at primes dividing $6D$. At every fresh prime all the fixed input classes must vanish locally. The Frobenius readings in the two governing extensions then control the changes of first pairing on these fixed subspaces. Existence of the required input Selmer spaces, preservation of a moving class and exact rational rank are separate steps. The additional rational points in the rank-one and rank-two proofs are essential in [§6, p. 14](https://hexagonmath.org/pdf/2612.00633v2#page=14) and [§7, p. 19](https://hexagonmath.org/pdf/2612.00633v2#page=19).

For repeated scalar characters the same commutator gives the same alternating determinant on every identical input pair, with the appropriate scalar metric. For instance two copies of a given pair supply only one varying entry by this operation, because primitives of the same cup differ by a character and a character vanishes on commutators. The independence of the two opposite-sign blocks over $\mathbf Q$ does not imply independence between two copies of one block. In a configuration where conjugation exchanges axes one must first impose the conjugation relations on the available readings. Passing to a field containing $\zeta$ removes the sign distinction used in the independence argument of §2. These observations constrain this particular comparison and leave other higher-letter operations open.

For a reverse pencil with two varying cubic values one would additionally need compatible prime patterns and local supports on both values. A comparison conditional on a multiplier already having the required new prime factors does not produce those factors. The explicit moving-prime identities in v2 concern the families there. They do not supply this missing prime input for a general pencil.

### Order of use and remaining hypotheses

Choose the local tangent schedule using §1, then make the permitted local changes of §§3 and 6 **before** constructing the first spaces. If the resulting pre-private pure spaces can be constructed and the third scalar generator already pays $N_\gamma$, use §2 directly. Otherwise §5 is a sufficient replacement criterion. Then use the private pair and the terminal argument of §102 with the parity justification of §4. This deduction retains the hypotheses on the prime theorem and finiteness in §102. It also requires the initial first spaces, pure trials and pivot conditions, the fourth cost on the actual local schedule, and any remaining third costs. No argument here constructs those inputs for every ordered surface.
