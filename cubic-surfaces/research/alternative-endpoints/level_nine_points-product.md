> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 6269–6543*

## 94. The smallest surviving low space

With the assumptions of §93, if the normalized residual space in (298) has dimension exactly one, the ungauged residual dimension is two. In a minimal integral complex the middle differential is then a two-by-two alternating matrix after the duality identification. Its kernel contains the image of the nonzero degree-zero differential, so it vanishes identically over the fraction field and therefore over the integral domain itself. Consequently every residual class lifts in that complex. The integral degree-one cohomology is the cokernel of a single column
$$
                  O_3\longrightarrow O_3^2 .
$$
The elementary-divisor exponent of its torsion is one if the first change of the degree-zero class under division by $v$ is nonzero. A good marker with inertia $Y$ and trivial old action gives this: on the residual invariant generator $t^2 T$ the divided boundary has marker inertia $t^2 T$, which is not a residual coboundary at that marker. The same reasoning requires that this degree-zero generator and the local inertia be retained in the stated comparison.

This last observation distinguishes the gauged dimension from the origin of a lift. The residual scalar gauge removes the class detected by the first shallow inertia at degree zero. The divided-boundary torsion line just described has nonzero marker inertia and can itself belong to the gauged space. Thus counting one remaining class does not identify it with a primitive upstairs Kummer class. To rule out normalization by scalar division one needs a test on the actual lattice image or a local condition beyond the self-dual low comparison.

## 95. The shallow pair in the saturated low complex

This section specifies which gauge is appropriate to the physical pair of §§85–86. In particular the last paragraph of §94 applies only to the conditional *pure* comparison in §92.1. Its suggestion that the divided boundary might itself survive the gauge **does not apply** to this saturated pair. At the first shallow place that boundary has nonzero projected Frobenius.

Take the low orbit with $X^3=1$. In the distinguished shallow direction the equation is
$$
                 t F=\lambda f(\tau)\ell I .
$$
At the other directions impose zero Frobenius as before. In this direction the integral identity at $X=1$ gives $\ell I|_{X=1}=0$. The possible projected Frobenius modulo $v$ belongs to $k t^2 f(T)$. Conversely that scalar is unrestricted by the saturated equation, because $1+X+X^2$ is killed by $t$ and reduces to $t^2$.

This means the saturated residual comparison has, **at both sites**, the conditions
$$
                     \ell I_0=0,\qquad F\in k t^2 f(T).
$$
On local cohomology they switch the distinguished line from allowed inertia to allowed Frobenius. Indeed the residual inertia on coefficients is multiplication by $X$, so the local inertia classes are read modulo $t$ and the Frobenius invariant space is killed by $t$. For the other comparison hypotheses in §92.1 use the pure reference at both sites. Assume the two switched conditions form a maximal isotropic pair in the signed comparison, and the global loose image is maximal isotropic. The total distance of the switch is two, so it does not alter the parity there. This argument needs no assumption that $d_xT/t$ is still allowed after the switch.

Now on the saturated comparison the first gauge kills the **Frobenius** scalar, as the inertia constant was already zero. It still costs one dimension. Indeed take the integral lift $t^2\tau$ of the residual invariant and form its divided boundary by $v$. At the shallow position its distinguished readings modulo $v$ are

$$
       I=\frac{t^3}{v}T=0,\qquad
       F=\frac{\lambda}{v}\, t^2 f(T)\ne0 .
$$
For the first equality use $t^3=-3(t+t^2)$ in the integral orbit, then reduce. The second is nonzero because $d=3$ and $f(T)\ne0$. The divided boundary is a global admissible class when the integral lift has the indicated mapping-fibre comparison of §93. It is also enough simply to require the corresponding residual divided class with these readings. Residual boundaries do not change this Frobenius reading. Once it has been set to zero, the two higher projected inertia coefficients are removed by residual boundaries of scalar multiples of $T$ as before. Consequently formula (298) holds with this saturated interpretation too, and **the torsion line of §94 is removed**.

In the minimal case of §94 the remaining residual line is then the reduction of a free generator of the integral cohomology modulo its torsion. Indeed every residual class lifts, and changing the torsion part changes the first projected Frobenius by a nonzero scalar. Equivalently, on the integral orbit remove the projected inertia by a scalar boundary, which leaves the first projected Frobenius killed by $t$. The latter is a scalar multiple of $(1+X+X^2)f(\tau)$. The divided boundary changes that coefficient by the unit $\lambda/v$, up to the corresponding choice of integral primitive for the inertia. For example one can use $(1+X+X^2)\tau$ instead of $t^2\tau$ in the divided boundary, so that the projected inertia is zero exactly. This removes the remaining Frobenius without a denominator. Identification with the image of actual upper points is still a separate question.

## 96. A test on the normalization index using a dual horizontal cochain

There is a test on the *first* $v$ change of the integral scalar hull which does not require bounding the index. It uses a dual cochain with the opposite marker derivative, so its hypotheses go beyond the single signed comparison in §91. It is stated separately because the existence of a dual cochain with the required nonzero reading is a further issue.

Use $d=3$ and the basis with $H=\sigma$, $\sigma X=YX$, $Y=1+v$, $\lambda/v$ a unit. Write $L=O_3[[t]]$. Assume an integral cocycle $Z$ has been gauged to zero in the two distinguished components of the first shallow site, as in §85.2. At the mate assume
$$
                       tF=\lambda f(T)\ell I,\quad f(T)\ne0 .
$$
Assume
$$
                   Z\bmod v=t^i U,\qquad 0\le i<\infty,          \tag{300}
$$
with $U$ a horizontal residual cocycle integral over $k[[t]]$ and $\ell I(U)|_{t=0}\ne0$ at the mate. In (300) the statement is on the actual cochain, including any local primitive data used in first comparisons, not just on its cohomology class. This forces $i\ge1$ by the shallow equation. Suppose in addition $3\mid i$. At a marker take the direction $I=Y,F=H$ with
$$
                       (\sigma-1) I(Z)=vF(Z)
$$
through three digits. A displacement of order at least two in $v$ in the operator on $I$ causes no change in the argument. With multiple markers the same proof applies to unit weights and their opposites, provided the derivative graph has the corresponding weights throughout. At the other controls assume homogeneous compatibility through the two digits used below.

Then there is no dual horizontal residual cocycle $V$ satisfying all of the following.
* Its marker equations in its own horizontal coordinate are $F(V)=-\partial I(V)$, in dual frames for the ordinary local pairings.
* At the shallow pair it has zero Frobenius and the pairing of $f(T)$ with $I(V)|_{t=0}$ at the mate is nonzero.
* Its other local contributions against the first-change cochain below vanish. It suffices to have the dual local conditions there. Use the ordinary dual pairing here, with the dual horizontal substitution $X\mapsto X^{-1}$.

To prove the assertion, work on $D_i=k[t]/t^i$. The reduction of $Z$ modulo $(v^2,t^i)$ uniquely has the form $vZ_1$ with $Z_1$ on $D_i$. Indeed $O_3/v^2$ has characteristic three, and $t^i$ is stable for $\sigma$ through these two digits, since $3\mid i$. Thus $Z_1$ is a genuine horizontal residual cocycle. At the first gauge site its distinguished Frobenius is zero. At the mate, before taking this reduction, write $\ell I(Z)=t C$ in $L$. Hence
$$
              F(Z_1)=\overline{\lambda/v}\, f(T)\,
                                  t^{i-1}(\ell I(U)|_{t=0}).
$$
At a marker $F(Z_1)=\partial I(Z_1)$. For this calculation use the relation before reducing modulo $t^i$: $\sigma(t^i)\equiv t^i\bmod v^3$ since the first two binomial coefficients are divisible by three, and $v_3(v)=1/2$. Thus the contribution from a lift of the $t^i$ term of the inertia vanishes after taking $(\sigma-1)/v$ and projecting modulo $(t^i,v^2)$. A term with displacement divisible by $v^2$ before division by $v$ also vanishes after this projection because the residual inertia is divisible by $t^i$.

Pair $Z_1$ with $V(X^{-1})$ over $D_i$ and take the coefficient of $X^0$ in the basis $1,X,\ldots,X^{i-1}$. This functional kills all $\partial$ derivatives and is nonzero on $t^{i-1}$, where its value is $(-1)^{i-1}$. Every marker contribution is a derivative, since $\partial g(X^{-1})=-(\partial g)(X^{-1})$ when the derivative is taken on the substituted function. At the first shallow site the Frobenius is assumed zero in all other components as in §85.2. The mate therefore gives the only nonzero local value, contradicting reciprocity. The proof uses the tame normalization of the ordinary local pairing, with no extra inertia cross term on these jets.

There are two important limitations. First, a dual test need only exist on $D_i$, but $i$ is not bounded in the statement. A single integral horizontal test provides all the required truncations. Second, one cannot simply declare a second tower with opposite marker weights while keeping the same horizontal and $h$ data. The difference of the two central cochains must be a global character with the prescribed local differences. For example, if that character times $T$ has the marker inertia $T_r$ and no other errors against $W$, then $E^*\beta T_r=0$, precluding surjectivity of $E$ on $W$. There is a simpler warning even for a formal dual: when the test $V$ can be chosen from the same single horizontal line and the mate inertia pairing is forced zero by the signs or by $\kappa$ reciprocity, the test supplies no contradiction.

## 97. A delayed third power and opposite marker graphs

The following criterion avoids a bound on the horizontal normalization by using **different** orders of vanishing of the two horizontal graphs. It requires a nonzero delayed pairing specified below, as well as a profile of the horizontal marker map. These are substantive hypotheses and the argument does not assert their simultaneous arithmetic realization.

### 97.1. Horizontal assumptions

Let $k=\mathbf F_3$, $R=k[[t]]$, $K=k((t))$, $X=1+t$, $s=t^3$, $\partial=X\,d/dt$. Assume the tall setup of §91. Work with a common marker-free old horizontal comparison of cochains on a fixed group, or with compatible finite comparisons including PT and boundary removal on each fixed jet. On the marker space $k^a$ take the signed symmetric form $\beta_s$ of §91. In applying the last PT test below we instead use the ordinary local coefficient pairings $\beta_q$ at the same places and the substitution $X\mapsto X^{-1}$ in the second cochain. Distinguishing the two pairings is essential.

Use a first shallow gauge as in §85.2, with $\ell$ its distinguished projection. On horizontal cochains with zero Frobenius at that place one may set $\ell I=0$ by subtracting a multiple of $d_x T/t$, provided it has zero marker readings and preserves all the other comparisons. This is an integral cochain and a boundary over $K$. At the delayed slots of inertia $X^{3e_q}$, $e_q$ a unit, this change does not affect the inertia at $t=0$, since $((1+t)^{3e_q}-1)/t$ is divisible by $t^2$. Assume the following data, in this horizontal gauge.

* There are integral lifts $P_1,\ldots,P_{a-1}$ with marker inertia zero and Frobenius matrix $E(t)$, a basis of the ordinary horizontal space over $K$. The reductions have independent classes modulo old boundaries and $k xT$. The matrix $E(t)$ has $a-2$ elementary valuations zero and one valuation one. Write $w_0$ for the ordinary first class of a nonzero coefficient vector spanning $\ker E(0)$.

* A primitive generator $u$ of the $\beta_s$-orthogonal of $E(t)$ has $b=\beta_s(u,u)$ of valuation $\nu$ with $\nu\equiv1\bmod3$. Thus the norm is nonzero. We may use $\nu=4$. Put $U=u(0)$ and require $U\notin\operatorname{im} E(0)$. Here $\operatorname{im} E(0)$ refers only to the given $a-1$ columns.
* There exists an integral loose cochain $Z_*$ with marker inertia $t u$, first class $D_*$ independent of the reductions of the $P_i$ modulo old boundaries and $k xT$, and marker Frobenius $F_*$ with $F_*(0)=U$. The inertia normalization is part of the sign convention. With the opposite sign the two graphs interchange, so the orientation on the actual scalar hull must be checked.
* Ordinary boundaries after residue adjustment are removable integrally. Concretely the old invariant space is just $kT$, $\ell(T)=1$, and the old action on the first shallow inertia is trivial. Then any boundary over $K$ whose cochain is integral and in this gauge has an integral primitive of zero projection. Indeed a primitive with a pole would have leading coefficient a nonzero multiple of $T$, impossible because the boundary has projected inertia zero and $\ell I(d_x C)=t\ell(C)$.

For the $Z_*$ hypothesis one can use the following finite criterion. The first ordinary space has dimension $a+2$ with basis the specified $a-1$ vectors, $xT$, $hT$, $D_*$, and the rank-two first obstruction has radical the first $a$ of these. Assume the ordinary dual tests through length $l$ are generated by the lifts of the radical, together with the two powers $t^{l-1}$ times the two remaining old tests, under the signed identification. This holds in the elementary complex with exactly the two simple pivots and the indicated lifts. Then $tu$ pairs to zero against the finite tests whenever the dual marker map on the lifted radical is $E$ together with the zero column. PT surjectivity and compatible choices by inverse limit give the required loose cochain with inertia $tu$.

Its first class modulo the radical is determined by the first obstruction equation. For example in the convention of §78, require $C_x(D_*,-)=E_{\mathrm{old}}^*\beta_r U$ and $E_{\mathrm{old}}D_*=U$, with the appropriate old local identifications. Then subtract lifts of the radical to arrange the desired first class. This criterion makes explicit the need for the condition on the normalized sign of $U$.

### 97.2. Computing the two orders

Use $Z_\pm$ with common marker inertia $bu$ and Frobenius $\pm\partial(bu)$. In the notation of §91 the existence and uniqueness of their classes over $K$ follow from $b=\beta_s(u,u)$. More explicitly,
$$
 Z_\pm=\frac b t Z_*+\sum_i z_{\pm,i} P_i,\qquad
 E z_\pm=\pm\partial(bu)-\frac b t F_* .                       \tag{301}
$$
The right side is in $\operatorname{im}_K E$ since $F_*$ is orthogonal to $u$ by self-pairing and $\beta_s(u,\partial(bu))=0$. Both sides here use the signed identification. The inverse of $E$ on its saturated image costs at most one power of $t$. In the plus equation the degree $\nu-1$ term cancels, since $\nu=1$ in $k$ and $F_*(0)=U$. Thus $z_+$ is divisible by $t^{\nu-1}$, and its coefficient there is a multiple of the chosen kernel vector of $E(0)$. In the minus equation the degree $\nu-1$ coefficient is a nonzero multiple of $U$. Its failure to lie in $\operatorname{im}E(0)$ forces $z_-$ to have order exactly $\nu-2$, again with leading coefficient in that kernel.

Assume $\nu\ge4$, so all these cochains are integral. Dividing each by the power of $t^3$ indicated below preserves its marker equation. With nonzero constants $a_+,a_-$ and some $c\in k$ this gives

$$
          W_+=Z_+/t^{\nu-1}=a_+D_*+c w_0+O(t),\qquad
          W_-=Z_-/t^{\nu-4}=t^2 a_- w_0+O(t^3).                 \tag{302}
$$
These leading equalities are on ordinary classes. On tame inertias with trivial old action they also hold for the actual leading readings. In particular $W_-$, with its factor $t^2$ retained, is a test for the opposite graph. Dividing it further by $t^2$ would destroy that test.

### 97.3. The delayed local test

Assume a scalar hull over $O_3[[t]]$ as in §85.2, with $H=\sigma$, $\sigma X=YX$. Suppose the integral cochain $Z$ in its first shallow gauge has nonzero residual horizontal class over $K$. For example this follows from upper readings which kill boundaries and whose span in this hull is not contained in $vL$. Assume the local hypotheses in §96 for the plus marker graph. At the selected delayed good places $q$ take
$$
           I_{\rm deck}=X^{3e_q},\qquad F_{\rm deck}=1,\qquad
           \rho(F)-1=\lambda f_q,\qquad 3\nmid e_q .
$$
The local tame equation on the hull is $(X^{3e_q}-1)F=\lambda f_q I$. It suffices to have this equation modulo higher terms with the same first division and the same integral divisibility. Write $\bar f_q$ for its residual matrix. The other places must give zero contributions to the PT test with $W_-(X^{-1})$ below. This includes arbitrary $X$-unit shallow places with old displacement divisible by $\lambda$, because their first-changed Frobenius is at order at least $i-1$ in the test below, whereas $W_-$ is divisible by $t^2$.

Assume
$$
\begin{split}
       \sum_q \bar e_q^{-1}
        \beta_q\big(\bar f_q I_q(D_*),I_q(w_0)\big)&\ne0,\\

       \sum_q \bar e_q^{-1}
        \beta_q\big(\bar f_q I_q(w_0),I_q(w_0)\big)&=0 .
\end{split}                                                       \tag{303}
$$
The second equality is automatic for split conjugate pairs with equal normalized weights, $\bar f_{cq}=-c\bar f_q c^{-1}$, and $w_0$ of definite sign in the conjugate frames. The first sum can then be nonzero only for opposite signs of $D_*,w_0$.

Under these assumptions the scalar hull is impossible, with **no assumption on the common index**. First, by §91 the residual class of $Z$ over $K$ is a $k((s))$ multiple of $W_+$. This multiple is integral: a pole would make a leading nonzero multiple of $D_*$ plus $w_0$ an old boundary modulo $xT$. More explicitly, the leading non-boundary coefficient of a horizontal coboundary of a Laurent primitive can only be an old coboundary or a multiple of $xT$ modulo such a coboundary, by stripping the leading invariant $T$. The gauge also removes such a possibility. Thus by a residual boundary subtraction with an integral lift, remove the difference of representatives. The residual cochain becomes
$$
              \bar Z=t^i g(s) W_+,\qquad i\equiv0\bmod3,\quad g(0)\ne0 .
$$
At each delayed place the coprimality of $\lambda$ and $X^{3e_q}-1$ in the hull implies that $f_q I_q(Z)$ is divisible by $X^{3e_q}-1$. Consequently $i\ne0$ by (303), and hence $i\ge3$.

Construct the genuine horizontal first-change cochain on $k[t]/t^i$ as in §96, by taking $Z$ modulo $(v^2,t^i)$ and dividing by $v$. Its marker equation is $F=\partial I$ and its delayed Frobenius has coefficient at $t^{i-3}$ equal to
$$
   \overline{\lambda/v}\,\bar e_q^{-1} g(0)
      \bar f_q I_q(a_+D_*+c w_0),
$$
with all earlier coefficients zero.

Now pair with $W_-(X^{-1})$ as in §96. This is an ordinary dual test on the *same* horizontal comparison. It requires no second tower. At the markers the two graph terms again sum to a derivative. The delayed local product is supported at $t^{i-1}$, since the leading power of $W_-(X^{-1})$ is $t^2$ with coefficient $a_- w_0$. The coefficient functional of §96 does not kill this power. The sum is nonzero by (303), a contradiction.

### 97.4. Remaining arithmetic restrictions

One linear arrangement for the two opposite signs in (302) is a physical space of dimension $a=21$ with $(12,9)$ signs. Let $W$ have signs $(12,11)$, the mobile $a-1$ space have signs $(10,10)$, with kernel $w_0$ negative, and $D_*,hT$ positive. The required $E(0)$ image then has signs $(10,9)$ and can be the orthogonal complement of a positive hyperbolic pair $T_r,U$. The first coefficient of the missing column can point along $U$, and the norm condition of order four would require steering higher coefficients. This is a linear profile only.

There is an extra sign problem if a second involution is used to protect all horizontal lifts. In the common arrangement with $\alpha=c\delta$ fixing $X$, negating $\lambda$ and acting with the same sign on $D_*,w_0$, an $\alpha$-symmetric delayed packet can force the first sum in (303) to vanish. One must check the arithmetic on the actual delayed displacements, not just on their residual first cochains. The same issue arises if the physical marker trace is not three. Thus (301)–(303) give a conditional contradiction and not a claimed realization for arbitrary surfaces.

## 98. Sign correction to the proposed delayed pairing

The last PT step in §§96–97 does **not** give a contradiction in the ordinary Weil pairing convention of §§78–79. The sign of the graph in the dual's own parameter there is wrong. This correction supersedes that assertion. The two formal orders in (301)–(302) remain valid conditional on their horizontal hypotheses.

Here is the check in the ordinary comparison. On the residual self-dual module the coefficient pairing is symmetric, so the cup pairing of two degree-one classes is alternating. At an unramified trivial-action marker the local contribution is, up to the same conventional sign,
$$
         \beta(I,F')-\beta(F,I').
$$
Let $I'=I_V(X^{-1})$. Then $\partial I'=-(\partial I_V)(X^{-1})$. In particular the **same** graph $F_V=\partial I_V$ gives $F'=-\partial I'$ and the local contribution is $-\partial\beta(I,I')$. The opposite graph gives $F'=\partial I'$ and the expression is instead
$$
        \partial\beta(I,I')-2\beta(\partial I,I').
$$
The last term need not have vanishing projection onto the $X^0$ summand. For instance take a single ordinary scalar coefficient, $I=X$, $I'=X^{-1}$. The projection of the expression is $-2$. In the signed identification the local pairing has a plus sign, but then there is **no** reciprocal substitution on the second horizontal coordinate. Once again the same derivative graph is the dual graph.

In particular the test with $W_-$ of §97.3 cannot isolate (303). With a $W_+$ test, the initial delayed product pairs the leading class with itself. A split conjugate pair with opposite signed Frobenius weights may give a nonzero cross pairing of opposite-sign classes as in (303), but the corresponding self pairing cancels. Replacing the old displacement $\lambda f$ by a nonzero central deck Frobenius has the same issue. Any first-change argument must account for this cancellation.

## 99. Scope of the tower calculations

The arguments in §§83–98 do not establish general termination. The tall Laurent and scalar-hull bounds require uniform finite comparisons on actual point lattices. The residual horizontal graph can have a line even under the tall rank assumptions (§91). The index-free low-orbit test (§89) has both an inert odd-rank obstruction and a self-dual parity obstruction in the configurations examined. The first-change delayed test fails by §98. In particular no result here proves that normalization can be removed in all cases, and none of these tower arguments should be used as a premise in a separate termination argument.
