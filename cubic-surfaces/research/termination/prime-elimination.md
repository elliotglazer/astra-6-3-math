> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Removing primes from a marked cubic twist

Research note, 26 December 2026. The argument applies to arbitrary smooth cubic surfaces over a number field. The conclusion about genuine termination is incomplete. Sections 1–3 give two obstructions to a literal transfer of lifts and points. Sections 4–7 bound both the number and locations of the primes for the simultaneous part of the descent coming from any fixed finite Galois quotient. Section 8 identifies what is still needed.

## 1. The marked class

Use the notation and geometric input of [the fivefold construction](../reductions/mastergeo.tex). Write $X/k$ for the smooth cubic $F=0$, $S_t$ for the Fano surface of lines on $F=t z^3$, $J_t$ for its Albanese and $T_t=\operatorname{Alb}^1(S_t)$. The deck transformation $\sigma$ fixes the branch lines. It satisfies $1+\sigma+\sigma^2=0$ on $J_t$. Write $\lambda=\sigma^2-\sigma=\sigma(\sigma-1)$, so $\lambda^2=-3$. The geometric kernel $M=J_t[\lambda]$ has the same Galois action for every $t$.

With $O$ the Albanese image of one geometric branch line, the cocycle $\eta(g)=gO-O$ lies in $M$ and is independent of $t$ under these identifications. Its image in $H^1(K,J_t)$ is the class of $T_t$ over any field $K$ under consideration. Call $(K,t)$ successful if $T_t(K)$ is nonempty. For $[K:k]\le 2$, success implies $X(k)\ne\varnothing$ by the degree-20 intersection in the fivefold construction and [Alexeev–Schreieder, Theorem 1.2](https://arxiv.org/abs/2609.15930). Conversely a rational point yields a triple-contact direction over an extension of degree at most two, hence a successful pair. In the case of an actual line on $X$ through the point over that extension one can take any scalar.

For Sections 2–3 we may enlarge $K$ by $\mu_3$, at cost at most two in degree. This preserves nonvanishing of $\eta$ in $H^1(K,M)$ by restriction and corestriction. A success after this enlargement still implies $X(k)\ne\varnothing$. We assume $\eta\ne0$, as otherwise the initial torsor is already trivial. Write $\mathcal O=\mathbb Z_3[\sigma]$ and use its residue field $\mathcal O/(\lambda)=\mathbb F_3$. A level-$m$ marked lift is a class in $H^1(K,J_t[\lambda^m])$ projecting to $\eta$ under multiplication by $\lambda^{m-1}$. The arguments below concern even lifts satisfying no local conditions. A point $P\in T_t(K)$ gives such a lift by choosing $b$ with $\lambda^{m-1}b=O-P$ and taking the class of $g b-b$.

## 2. A deleted prime is detected by every level above one

Let $t'$ be the proposed replacement, $A=J_{t'}$ and $u=t/t'$. Suppose that at a finite place $q\nmid 3$ the original $J_1$ has good reduction, the line field is unramified, $v_q(t')=0\bmod 3$ and $v_q(t)\ne0\bmod 3$. Then $A$ has good reduction at $q$ and $B=K(\sqrt[3]{u})$ is totally ramified there. Identify $J_t$ with $A$ over $B$ using a cube root. Put $V_m=A[\lambda^m]$ and let $\bar\eta_m$ be the image of $\eta$ in $H^1(B,V_m)$ by inclusion of the residual kernel.

**Proposition.** If $m\ge 2$ and $\eta$ has nonzero image in $H^1(K,V_m)$, no level-$m$ marked lift for $t$ restricts over $B$ to a level-$m$ marked lift for $t'$. This holds for every choice of cube root and also after multiplying one lift by any scalar in $\mathcal O$ congruent to one modulo $\lambda$.

Indeed, the image of $\eta$ in $H^1(K,V_m)$ is represented on the compositum of the line field with $K(V_m)$. This field is unramified at $q$, so is disjoint from $B$. Restriction preserves nonvanishing by inflation from the same finite quotient, giving $\bar\eta_m\ne0$. For the natural action of $\operatorname{Gal}(B/K)$ on $H^1(B,V_m)$ the restriction $c'$ of a target lift is invariant. The restriction $c$ of a source lift satisfies
$$
                  g c=\sigma^{\psi_u(g)} c ,
$$
where $\psi_u$ is the Kummer character of $u$ up to one fixed sign determined by the twist convention. This follows by writing the twisted action before restriction and using the invariance of a restricted class for that action. Since $(\sigma^e-1)/\lambda\equiv e\bmod\lambda$ for $e\in\mathbb F_3$ and $\lambda^{m-1}c=\bar\eta_m$,
$$
         \lambda^{m-2}(g-1)c=\psi_u(g)\bar\eta_m.
$$
For a generator the right side is nonzero, whereas the same operator kills $c'$. Changing the cube root acts by a deck power and leaves this identity unchanged.

There are two useful qualifications.

* If the nonvanishing assumption fails, $\eta$ is a coboundary of a point of $V_m$, so the target torsor already has a point, detected at finite torsion level. In particular, this exception is impossible whenever $t'$ ramifies at some good prime away from three and line ramification. There, a coboundary vector for $\eta$ would be fixed by scalar inertia and hence lie in $M$, contradicting $\eta\ne0$ in $H^1(K,M)$.
* For **lifts coming from actual points**, equality is impossible even in this exception. Let $P,Q$ be the two points viewed in the same torsor over $B$, and put $D=P-Q\in A(B)$. Equality of their level-$m$ classes implies
$$
          D\in\lambda^{m-1}A(B)+M(B).
$$
Indeed their difference is, up to sign, the image of the $\lambda^{m-1}$-Kummer class of $D$ under $A[\lambda^{m-1}]\hookrightarrow V_m$. The exact sequence with quotient $M$ identifies the kernel on $H^1$ with the Kummer images of $M(B)$. A lift $\tau$ of a generator from inertia at $q$ fixes $M$ and $O$, fixes $Q$, and acts on $P$ by $\sigma^e$ with $e\ne0$. Consequently
$$
             (\tau-1)D=(\sigma^e-1)(P-O)\in\lambda A(B).
$$
Its $\lambda$-Kummer class is a nonzero unit multiple of $\eta|_B$ up to sign, using the division point $((\sigma^e-1)/\lambda)(P-O)$. The class $\eta|_B$ in $H^1(B,M)$ is nonzero by the same disjointness argument. This is a contradiction.

These are restrictions on identifying the *same* lift over the field where the twists become isomorphic. They allow a new cohomology class with the same residual mark.

### Many twists and linear combinations

Let $U\subset K^\times/K^{\times3}$ be a finite-dimensional space of dimension $r$ on which the vector of valuations at good primes of $A$ away from three and line ramification is injective. Let $B=K(\sqrt[3]{U})$. The inertia groups at these primes span $\operatorname{Gal}(B/K)$ by Kummer duality, since a character annihilating all of them has zero valuation vector. Thus $B$ remains disjoint from the line and $V_m$ fields, and $\bar\eta_m\ne0$ under the same assumption as above.

Suppose lifts for any subset of the twists $t'u$, $u\in U$, restrict to $c_u\in H^1(B,V_m)$. In any relation $\sum_u a_u c_u=0$ with $a_u\in\mathcal O$, the residues $\bar a_u$ satisfy
$$
              \sum_u\bar a_u f(u)=0
        \quad\text{for every polynomial }f\text{ of degree }\le m-1
        \text{ on }\mathbb F_3^r .
$$
Apply $\lambda^{m-1-d}\prod_{j=1}^d(g_j-1)$ for $0\le d\le m-1$. Each term becomes $\bar a_u\prod_j\psi_u(g_j)\bar\eta_m$. The linear coordinates obtained this way span the dual of $U$, proving the assertion. For $m-1\ge2r$ the polynomials $\prod_j(1-(u_j-b_j)^2)$ separate every individual $b$. Hence **all** coefficients of a relation are divisible by $\lambda$. In particular no one of those restricted lifts is an integral linear combination of the others. This concerns integral operations at the specified depth. It gives no bound on the depth at which an individual twist fails.

There is a sharper statement allowing a loss of precision. Fix one index $u$ and choose $g_1,\ldots,g_s$ such that the vector of $\psi_u(g_j)$ differs from that for each other index present. One can take $s=r$, or $s=1$ when all sources ramify at the same prime omitted by the target, using its inertia generator. The operator
$$
     \prod_{j=1}^s
      \left(1+\sigma^{-\psi_u(g_j)}g_j
                  +\sigma^{-2\psi_u(g_j)}g_j^2\right)
$$
kills every other $c_v$ and multiplies $c_u$ by $3^s$, by $1+\sigma+\sigma^2=0$. As $\lambda^{m-1}c_u\ne0$ and $\lambda^m c_u=0$, this forces
$$
                  a_u\in\lambda^{\max(0,m-2s)}\mathcal O .
$$
In particular a proposed relation expressing $\lambda^a c_u$ by other lifts at depth $m$ is impossible when $m-a>2s$. This remains true with coefficients from the group ring since each group element acts by a specified scalar on each $c_v$. The trace argument itself needs only $\bar\eta_m\ne0$ over the common field. Independent good valuation vectors are one sufficient way to guarantee that hypothesis.

## 3. Rational maps and correspondences cannot perform this transfer

Let the source be a product of $T_{t_i}$ or $S_{t_i}$, and the target $T_{t'}$. Assume for each source factor there is a good prime where its scalar ramifies and the target scalar is unramified. The primes for different factors may coincide. Then every rational map over $K$ from the product to $T_{t'}$ is constant with value in $T_{t'}(K)$.

To see this, any homomorphism $J_{t_i}\to J_{t'}$ over $K$ is zero. At the indicated prime choose a Tate module of auxiliary residue characteristic different from that prime and from three. On the source an inertia element acts by $\sigma^e$, $e\ne0$, and on the target it acts trivially. Since $\sigma^e-1$ is an isogeny, equivariance forces the induced map to vanish. After base change and choices of origins a rational map to the torsor extends to a morphism by Weil's extension theorem for abelian varieties. Its homomorphism on Albanese varieties descends to $K$ and vanishes on each factor. The Albanese universal property now gives constancy, and descent gives the assertion about the value.

The same applies to the averaged image of a generically finite correspondence of degree $d$ prime to three. Over the generic point of the source take the sum of its images in the torsor of class $d[T_{t'}]$. This identifies with $T_{t'}$ after multiplying the sum by an integer $b$ with $bd=1\bmod 3$ and subtracting $(bd-1)O$ in affine coordinates. The construction descends since $3(gO-O)=0$. The resulting rational map is constant by the preceding paragraph. This also applies if the correspondence lands on the target Fano surface, by composing with its Albanese map. These statements leave open discrete arithmetic procedures depending on the input point.

## 4. Simultaneous transfer of all fixed residual classes and their primary pairings

Here return to the original $k$, allowing $\mu_3\not\subset k$. Fix any finite Galois $L/k$ containing the line field and $\mu_3$. Write $\chi$ for the cyclotomic sign, $A_0=J_t$, $A_1=J_t^\chi$, $M_i=M\otimes\chi^i$, and index modulo two. The two maps $\lambda_i:A_i\to A_{i+1}$ have kernels $M_i$. Let $C_i(K,t)$ be the corresponding Selmer groups, $s_i=\dim C_i$, and put
$$
 F_0=K\cap L,\qquad G=\operatorname{Gal}(L/F_0),\qquad
 I_i(K,t)=C_i(K,t)\cap H^1(G,M_i)
$$
using inflation. Let $\mathcal C_i$ be the primary alternating pairing on $C_i$ from the extension
$$
  0\longrightarrow M_{i+1}\longrightarrow A_{i+1}[3]
      \xrightarrow{\lambda_{i+1}} M_i\longrightarrow0
$$
with its Kummer conditions, as in [the primary comparison](../reductions/primary.tex). Let $\beta:M_i\otimes M_i\to\mathbb F_3$ be the invariant symmetric form used to identify $M_{i+1}$ with the dual of $M_i$.

**Finite replacement theorem.** Fix a finite set of old places of $k$. One can compute a larger finite set $\Sigma$ and a finite list of pairs $(K',t')$ with $[K':k]\le2$ such that for every pair $(K,t)$ with $[K:k]\le2$ one of the listed pairs has all of the following properties.

1. The degrees and intersections $F_0$ agree. The algebras $K\otimes k_v$ and $K'\otimes k_v$ at every $v\in\Sigma$ are isomorphic carrying the scalar classes modulo cubes to each other. When $K\subset L$, take $K'=K$.
2. Both spaces $I_i$ agree as subspaces of the indicated finite group cohomology. Both pairings $\mathcal C_i|_{I_i\times I_i}$ agree, entry by entry.
3. The parity of $s_0-s_1$ agrees. Given any bound $R$ for the number of primes of $K$ outside $\Sigma$ at which $v(t)\ne0\bmod3$, a version of the list preserves $s_0-s_1$ exactly on pairs satisfying that bound.
4. All newly chosen cubic ramification primes lie above distinct primes split in $K'/k$ in the quadratic case. Unless $K'$ is in a fixed finite exceptional list, the quadratic field can have just one ramified prime outside $\Sigma$, disjoint from these cubic primes. The finite lists therefore bound both the number and locations of the primes for these tests by computable functions of the input.

The construction works for a simultaneous finite collection of such isogeny pairs with the same cubic parameter, by taking the union of the finite data. In particular a decomposition of the fivefold is unnecessary. For the marked class this theorem preserves all first local Kummer conditions and every primary entry against the specified fixed-field Selmer classes. It does not assert that the full primary radical or the rank is preserved.

## 5. The Frobenius formula at an arbitrary new prime

We give the details since the formula at primes which do not split in $L$ is important. Outside a computable old set including three, all line ramification, and bad reduction of the untwisted pair, the local Kummer condition is unramified when $v(t)=0\bmod3$. Otherwise it is transverse to the unramified subgroup. Indeed the local quotient may be computed on three-primary torsion as residue characteristic differs from three. Scalar inertia then fixes exactly $M_j$ on $A_j[3^\infty]$. Thus its representatives on the target of $\lambda_i$ are precisely $M_{i+1}^{g}$, $g$ arithmetic Frobenius. A nonzero representative has no inertia-fixed preimage. Its Kummer image has nonzero inertia restriction as inertia acts trivially on the kernel. In particular an inflated cocycle $x$ belongs to the condition at such a ramified place exactly when
$$
                         x(g)\in(g-1)M_i .
$$
This is the transversality calculation in [the initial scalar construction](../reductions/general.tex).

For each possible $F_0$ and each pair of inflated cocycles $x,y$ of the same grade which can both lie in $I_i$, choose on the absolute Galois group of $F_0$ a primitive
$$
                    dP=\beta(x\cup y),\qquad P\in C^1(F_0,\mathbb F_3).
$$
The cup vanishes locally over $K$. At places containing $\mu_3$ this follows from the self-duality of the local Kummer image after identifying the two grades. At the other places $H^2(K_w,\mathbb F_3)=0$ by local duality. Restricting to $K(\mu_3)$, Brauer injectivity and transfer give global vanishing, and restriction from $F_0$ to $K$ is injective on this $H^2$ since the degree divides two. Equivalently, one can first discard pairs with nonzero cup on $F_0$ by the same finite local test over $F_0(\mu_3)$. At unramified places outside three the cup of unramified cocycles is zero, so only finitely many local tests are needed.

Take a fixed cochain lift $N$ of $x$ in the untwisted middle module by a vector-space section. Choose $R\in C^2(F_0,\mu_3)$ satisfying $dR=(d_1N)\cup y$, using $3$-cohomological dimension two. Pairings into $\mu_3$ are implicit. Use additive cochains and normalize $a_t$, a fixed nonzero multiple of the Kummer cocycle of $t$, so the change of the action on the middle module is the shear with parameter $a_t$. Then
$$
    d_tN=d_1N+a_t\cup x,\qquad
    d(R-a_t\cup P)=(d_tN)\cup y .
$$
These identities use the fixed coefficient identification $M_{i+1}=M_i\otimes\chi$ for the shear. With a local Kummer lift $N_{v,t}$ of $x$ the summand of the primary pairing is, with the same convention throughout,
$$
       \operatorname{inv}_v\big((N-N_{v,t})\cup y-R+a_t\cup P\big).
$$
This is the cochain construction of [Morgan–Smith, Definition 3.2 and Section 6.1](https://arxiv.org/abs/2103.08530). At old places the summand is unchanged under matching local data. For instance changing the local scalar cocycle by $d b_0$ changes the local lift by $-b_0 x$ under the corresponding identification and changes the summand cochain by $d(b_0 P)$. Changing the local Kummer lift of the same projected cocycle has zero effect by duality. At unramified good places of all the data the summand vanishes using unramified lifts.

Choose a single finite Galois extension $E/k$ containing $L$ and carrying all these cochains, including the middle actions, for all possible $F_0$, both grades and all surviving pairs. Enlarge $\Sigma$ to include its ramification and the places specified above. This is effective in principle. All the cochains are continuous with finite coefficients, the cup tests can be done using local Brauer invariants, and when a primitive exists one can find it by enumerating finite Galois quotients and checking the cochain equations on finite groups.

Consider a ramified scalar at a prime of $K$ outside $\Sigma$. Write $g$ for Frobenius in $\operatorname{Gal}(EK/K)$ and use the natural injection into $\operatorname{Gal}(E/F_0)$. For $x,y\in I_i$ there exist $b,c\in M_i$ with $x(g)=(g-1)b$ and $y(g)=(g-1)c$. Thus $x=db$, $y=dc$ on the entire local group. Take $N_{v,t}=d_t\widetilde b$ for a lift of $b$ to the middle module. This is a Kummer lift of the zero local class. Subtracting the unramified closed two-cochain $(N-d_1\widetilde b)\cup y-R$ leaves
$$
                       a_t\cup(P-\beta(b,y)).
$$
The second factor is an unramified character locally, by $dP=\beta(x\cup y)$. Thus the summand equals a fixed nonzero convention factor times
$$
                   v(t)\,W_{xy}(g),\qquad
           W_{xy}(g)=P(g)-\beta\big(b,y(g)\big).
$$
The factor is uniform by the local reciprocity pairing of a Kummer class with an unramified character normalized on arithmetic Frobenius. No choice of a cube root of unity in the residue field is needed.

Changing $b$ by a $g$-fixed element has no effect since $y(g)=(g-1)c$. The reading is conjugacy invariant. Indeed for $g'=hgh^{-1}$ take $b'=h b-x(h)$. The cocycle identities give $x(g')=(g'-1)b'$ and $y(g')=h y(g)+(1-g')y(h)$. The formula $P(st)=P(s)+P(t)-\beta(x(s),s y(t))$ gives
$$
 P(g')-P(g)=-\beta(x(h),h y(g))+\beta(x(g'),g' y(h)).
$$
Expanding $\beta(b',y(g'))-\beta(b,y(g))$ gives exactly the same expression. Hence all these matrices require only the old local data, the set of conjugacy classes occupied by ramified primes and the total valuation modulo three in each class.

## 6. Compressing and relocating the primes

If $K\subset E$, keep that field. Otherwise $K/k$ is quadratic disjoint from $E$. For each possible collection of its local quadratic algebras at $\Sigma$, choose one $K'$ disjoint from $E$ with those same local algebras. Here is a way to use just one new quadratic prime. Choose $d\in k^\times$ with the desired local square classes by weak approximation. In the elementary ray quotient of exponent two with the old local units cut down to squares, choose a single prime outside $\Sigma$ with the same class as the ideal of $d$ away from $\Sigma$. This is possible by class field theory and Chebotarev. Equality of the two classes gives a scalar with the desired old square classes and odd valuation only at that prime away from $\Sigma$. Its quadratic extension is disjoint from $E$ by ramification. Include all places above two in $\Sigma$. This checks the claimed construction, including the case of split algebras at every old place.

In both cases we have the same group
$$
                  \Gamma=\operatorname{Gal}(EK/K)
                         =\operatorname{Gal}(EK'/K')
$$
by restriction to $E$. When $K$ varies, $F_0=k$ and the old cochains come from $k$, so their restrictions can be matched over the isomorphic local algebras. When $K$ is fixed retain the labels of its places. Record all old local cube classes of $t$.

For either field $H=K,K'$ let $\Sigma_H$ denote the places over $\Sigma$ and use the elementary abelian quotient
$$
 R_H=
 \mathbb A_H^\times\big/
 \left(H^\times\mathbb A_H^{\times3}
                   \prod_{v\notin\Sigma_H}\mathcal O_v^\times\right).
$$
Use additive notation. Write $r_H$ for the negative of the class of the idèle supported at the old places with the prescribed local scalars, and $[q]\in R_H$ for the class of a uniformizer at $q\notin\Sigma_H$. A set of valuations $e_q\bmod3$ is realized with these old data if and only if
$$
                       \sum_q e_q[q]=r_H.
$$
This follows directly from the quotient. Put $\Gamma_3=\Gamma^{\mathrm{ab}}/3$. The intersection of the class field of $R_H$ with $EH$ is precisely the field belonging to $\Gamma_3$. Indeed that subextension has exponent three and is unramified off $\Sigma_H$, and every subextension of the intersection has those properties. Accordingly there is a quotient $\pi_H:R_H\to\Gamma_3$, and the values $\pi_K(r_K)$ and $\pi_{K'}(r_{K'})$ agree. They are computed by local reciprocity in the common extension at the matching old places. In the moving case the extension of exponent three is obtained by base change from $E/k$, and compatibility with the local norm makes the equality explicit.

Suppose a finite list of conjugacy classes of $\Gamma$, with repetitions and weights $e_j=1$ or $-1$, is nonempty. There exist primes of $K'$ with those classes and those weights giving the prescribed old data if and only if
$$
             \sum_j e_j[g_j]=\pi_{K'}(r_{K'})\quad\text{in }\Gamma_3.
$$
For sufficiency first choose arbitrary lifts $r_j\in R_{K'}$ of the images $[g_j]$. The error in the full ray equality belongs to $\ker\pi_{K'}$ and can be absorbed by modifying just one $r_j$, since $e_j$ is a unit. For each $j$ the compatible pair $g_j,r_j$ is an element of the Galois group of the compositum over $K'$, by the intersection just proved. Chebotarev supplies the required prime. One may require distinct underlying primes of $k$ split in $K'$ and outside any prescribed finite set. Indeed extend the chosen automorphism to a normal closure over $k$ while fixing $K'$, and select a place giving that element. The underlying prime splits in $K'/k$. Finally the ray equality supplies the global scalar. This step also explains why the first formulation in terms of the quotient $\Gamma_3$ needs at least one occupied position.

For each conjugacy class occupied by the original scalar, keep its total weight modulo three. To preserve parity as well, use either two positions for an originally even positive count, or one or three positions for an originally odd count. With signs $1,-1$, two positions realize every residue, and three positions allow total zero for an odd count. Thus at most $3|\operatorname{Conj}(\Gamma)|$ positions suffice. If a bound $R$ is given and the original count is at most $R$, instead keep all the signs and counts unchanged. If the original list was empty, insert two identity positions with opposite weights. These have no effect on inflated conditions, pairing entries, or the dimension difference below. The quotient equality holds in all cases since it held for the original scalar and the old projected idèle classes agree. The new primes can in particular avoid the auxiliary quadratic prime.

There are only finitely many field choices, local scalar classes and lists to consider. All fields, quotients and primes are computable by ordinary finite arithmetic with number fields and search using Chebotarev for the proven nonempty choices. One can simply enumerate scalars until the prescribed valuations modulo three and local classes occur. The maxima over this finite list are genuine computable location bounds. Their possible size is not relevant to termination.

## 7. What exactly is preserved

The transversality criterion in Section 5 depends on the occupied classes and the old local data. Identity positions impose no conditions. Consequently the entire subspaces $I_i$ are preserved. The formula for $W_{xy}$ then preserves both restricted pairings, including all linear combinations. At an old place every local condition for the same twist is carried across by the local isomorphism. At a good ramified place where the original Frobenius fixed a branch line, the new Frobenius fixes a line too. Such a line supplies an actual local point and compatible local lifts to every level. These local choices impose no global compatibility by themselves.

By the Poitou–Tate dimension formula for dual Selmer structures, $s_0-s_1$ is the sum of the difference of the two global invariant dimensions and the local terms $\dim L_{0,v}(t)-\dim M_0^{G_v}$, with the same archimedean conventions. The old terms and the global invariants agree. Unramified good terms are zero. A scalar-ramified new prime contributes
$$
                     \dim M_1^g-\dim M_0^g ,
$$
as follows from the calculation on local torsion. This vanishes at the identity. Hence the parity or the exact difference is preserved as claimed. This proves the finite replacement theorem.

For $k=\mathbb Q$, the bounded-support construction and its conductor refinement give a computable bound with multiplicity for a genuine witness if $X(\mathbb Q)$ is nonempty. For the bounded version one can take twice the rational-prime bound for the number of primes in the quadratic field and enlarge $\Sigma$ as needed. A necessary finite test for success is therefore that some pair on the list has $\eta\in I_0$ and $\mathcal C_0(\eta,I_0)=0$. Even without a supplied support bound the parity version already gives this necessary test. The project also constructs first affine lifts under a Brauer hypothesis by [a different argument](../reductions/basejoint.tex). The replacement theorem concerns transport of arbitrary fixed-field data.

## 8. The missing implication for termination

For a fixed finite list of fields and finite allowed ramification sets the scalar classes form a computable finite set, via units and ideal classes modulo cubes. For each fixed pair one can use [effective descent on a chosen twist](../../verification/sources/effective.md). In particular, assuming finiteness of the three-primary Tate–Shafarevich group, simultaneous search for a point and a failure of finite lifting terminates. The number-field abelian-variety finiteness theorem is covered by [Sutherland's report on the independent checks of the Lean exports](https://math.mit.edu/~drew/openai-bsd/index.html). This note uses that input only for the fixed-pair termination statement and has not replayed the formal proof.

With that fixed-pair input, the existence of a computable bound on the prime locations of **some successful pair** whenever a surface is soluble is equivalent to decidability of solubility. In one direction, bounded quadratic ramification gives finitely many quadratic extensions by the square-class computation, followed by the cubic computation just described. In the other, a decision algorithm permits returning a trivial bound for an insoluble surface and enumerating a point and its direction on a soluble one. A recursion bounding the next prime by a computable function of the surface and the preceding choices, with a computable depth bound, would likewise give a finite branching search.

The finite replacement in Sections 4–7 controls $I_i$ for a fixed $L$. A new Selmer class ramified at a newly selected good prime need not come from $L$. Its pairing with $\eta$ is absent from the recorded matrices. Even equality of the two full primary radicals would still leave the higher lifts to control. Sections 2–3 show why a recursion requiring identical lifts after untwisting, an integral linear transfer among a bounded-dimensional family at all depths, or a universal rational transfer of points faces an intrinsic obstruction. They do not preclude constructing fresh lifts by other means. I have no proof that a successful pair can be replaced by a successful member of a computably bounded list.
