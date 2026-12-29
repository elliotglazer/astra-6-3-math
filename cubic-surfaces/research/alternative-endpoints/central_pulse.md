> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2362–2731*

## 39. Invariant lifts at the root via the exact characteristic-nine image

This calculation returns to **no** additional mixed Frobenius, as in [e8-parity §§167–168](../antecedents/e8-parity.md). It is independent of the extra mixed probes of §§34–35, the hidden-splitting requirement of §37 and the cyclic test of §38. The idea is to lift many reductions invariant by the **whole** three-generator group through $\lambda^2$. For these reductions an ordinary first obstruction on the root field is available. In contrast, a first obstruction evaluated over an h-field of large degree may vanish for degree reasons.

### 39.1. Input and the exact kernel

Take the case of [scalar_geometric_escape §138](../antecedents/scalar_geometric_escape.md) with both primitive X orientations, a single horizontal order n tending to infinity, and simultaneous realization of all fixed central orders d along the sequence. Take $\lambda^2=-3$. Use the **image** $\mathcal M$ of the simultaneous compact integral point dual in the product of the fixed-d characteristic-nine Laurent targets
\[
             \prod_d L_d,\qquad
           L_d\text{ free over }(O_d/3)[[t]][1/t].
\]
Here the target images of the original compact quotients are taken before the displayed localization, so that each factor image is compact, with its quotient topology. Equivalently project a compact fixed-d factor modulo 3 and divide out its t-power torsion. This has the same image inside the Laurent factor. Give $\mathcal M$ the resulting compact topology. Assume the fixed-d projections span $L_d$ after inverting t. We need transfer of finite simultaneous quotients as in §136.1 there, with X,Y,H preserved, and the actual Kummer and cochain hypotheses there and in [decision-product §§91–96,100](../antecedents/decision-product.md). No lift to an infinite Heisenberg extension of the number field is required. In particular the finite deck presentations and period tests must be the actual ones.

Put
\[
 R=k[[t,v]],\quad A=k[[N,v]],\quad D=k[[X,Y,H]],\quad
 P=\mathcal M/\lambda\mathcal M,\qquad C=\lambda\mathcal M.
\]
Here D denotes the completed group algebra of the pro-three Heisenberg group, $N=H-1$, $t=X-1$, $v=Y-1$. Use the shallow X section and the all-translate quotient
\[
      K=\overline{\sum_i H^i\ker(t:P\to P)},\qquad
                 K'=K+\sum_{j=1}^u k[[N]]e_{H,j}.
\]
Assume P finitely generated over D, as follows from a uniform full-group generator estimate. Assume the earlier sharp upper and visible lower hypotheses with $r=2m+1$. More precisely use the bound $\mu_R(P/K')\le r$ via the finite head tests, and the two-digit comparison and tensor hypotheses of [diagonal-head §§1–3](../antecedents/diagonal-head.md) on C once finite over R, giving rank at least r and $N^2=0$ on the generalized one-primary at $v=0$. All probes except the markers have normalized tower Frobenius one. No R-finiteness of P is assumed.


Every translated t is invertible on every Laurent target, and on its reduction. Thus $K'$ maps to zero under $P\to C$ induced by multiplication by $\lambda$, by the section identities and the exact product definition. By compact Nakayama C is finite over R. Each $L_d/\lambda$ is identified by $\lambda$ with $\lambda L_d$ since the Laurent target is flat over $\mathcal O/3$. Thus the C projections retain the required two central digits and all generating readings after t inversion. The assumed lower and upper bounds give
\[
         P/K'\ \simeq\ C\ \simeq R^r,\qquad
                      \mathcal M[\lambda]/C=K'.               \tag{CP39}
\]
In particular $N^2=0$ on $C/vC$. Indeed the visible rank already exhausts r and $C/vC$ has no t-torsion. Hence with $\mathfrak m=(t,v,N)$ one has
\[
                         \dim_k C/\mathfrak m C\ge m+1 .
\]
We have used individual Laurent flatness only. The compact $\mathcal M$ itself may be far from flat over $\mathcal O/3$.

### 39.2. No vertical torsion in K

Unlike on P, t is injective on $\mathcal M$ by its construction. For $z\in K$ with $v^a z=0$, lift z to $\hat z\in\mathcal M[\lambda]$. We have $tK\subset vK$. In particular $t^a z\in v^a K$ and is killed by $v^a$. The v-power torsion of K has bounded exponent by noetherianity over D, so **increase a to that exponent** before using this argument. It follows that $t^a z=0$. Then
\[
                t^a\hat z,\ v^a\hat z\in C .
\]
Regularity of $t^a,v^a$ on the free C gives a common primitive $c\in C$ for these two elements. The equality $t^a\hat z=t^a c$ implies $\hat z=c$, hence $z=0$. This rules out all v-power torsion in K.

By [scalar_geometric_escape §136.3](../antecedents/scalar_geometric_escape.md) K is now A-free, on l generators killed by t. In particular it is isomorphic to a direct sum of l copies of the left D-module $D/Dt$. The quotient $K'/K$ is a quotient of $k[[N]]^u$, with t and v acting by zero. It is torsion-free over $k[[N]]$. Indeed if $z\in K'$ and $N^a z\in K$, then $v z\in K$ and $N^a(vz)\in v K$. Regularity on K gives $vz\in vK$. The difference $z-z_0$ for suitable $z_0\in K$ is killed by v and t sends it into K. Since K has no v-torsion, t kills the difference too, and $\ker t\subset K$. Write $h\le u$ for the rank of $K'/K$. Consequently
\[
                     \dim_k\operatorname{Tor}_1^D(k,K')
                              \le l+2h .                      \tag{CP40}
\]
Here $D/Dt$ has a presentation with one relation, and $k[[N]]$ has presentation with the two relations t,v.


### 39.3. Bounding l by the shallow readings

Use the integral cocycle $q=vp-\kappa\cup\hat e_Y+\tau K_{\rm cen}$ of [decision-product §100.1](../antecedents/decision-product.md), reducing it on P. $K_{\rm cen}$ denotes the central insertion there. On upper evaluations it gives $vp$ exactly. At X-only shallow places with inertia X the residual rows $q(F)$ are killed by t by the tame identity. Allow several such places, normalizing inertia by a unit power or deck conjugation. Denote the total number of their residual coordinates by p for this count. Put U equal to their D-span. It is an A-module generated by at most p elements and lies in K.

Require the pure condition at every other mixed place on q. For example if $I=X^a H^b Y^j$ with a a unit, normalized tower F one, and old F one modulo 3, the integral tame identity gives $q(F)=0$ on every Laurent target. Indeed $I^d=X^{ad}$ there and $X^{ad}-1$ is a unit after inverting t, since modulo the nilpotent ideal $(v)$ it has t-order d. This uses the tame norm coefficient one on the selected summands. Other old residual types need their own check.

Assume the marker-relaxed dual presentation of §36 for these conditions after killing U. Only R-finiteness of its cycle module is needed. The proof of §36 works with no other relaxed mixed positions, using p there equal to zero. Evaluating its cycles on q modulo U gives an R-finite image containing the image of $vP$ by saturated upper generation. Thus $vK/(vK\cap U)$ is finite over R. On this quotient t sends everything into v times the quotient. Its reduction modulo v therefore has finite dimension over k. As it is finite over A, its A-rank is zero. This proves
\[
                             l\le p .                         \tag{CP41}
\]


### 39.4. Two versus three invariant generators

Put $K_\lambda=\mathcal M[\lambda]$, so there are exact sequences
\[
 0\to C\to K_\lambda\to K'\to0,\qquad
 0\to K_\lambda\to\mathcal M\xrightarrow{\lambda} C\to0 .
\]
For the commuting pair t,v the map
\[
             C/(t,v)C\longrightarrow\mathcal M/(t,v)\mathcal M
\]
has a kernel generated by at most $l+2h$ elements **over** $k[[N]]$. Indeed the second sequence gives an injection of the $(t,v)$-coinvariants of $K_\lambda$ into those of $\mathcal M$ since $C$ is R-free. Thus the only cost is the image of $\operatorname{Tor}_1^R(k,K')$ in $C/(t,v)C$. On each $D/Dt$ summand the Tor group is the t-kernel modulo v and is cyclic over $k[[N]]$ by the Koszul resolution. On each $k[[N]]$ quotient summand it is free of rank two over that ring, with H acting by the usual triangular action on the two Koszul variables, isomorphic to two regular copies. Consequently the safe count for this argument is $l+2h$. Since $N^2=0$ on the target, its image has k-dimension at most $2(l+2h)$.

Thus all but bounded codimension of the t,v head admit lifts into $\mathcal O/3$ fixed by X,Y. To see the lifting assertion, on the image of C inside any of these coinvariant quotients prescribe the map to $\lambda\mathcal O/3$ given by the functional. Extend continuously by elementary divisors, first taking a finite quotient that retains the specified finite subspace. Then the lifted evaluation reduces to the given head functional, via the identification by multiplication by $\lambda$. Transfer to the original finite modules is as in §136 there.


For the full group one has the additional obstruction (also flagged independently by automorphic_bounds). The possible kernel of
\[
                  C/\mathfrak m C\longrightarrow
                            \mathcal M/\mathfrak m\mathcal M
\]
includes a contribution from $H_1(G,C)=\ker(N:C/(t,v)C\to C/(t,v)C)$, where $G=\langle X,Y,H\rangle$. This identity follows by taking coinvariants first under X,Y, since the higher Tor groups vanish there, and then using the two-term resolution for $k[[N]]$. To obtain the estimate directly, the first short exact sequence above costs at most $l+2h$ on full coinvariants by (CP40). In the second sequence a lift of an element of $\ker N$ can acquire a displacement by N in the coinvariants of $K_\lambda$ for X,Y. One must then take this element modulo N. This map to the full coinvariants of $K_\lambda$ can have large rank even in the flat case.

Indeed in the abstract ring $S=(\mathcal O/3)[[t,v]]$ take $\mathcal M=S^r$, with the usual X,Y and $H=(1+\lambda B)\sigma$ for an invertible constant B. Here $K'=0$, C is free, $NC\subset vC$, and every root invariant reduction of the t,v head can have nonzero H obstruction. This is also compatible with exact Laurent detection at fixed central orders at the level of these modules. Take $1+v=\xi_d$ primitive of order d on each factor, reduce coefficients modulo 3, and invert t. $H^d=1$ there. The maps detect S jointly since for $b=d/3$ the relation $\lambda=v^b$ times a unit separates an arbitrary fixed finite list of coefficients from their $\lambda$ multiples for large b. This illustration has rank r on the Laurent factors rather than one if $r>1$ and does not satisfy the ordinary root cochain inputs. It explains why flatness and the formal order relation alone do not bound the missing map.


### 39.5. What a rank bound on the H obstruction would give

Let $R_H$ be the k-rank of the connecting map
\[
        H_1(G,C)\longrightarrow (K_\lambda)_G .
\]
Then at least $m+1-p-2u-R_H$ independent root reductions admit invariant lifts through $\lambda^2$ by §§39.2–4. The following conditional application makes explicit the scale needed. Use the following local hypotheses in addition to the foregoing compact and arithmetic hypotheses.

* At the shallow X places the selected primary reductions are killed by $\lambda$ and the same section is X-equivariant. More precisely require every selected head lifted through the finite system to have representative with zero primary reduction at these places and their translates. This follows from the all-translate condition of scalar_geometric_escape §136.2 at these shallow X places. At other mixed places use unit x-inertia, normalized tower Frobenius one and old Frobenius one through $\lambda^4$. The selected primary reductions there are killed by $\lambda^2$, by the $\Phi_n$ argument in §34.1 (raising X to any unit power causes no change).
* Use m marker coordinates. On each marker good summand take old Frobenius $1+\lambda f\bmod\lambda^2$ and residual Tate norm one. Let j be the sum of the dimensions of the kernels of f. Other summands contribute no local readings. Assume all old controls not among the mixed supports and markers split in the tower where necessary, so the descended Kummers satisfy the fixed local conditions through $\lambda^2$.
* The root ordinary first space W (pure at the mixed places and unramified at the markers) has dimension $m+1+3u$. Let the first obstruction for lifting W through $\lambda^2$ with these conditions have rank a when paired against the subspace of dual ordinary tests **strict** at the markers. In this rank statement it suffices that the resulting a independent tests vanish on all first classes with lifts allowed arbitrary second marker inertia. This is the usual orthogonality by compact reciprocity against tests zero at those places.

For the indicated invariant lifts, take the actual section over the selected point lattice. Its errors vanish on the reductions since $K'$ is killed and $e_X=0$. Hence actual invariance holds modulo $\lambda^2$. The obstruction to correcting the divisions to a crossed homomorphism is in $H^2(G_i,T)$ for the finite deck group. Use the three generators, three power relations and three commutators of the finite Heisenberg group as in diagonal-head §4. This costs at most $6u$. Concretely choose free point divisions by $\lambda^2$ of the group differences and lift them to actual points. For each relation the required equality already holds on free points, and its failure on actual points is T-valued and linear in the initial lift. The division exists on actual points by the section condition. Thus imposing the six zero readings gives a true crossed homomorphism. One may take linear combinations of a list of lifts using fixed representatives of constants in k because the relations have values killed by $\lambda$.


The corrected Kummer now descends over the root with coefficients in the second old kernel. At a shallow X place the primary reduction is zero. At a deep mixed place a division through the required two steps reduces to a point killed by $\lambda^4$, hence fixed by old Frobenius. Thus the normalized Frobenius readings vanish since the correction on deck one is zero. At a marker with old unramified coefficients the inertia reading of the first class is killed by f by tameness of the lifted class (the norm is one modulo 3). Killing these readings costs at most j. Restriction to the top field and saturation imply independence of the remaining first classes. Thus
\[
                    m+1-p-8u-R_H-j\le m+1+3u-a ,
 \qquad\text{or}\qquad
                       R_H\ge a-p-11u-j .                     \tag{CP42}
\]
This yields a lower bound on the H connecting map, **not** a contradiction. In particular the dimension of the strict test subspace alone does not guarantee one.

There is a structural reason for caution. In a horizontal model write
\[
           N I=0,\qquad NP=B I,\qquad B=-\Omega^{-1}E^\top\beta
\]
on the first head with P of size $m+1$ and I of size m. Suppose the ordinary pairing $\Omega$ is nonsingular. A possible first lift has $N I=\lambda f I$ and
\[
                      N P=B I+\lambda\Omega^{-1}C_\lambda P.
\]
On invariant first functionals with $I=0$, the condition for an invariant lift in this model includes
\[
             C_\lambda P\ \in\ \operatorname{im}E^\top .
\]
Thus the very same restriction to $\ker E$ that gives strict dual tests also occurs in the obstruction to H-invariance. Choosing a high-rank first obstruction alone will not separate these two effects. This model is only an explanation of the missing implication. It makes no claim of a lift satisfying all other constraints.


## 40. The remaining issue with the hidden-sector splitting argument

Take p individual mixed components of slopes $a=\pm1$, normalized F of deck image $Y^\ell$ for a fixed three-power $\ell\ge3$. Use the free relaxed frame M of §36, of rank $r+p$. Write $M_0=M/(t,v)M$. The following criterion is purely conditional on the actual comparison matrices and pairing.

Suppose over $k((t))$ at $v=0$ the two nonprimary sectors are exactly the scalars $H=X^{\pm1}$ with total dimension p. Suppose a list U of p local columns in $M/vM$ spans them generically and is independent on $M_0$. Suppose the image of U in $M_0/NM_0$ has dimension at most u. Then an H-stable saturated kernel B supported wholly on these two sectors generically at $v=0$, if split by an integral H-equivariant projector, has rank at most u. Indeed $B/vB$ is contained in the span of U by saturation of that span over $k[[t]]$. On reduction modulo t, N therefore kills B. The direct summand property injects $B/(t,v)B$ into $M_0/NM_0$, proving the assertion.

For example the dimension assumption follows if the image of U in the h-axis degree-one module of §36.1 is in the N-image of **lifted** classes there, since the kernel of that comparison has dimension u. This requires the ordinary evaluation test, including the scalars and the actual end-map corrections. Nondegenerate hidden sectors with the indicated expansion are candidates for obtaining the projector by §37.

There are two separate obstacles.

1. Full rank $r+p$ in the Kummer image would leave zero kernel. The elementary upper for relaxing the p mixed readings need not save even one class beyond $r+p$. In particular an extra switch from pure to unramified over the full h-field, considered together with the marker switch, cannot count $h'T$ as two independent batches of test columns. The joint crossing space of those columns has dimension at most u.
2. A rational kernel must actually be produced. Even if the exact diagonal image is defined in a product of the Laurent Gauss modules, completion along v after t inversion can create a formal kernel. Inverting t in the source followed by completion does not in general preserve the product injection. Excluding a nonrational hidden kernel by the projector argument would require an independent theorem.


### 40.1. An exact diagonal with a formal kernel

The second issue persists even with both mate sectors, exact characteristic-nine targets, and a nondegenerate invariant tensor. Here is a module construction illustrating the issue only. It does not impose the marker operator or the Kummer realization.

Let $F=k((t)), X=1+t, Y=1+v$ with $\sigma X=XY$ and c inverting X,Y. On $F[[v]]$ there are unique solutions
\[
           X\sigma f_+-f_+=1,\qquad X^{-1}\sigma f_--f_-=1 ,
\]
by recursion since the two constant operators are multiplication by $t,-t/X$ respectively. They are exchanged by c. Neither is rational over $R=k[[t,v]]$. Indeed the finite divisor of poles of a rational solution would be $\sigma$-stable, by the equations. The height-one argument of §37 permits only v, where there is no pole. Integrality over R is contradicted at $v=0$.

The four elements $1,f_+,f_-,f_+f_-$ are linearly independent over $\operatorname{Frac}R$. If $f_-=a+b f_+$ then $\sigma b=X^2 b$ by coefficient comparison. A nonzero rational b is impossible by comparison of the leading v-coefficient. If $f_+f_-=a+b f_++c_0 f_-$, applying $\sigma$ gives $\sigma b=X(b+1)$, also impossible by the pole argument. In the latter argument a v-pole cannot occur since a negative leading v-coefficient would satisfy $b_0=X b_0$.

Consequently their R-span is free of rank four, stable under H acting by $\sigma$ and under c. Write its abstract basis as $e_0,e_+,e_-,e_3$. It has the nondegenerate H-invariant symmetric tensor
\[
                 e_+\odot e_- - e_0\odot e_3 .
\]
Indeed $H e_\pm=X^{\mp1}(e_\pm+e_0)$ and $H e_3=e_3+e_++e_-+e_0$. Multiplying the tensor by any odd power of $Y-Y^{-1}$ makes it c-negative. After reduction at v the two hidden scalars are $X^{-1}, X$ and the remaining eigenvalues are 1.


Lift the identical formulas to $(\mathcal O/3)[[t,v]]$, first solving the two recursions over $k((t))[[v]]$ using the constant field $k\subset\mathcal O/3$. Specialize at $Y=\xi_d$ modulo 3, for unbounded $d=3^a$, viewing the coefficients in the rank-one Laurent modules of §39. This is well defined since $(\xi_d-1)^{2d/3}=0$ there and only finitely many Laurent coefficients occur for each d. It preserves all operations. In particular $H^d=1$ and each projected span after inverting t is the full module, since it contains 1.

The simultaneous characteristic-nine map is injective. Reduction modulo $\lambda$ at all d first shows every coefficient of a proposed relation zero modulo $\lambda$ by the four-element independence over R, since these reductions detect series through unbounded powers $v^{d/3}$. For a relation with coefficients divisible by $\lambda$, use the flatness of each target over $\mathcal O/3$ to repeat the same argument on the divided coefficients modulo $\lambda$. Nevertheless after taking the residual v-adic completion with t inverted, the rank-four source maps onto the single scalar line with a three-dimensional formal kernel. Thus even H-compatibility, c and the invariant tensor do not by themselves give the denominator statement. It would be necessary to use a further property such as nonvanishing of the tensor on the scalar line or a restriction on the visible primary. Here the displayed tensor vanishes when mapped to that line.


A nonzero tensor image at some v-order is still insufficient. Use the fourth column $f_+f_-+1$ instead. All independence and action formulas persist, while the tensor image is now a nonzero constant before the odd-power scaling. This does not produce a c-negative tensor with a nonzero **order-zero** scalar coefficient. A proof using the signed visible line could therefore be stronger than the general splitting argument.


## 41. Exact Gauss quotients even with a nonzero odd leading norm

Here is a sharper illustration of what can and cannot be deduced from the primary and denominator inputs. It is a rank-three module construction, independent of any individual surface. It adapts the axis computation of [exchange_split (444)](exchange_split.md) to the ramified marker metric and full translation. I use symmetric forms on modules, dual to the symmetric tensors in the primary calculation.

Put $x=X-X^{-1},\ \omega=Y-Y^{-1}$, $R=k[[t,v]]$, $\sigma X=YX$, $\sigma Y=Y$. Start integrally over $\mathcal O[[t,v]]$ with constant basis $p,q,i$, and let c invert X,Y, act on the coefficients by conjugation and fix $p,i$ while negating q. The form B has
\[
             B(p,q)=1,\qquad B(i,i)=\omega
\]
and other entries zero apart from symmetry. In particular B is c-negative. Put
\[
 Dp=i,\qquad Dq=x i,\qquad Di=-\omega(xp+q),\qquad
              A=(1+D/2)(1-D/2)^{-1},\qquad H=A\sigma .
\]
Since D is B-skew and commutes with c, H preserves B and commutes with c. Its coefficient matrix has determinant one. On the horizontal axis modulo 3 one has $N p=i,\ Nq=x i,\ Ni=0$ at $v=0$. The operator $N^2/\omega$ on the line spanned by i reduces to $-2x$. The ordinary quotient has form the hyperbolic plane, and the strict line is $k((t))(q-xp)$ of norm $-2x$, of t-order one. The inverse tensor has a single pole on $i\otimes i$ and a regular ordinary part. These facts include the full-rank and scalar nondegeneracy tests for one marker and an irreducible degree-one pole operator. They make no assertion about the large prescribed arithmetic table.


### 41.1. Integral maps at every central order

Take $Y=\xi_d$ primitive of order $d=3^a\ge9$ and $O_d=\mathcal O[\xi_d]$. In the quadratic ramified extension with $\pi^2=\omega$ put $j=i/\pi$. The metric $B_0$ in the basis $p,q,j$ has $B_0(j,j)=1$ and the same hyperbolic plane. Here $D=\pi D_0$ with
\[
      D_0 p=j,\qquad D_0q=xj,\qquad D_0j=-xp-q,\qquad
                        D_0^3=-2x D_0.
\]
Translation $\sigma$ fixes $\pi$ and $\sigma-1$ raises $\pi$-order by at least two on the integral power series. Thus $(H-1)/\pi$ is integral there, reducing to $D_0$. In this basis $G=H^d$ is linear, and
\[
  G=1+\pi^d D_0^d\bmod\pi^{d+1},\qquad
  (G-G^{-1})/\pi^d=2(-2x)^{(d-1)/2}D_0\bmod\pi .
\]
Indeed the intermediate binomials contain 3 of $\pi$-order $4d/3$. The power $D_0^d$ here is computed after reduction, where $(H-1)/\pi$ acts by $D_0$.

Identify a $B_0$-skew operator W with a vector z by contraction of the standard volume form against z giving the alternating matrix $B_0 W$. This commutes with determinant-one isometries. For $W=(G-G^{-1})/\pi^d$ we have $A\sigma(W)A^{-1}=W$ by commutation with H. Thus $Hz=z$. Its leading vector is a nonzero constant times
\[
                     (-2x)^{(d-1)/2}(q-xp).
\]
The vector is integral in the **original** basis over $O_d[[t]]$. Indeed under $\pi\mapsto-\pi$ the matrix W is sent to $-J W J$ with $J=\operatorname{diag}(1,1,-1)$. The minus cancels the determinant sign of J under the volume identification. Hence the first two coordinates of z belong to $O_d[[t]]$ and the j coordinate belongs to $\pi O_d[[t]]$. We may average for the c-sign of its leading ordinary coordinates since c commutes with H on the original module. This does not change those leading coordinates.


The map $f_d=B(z,-)$ therefore intertwines H with the scalar translation and is c-compatible with the corresponding sign. Modulo $\omega$ its entries are
\[
                 s_d(1,-x,0),\qquad
           s_d=\text{unit constant}\cdot(-2x)^{(d-1)/2}.
\]
Consequently after reducing modulo 3 or $\lambda$ and inverting t the map surjects onto a rank-one Laurent target with $H^d=1$. Its scalar value on the inverse tensor, after removing $s_d^2$ in the leading comparison, is $-2x$. The first unnormalized scalar value has order d, consistent with translation invariance.

### 41.2. Simultaneous injectivity

We prove that the residual rank-three R-module injects into the product of the rank-one Laurent targets modulo $\lambda$. Suppose otherwise and let B' be the intersection with $R^3$ of the rational span of its nonzero kernel. This is an H-stable saturated submodule. Every element of B' has zero leading image at all sufficiently large d. Indeed a fixed nonzero scalar denominator in R becomes $v^a$ times a unit in $k((t))[[v]]$ for some finite a, so clearing the denominator loses at most a digits modulo $v^{d/3}$.

Let $B'_0$ be the horizontal specialization over $k((t))$ of this saturated submodule. It has dimension equal to its rank by saturation at the prime $(v)$. The leading maps give
\[
                B'_0\subset\langle xp+q,i\rangle .
\]
In rank one the N-action forces the line i since $N(xp+q)=2x i$. But on such a saturated line the N-action maps into v times the line over $k((t))[[v]]$, so $N^2$ maps into $v^2$ times it. This contradicts the nonzero operator $N^2/\omega$ on i. The latter is well-defined on horizontal lifts since $N^2=0$ on the entire residue.

In rank two the B-orthogonal complement over the fraction field gives a rational H-stable line. Its horizontal reduction, after taking a primitive generator at $(v)$, has nonzero ordinary component proportional to $q-xp$. Indeed take lifts $z_1=xp+q+O(v)$ and $z_2=i+O(v)$ in B'. The first orthogonality equation forces the ordinary component into that line. The second equation divided by $\omega$ determines the i coefficient from the ordinary component with a unit pivot. This also shows the restriction to B' is generically nondegenerate.


Choose a rational generator y of this line in $R^3$, primitive at every height-one prime by dividing out its gcd. Then $Hy=a y$ with $a\in R^\times$, since H preserves primitivity. Thus
\[
                   \sigma B(y,y)=a^2 B(y,y).
\]
The only possible divisor on the left and right is supported at v by §37. The norm has nonzero reduction modulo v by the ordinary component just computed, hence must be a unit. However that reduction is $-2x$ times a square in $k[[t]]$, impossible. This rules out the kernel.

The same maps modulo 3 detect the full rank-three $(\mathcal O/3)[[t,v]]$ module by the two-step argument of §40.1. These maps thus satisfy joint injectivity even before forming a quotient by any residual torsion. They have compatible nondegenerate marker metric, nonzero signed leading norm of odd order on the scalar representative, and the exact orders of the translations. In particular these requirements alone do not force the normalized powers $s_d$ to have bounded order or give a contradiction between full primary rank and rank-one scalar specializations. The construction does not contain the integral torsion section, saturation of a Mordell–Weil lattice, the old Galois comparison or a Kummer generation statement for actual points.


## 42. The same construction for an arbitrary irreducible marker matrix

The degree-one restriction at the start of §41 can be removed. This gives a general obstruction to proving the required contradiction solely from the sharp horizontal data, signed metric, and the faithful simultaneous maps to fixed-d Laurent modules.

Let P and I be constant free modules over $k[[x]]$ of ranks $m+1,m$, with c acting semilinearly by $x\mapsto-x$ and by constant involutions on bases. Take a constant nonsingular symmetric c-negative form C on P and a constant nonsingular symmetric c-positive form $\beta$ on I. Let $E:P\to I$ be a c-equivariant matrix over $k[[x]]$, $E^\dagger=C^{-1}E^\top\beta$, and assume
\[
                    K=EE^\dagger
\]
is invertible and has irreducible characteristic polynomial over $k((x))$. Then E is surjective there, $\operatorname{im}E^\dagger$ is nondegenerate, and its orthogonal complement $\ker E$ is a nondegenerate line. If m is odd its norm has odd x-order on a primitive vector, since c is negative on the form and one can take a signed generator of the line over the DVR. More generally the nondegenerate signed conclusion already forces $m+1$ even. A varying unimodular symmetric c-negative matrix C can be made constant here. Starting with its reduction, at each order solve the congruence correction by half the current error times the inverse leading matrix with the appropriate sign. The corrections commute with c by the common sign of the forms and converge in $k[[x]]$.

Lift the constant signed forms to the unramified integer coefficients, in signed bases, and lift E preserving its entry parities. Use the same variables $x=X-X^{-1},\ \omega=Y-Y^{-1}$ as in §41. Put
\[
 B=C\oplus\omega\beta,\qquad
        D=\begin{pmatrix}0&-\omega E^\dagger\\ E&0\end{pmatrix},
 \qquad H=(1+D/2)(1-D/2)^{-1}\sigma .
\]
This is integral, preserves B semilinearly and commutes with c. On the residue modulo v, N sends $p\mapsto E p$ and kills I. On I the operator $N^2/\omega$ reduces to $-K$. Also the P component of $N/\omega$ on lifts of I is $-E^\dagger$, independent of the lift. Up to the uniform sign and scaling of the central odd variable, these are the full horizontal operator data. For a row generator convention the matrix from P to I is transposed, with the ordinary metric inverted correspondingly.


### 42.1. Pfaffian axis at fixed d

Divide the basis of I by $\pi$ where $\pi^2=\omega$. Then $B_0=C\oplus\beta$ is constant and $D=\pi D_0$ with off-diagonal blocks $-E^\dagger,E$. The calculation of §41 gives
\[
              W=(H^d-H^{-d})/\pi^d\equiv 2D_0^d\bmod\pi .
\]
The numerator is linear at $Y=\xi_d$ and the quotient is integral in the rescaled basis. Its leading matrix has rank $2m$ over $k((x))$. For the alternating matrix $B_0 W$ form the column of its signed principal Pfaffians of size $2m$. This is the integral divided exterior power construction, so no invertibility of $m!$ is needed. Congruence by an invertible matrix acts on the column by the inverse matrix times its determinant. This identity follows over characteristic zero by volume contraction and then integrally by the polynomial identity for minors. In particular the resulting column z is fixed by H. The parity calculation of §41 still gives $z\mapsto J z$ under $\pi\mapsto-\pi$ with $J=\operatorname{diag}(1_P,-1_I)$. Indeed the minus on W contributes $(-1)^m$, canceled by $\det J$. Thus z is integral in the original basis.

The leading ordinary vector is, up to a nonzero constant,
\[
              \det(-K)^{(d-1)/2}\, e_E ,
\]
where $e_E$ is the signed column of maximal minors of E. To see this, $D_0^d$ has lower-left block $(-K)^{(d-1)/2}E$, and the upper-right block is determined by skewness. Only removal of an ordinary index can leave a nonzero balanced principal Pfaffian. It is the determinant of the remaining square off-diagonal block up to sign. The ordinary vector spans $\ker E$ at the generic point. We may average z under c in the corresponding sign as before. The resulting maps $B(z,-)$ have the same equivariance and rank-one Laurent surjectivity as in §41, and their normalized leading scalar norms are nonzero of odd order.


### 42.2. Faithfulness

Let Z be the saturation of the joint residual kernel as in §41.2 and $Z_0$ its generic horizontal residue. If nonzero then
\[
                       0\ne Z_0\subset I\oplus\operatorname{im}E^\dagger .
\]
Consequently $Z_0\cap I\ne0$, by applying N and using the injectivity of E on $\operatorname{im}E^\dagger$. Since Z is saturated, this intersection is stable under $N^2/\omega$ on I, and irreducibility forces $I\subset Z_0$. Applying $N/\omega$ to lifts of I now forces $\operatorname{im}E^\dagger\subset Z_0$ as well. Indeed N kills the leading I terms, and division gives elements of the saturated space. Hence Z has rank $2m$. As before its rational orthogonal complement is a line whose primitive generator y has nonzero ordinary component in $\ker E$ modulo v. One sees this by dividing the orthogonality equations to the lifted I columns by $\omega$ and using the unit matrix $\beta$ on the I components. The reduction of $B(y,y)$ is nonzero of odd t-order. Taking a generator primitive over R gives the same divisor contradiction as in §41.2. Thus Z is zero. Faithfulness modulo 3 follows as before.

There is even a convenient nonzero normalization of the leading scalar. The identity
\[
                 C(e_E,e_E)=\det C\,\det K/\det\beta
\]
is the complementary minor identity for the Gram determinant of E. Hence the unnormalized leading scalar on the Pfaffian quotient is proportional to $\det(-K)^d$, which is translation-invariant in the required leading reduction. In particular an argument excluding all such simultaneous integral module data must require a hypothesis beyond these horizontal matrices, symmetry, pole, joint faithfulness and the characteristic-nine Laurent targets. The construction gives no Kummer or local Galois realization and does not disprove any arithmetic statement.


### 42.3. Adding the first H obstruction

The example also accommodates the large connecting map of §39.5. Use $\bar\lambda=-\lambda$, and take constant matrices L on P and M on I skew for $C,\beta$ respectively and odd under the corresponding c-involutions, lifted over the integer coefficients in signed bases. Replace D by
\[
                       D+\lambda\operatorname{diag}(L,M).
\]
This still gives a c-compatible B-isometry by Cayley transformation. The calculation with $\pi$ is unchanged at leading order since $\lambda$ has $\pi$-order $2d/3$. The off-diagonal sign under $\pi\mapsto-\pi$ used in the proof of integrality also remains unchanged. Thus the exact same faithfulness and fixed-order statements hold, and the first horizontal data are identical.

Take $\mathcal M=((\mathcal O/3)[[t,v]])^{2m+1}$ with this action. Let $E_0=E\bmod t$ and use $V=P_k\oplus I_k$ after setting $t=v=\lambda=0$. Then $NV=\operatorname{im}E_0\subset I_k$, and $\ker N=\ker E_0\oplus I_k$. Since this module is flat and free in t,v, the H connecting map from §39.5 is exactly
\[
 \ker E_0\oplus I_k \longrightarrow P_k\oplus(I_k/\operatorname{im}E_0),
                 \qquad (p,i)\longmapsto (Lp,[Mi]).
\]
Indeed work after t,v coinvariants. On the source $D$ kills the leading vector modulo $\lambda$ there. In the Cayley correction $N=D(1-D/2)^{-1}$ the quadratic term contributes at order $\lambda$ only through the image of the leading D and higher powers contribute zero. Restriction to $\ker E_0$ of the P-component detects the prescribed alternating pairing $C L$.


For example $CL$ may be any alternating form supported on equal c-signs, since $C$ exchanges the signs. Take a maximal alternating form on each sign separately. The kernel of L has dimension at most two. It follows that this connecting map has rank at least $\dim\ker E_0-2$, even with $M=0$. This directly answers the concern whether joint rank-one Laurent detection and the signed operator data could bound the H term of §39.5 uniformly, as the delay dimension increases. The answer is negative under just those inputs.

For the row convention $N P_{\rm rows}=B_{\rm row} I_{\rm rows}$ with $B_{\rm row}=-C_h^{-1}E_{\rm row}^{\top}\beta_{\rm row}$, take here $C=C_h^{-1},\ \beta=\beta_{\rm row}^{-1}$ and $E=B_{\rm row}^{\top}$. Then $-E^\dagger=E_{\rm row}^{\top}$. One may use $\omega=(Y-Y^{-1})/2$ throughout to normalize the first v-order exactly. The complementary minor formula and odd-order argument are unchanged.


## 43. Attaching the torsion-section identities to §42

The elementary residual section identities and the exact first integral crossing do not exclude this example either. Keep the faithful characteristic-nine product above and write $L$ for the free rank-$2m+1$ module of §42. Let $C=\lambda L$ and identify C with $L/\lambda$ by multiplication. Take u columns $b_j$ in L, independent on the closed fibre and obeying
\[
                    N b_j\bmod\lambda\ \in\ (t,v)(L/\lambda).
\]
One may for instance take chosen independent I columns. In the following display work with one column b and $s=XY-1$. Choose $A\in L$ such that $N b+v(A-b)$ is divisible by s modulo $\lambda$. This is possible since $(s,v)=(t,v)$. Inside the product of the characteristic-nine Laurent targets form
\[
              \hat e_X=0,\qquad
              \hat e_Y=-\lambda b/t,\qquad
              \hat e_H=\lambda(b/t+A)/s .
\]
These divisions make sense since t and s are units there. Define $\mathcal M$ to be the compact span of L and all D-translates of the added elements. More explicitly the D-action on the new vectors is continuous through the images in every fixed-d target. In fact the H-translates there are a finite list, and the span with integral power series coefficients stays inside an integral t-lattice after a bounded denominator for each d. Thus the image of the corresponding finite sum of compact coefficient modules is compact, including simultaneously over all d.

One has $\lambda\mathcal M=\lambda L=C$. Directly,
\[
  t\hat e_Y=-\lambda b,\quad s\hat e_H=-\hat e_Y+\lambda A,\qquad
  v\hat e_H-N\hat e_Y
     =\lambda\big(N b+v(A-b)\big)/s\in\lambda L.
\]
For the last claim reduce the numerator modulo $\lambda$ before multiplying by $\lambda$ in the Laurent targets. Thus the residual e entries are a cocycle with the X-equivariant section convention, and the exact divided crossings b survive independently on C. Indeed the three displayed identities are precisely the commutation relations for the crossed homomorphism defined on $X,Y,H$. Continuous extension follows by first taking finite continuous quotients, where the semidirect product with the finite coefficient group is a finite three-group for the prescribed deck images. The three relations present the pro-three Heisenberg group by ordered normal forms.


For c-compatibility take $b_j$ of residual sign $-\epsilon_j$ on the closed fibre, where $\epsilon_j$ is the corresponding sign of T. One can impose the sign by averaging. To avoid any closure assumption under c in the construction, first allow also the c-translates of the added columns, then take only the averaged generators and L in the final span. Namely average $\hat e_H$ with $\epsilon_j c\hat e_H$ and $\hat e_Y$ with $-\epsilon_j Y c\hat e_Y$. The second term in this latter average has the same shape $-\lambda b'/t$ with $b'=-\epsilon_j XY c b$. The three identities survive with the averaged b, a modified A and the corresponding modified final numerator in $\lambda L$, since the residual group relations are carried into themselves. One can also see this by applying c directly to the displayed equations and using $c(s)=-s/(XY)$. The crossing heads are unchanged. The resulting span is c-stable.

Write $P=\mathcal M/C$. Since $L/\lambda$ is R-free and the new elements are killed by $\lambda$, the kernel of $P\to C$ is generated by the added classes. It is exactly $K'$ in §39. Indeed $\ker t$ maps to zero and the added classes lie in $K'$. Moreover
\[
                            K=A^u,\qquad K'/K=k[[N]]^u .
\]
To see this, §39.2 applies to this compact model. If a nonzero constant combination of the $e_H$ belonged to K up to an N-power, then $vN^a e_H=N^{a+1}e_Y$ for that combination forces $e_Y\in vK$, since K is A-free. Write $e_Y=v z$ with $z\in K$, $tz=0$. Lift z to $\hat z\in\mathcal M[\lambda]$. Then $t\hat z\in C$, and $t\hat e_Y\in(v,t)C$ by lifting the equality. This contradicts the independent crossing head.


More generally a relation $\sum_j a_j(N)e_{H,j}\in K$ with power series coefficients gives $\sum_j a_j(N)e_{Y,j}\in vK$ in exactly the same way. In the t-killed free basis of K the $e_{Y,j}$ have coordinates in $k[[v]]$ by the fixed-field calculation of scalar_geometric_escape §136.3. Comparing each N coefficient modulo v therefore gives a forbidden nonzero constant combination if there is any nonzero relation. This proves the second isomorphism. The A-span of the displayed Y and H classes is already D-stable by the residual identities. Modulo the A-span of the Y classes it is generated by the H classes with v acting by zero. The second isomorphism thus implies that K is the A-span of the Y classes. They are independent since their coordinate columns modulo v are independent by the same crossing argument.

This also preserves the possible large H obstruction. In fact $K_\lambda$ in §39 contains $C$ and its full coinvariant image loses dimension at most $3u$ by (CP40). The connecting classes computed on L in §42.3 map to those of $\mathcal M$ by naturality of the two extensions with common quotient C. The rank loss is therefore at most $3u$. None of these constructions imposes local Kummer realization at a place or constructs free finite point lattices over the number field. They show that even the crossing, residual section and simultaneous Laurent module conditions by themselves leave the connecting map uncontrolled.


## 44. Finite integral lattice tests for the construction

There is a finite version of §§42–43 for the unperturbed D of §42. Here the purpose is to check whether integral gluing and the finite power relations alone preclude that module obstruction. This section still makes **no** claim of a point realization.

Take a finite nonempty list of central orders $d\ge9$ with largest order e, and $n$ a power of three divisible by $e^2$. Use the free $\mathcal O$-modules
\[
        R_{d,n}=O_d[[t]]/(\Phi_n(X)),\qquad X=1+t,\quad Y=\xi_d .
\]
Translation $H=\sigma$ preserves the quotient since $d\mid n/3$. Use c with the sign of the scalar target in §41.1. Take the product of these rings and extend scalars to the fraction field of $\mathcal O$. Every $t,s=XY-1$ is invertible there since the X order exceeds d. Give this finite-dimensional space the lattice generated over the finite deck group algebra by

* the simultaneous images of the original integral free module under the maps of §42.1, evaluated in $R_{d,n}$, and
* the columns $\hat e_Y,\hat e_H$ of §43 evaluated by the same formulas in the rational factors.

Choose the $b_j$ from I, signed and independent with the indicated signs. In the unperturbed module $N b_j\in v L$ integrally on the original free module (use here its integral lift). Thus one can choose A so that $N b_j+v(A-b_j)$ vanishes identically, and use the averaging of §43 to make the classes c-compatible. All the residual cocycle identities hold integrally up to $\lambda$ times lattice elements. The averaged identities follow directly by applying c to these equalities. The action on the lattice is the indicated semilinear action, with no scalar normalization varying over the relative X factors at a fixed d.


In fact $v\hat e_H=N\hat e_Y$ holds exactly and is preserved by the indicated averaging since $c(v)=-v/Y$. The periods $[e]_Y\hat e_Y$ and $[e]_H\hat e_H$ both vanish integrally. The former is zero on the rational central factors, and the latter follows from the exact commutation equation since v is invertible in the rational factors. The X period is zero by $\hat e_X=0$. Thus the residual cocycle defines an actual integral extension of the dual lattice of the form $\widetilde B=B\oplus T$, with action in the chosen section given by the residual crossed homomorphism, and the X-equivariant section required in §39. Since $t\hat e_Y=-\lambda b$, the divided crossings are precisely the chosen simultaneous columns, with the signs adjusted by the averaging. This calculation still works with the perturbation of §42.3 on the ordinary block L, provided the perturbation on I is zero. Then the columns from I still have N-images divisible by v integrally.

For each fixed list and sufficiently large n the lattice has full rational span. Indeed the first list projects to a nonzero functional on every rational factor. Choose a coordinate with nonzero leading reduction modulo $\xi_d-1$, of t-order h. At a primitive X root, for n sufficiently large the term of that order dominates every lower-order term divisible by $\xi_d-1$ and every higher-order term. This holds simultaneously over the finite list. The commuting X,Y algebra separates the rational factors, so rational generation follows. In particular all relative X orientations occur with their expected multiplicities.


For precision, every finite continuous test of the characteristic-nine simultaneous image in §43 is dominated by projections to a finite list of these Laurent targets at finite t-precision. At each such d multiply by $\Delta_d^2=(X^d-1)^2$ before truncation. This clears both denominators of the added elements integrally and commutes with deck actions, since $Y^d=1$. The scalar $\Delta_d$ is invertible on the Laurent target modulo 3, and multiplication by its square is a homeomorphism there. Thus it suffices to test integral rows after this multiplication, modulo $3,t^a$ for a sufficiently large fixed a. One can use further powers of $\Delta_d$ for the neighborhoods when deck-stability is desired.

For large n, $\Phi_n(1+t)\equiv t^{\varphi(n)}\bmod3$ vanishes modulo $3,t^a$. Every integral relation of the finite lattice therefore gives zero on the chosen test after projection, clearing the denominators and then reducing. It follows that the test factors through the finite lattice, with all the distinguished generators preserved, and is onto when the original test is onto. This verifies the finite transfer in the indicated direction. There is no assertion about realization of arbitrary Kummer evaluations as restrictions of actual Galois classes.

Thus the absence of a bound on $R_H$ from the module conditions is not an artifact of having forgotten the finite two-orientation lattice. A successful bound would need a further feature of the global point or local Kummer inputs.
