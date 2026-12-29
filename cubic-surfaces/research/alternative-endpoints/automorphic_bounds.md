> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2767–3001*

## 47. The threshold is attained on actual points under the hypotheses of §46

There is a simpler and stronger conclusion about the remaining gap in §46. Consider the relative norm kernel. Its first Selmer bound and the assumed rational character supply force equality. Consequently in this threshold-one configuration even the global point interpretation of the singleton and long block presents no further obstruction. The argument assumes the special pair (84), full positions and split controls of §46.1, the local depth of §41.2, $W=k xT+k\kappa T$ and one nonzero rational direction at every nontrivial primitive character. The last is the only rank lower input to this argument. It can be supplied by signed parity and finiteness as in §40 when the arithmetic hypotheses there hold.

### 47.1. The integral relative variety

Write
\[
        A_{\rm rel}=\ker(\operatorname{Res}_{L/K} A\to A)
\]
for the kernel of the sum map. This is connected, since over a splitting field it is the kernel of the sum on $A^n$. The completed K-points are the norm-zero points by flat completion of the finitely generated point groups. Let $\mathcal R=O[X]/([n]_X)$, with rank $\ell=n-1$ over O. The Tate module of the relative variety is obtained by applying the contragredient permutation action to
\[
          \operatorname{Hom}_O(\mathcal R,\Lambda),
\]
where $\Lambda$ is the old Tate module. Indeed a functional on the full permutation module lies in the sum kernel exactly when it vanishes on the norm. Thus the first kernel is $M_\ell$ of §46.1. One can identify it as a module over the upper signed base K using the perfect pairing
\[
                   (a,b)\longmapsto [u^{\ell-1}]\big(a\,\iota b\big),
                      \qquad \iota(u)=-u .
\]


In this display the first argument is the input polynomial of the functional and the second its coefficient in $M_\ell$. The action on a functional y is $(g y)(a)=g_{\rm old} y(X^{-\theta(g)}a)$. The leading map $e:M_\ell\to M$ is evaluation on
\[
                        P(t)=([n]_X-n)/t ,
\]
since $P(t)=u^{\ell-1}$ modulo $\lambda$ on $\mathcal R$. We use this identification over K without identifying the two c actions on the top coefficient of the pairing.

An actual norm-zero point R gives an equivariant map from the permutation coefficient ring to the upper points by sending 1 to R. For a local or global Kummer cocycle evaluated on a polynomial a choose an O-linear division map Q sending a to a $\lambda$-division of $aR$. Then the cocycle is
\[
                  q(g)(a)=gQ(X^{-\theta(g)}a)-Q(a).             \tag{90}
\]
It is enough to choose divisions on an O-basis. For completed points at good places away from three the same formula on primary reductions computes the local class, since the residual torsion and its unramified action identify by good reduction. The full and special positions have full decomposition group, so that a single selected local point R there lies over the indicated local cyclic extension.

### 47.2. Local first conditions of the norm kernel

At a full X position the local class from (90) has zero normalized Frobenius. Indeed the residue of R is killed by n, so all its divisions are fixed by the stipulated deep old Frobenius. Thus the leading class lies in the pure condition.

At a special place write $G=1+\lambda^2 D$ and $d=n/3$. Put $V_0=\rho(Q(1))$, of order dividing $\lambda^{2a+1}$. For any polynomial a the values $\rho Q(a)$ and $a(G)V_0$ differ by at most first torsion, since they divide the same point. This assertion also holds for Laurent polynomials and we will use it only after applying the old displacement or n.


Using $tP=-n$ in $\mathcal R$, the leading Frobenius and inertia are
\[
\begin{aligned}
 e q(F)&=(G-1)\rho Q(P)+n G\rho Q(X^{-1})
                        =[n]_G V_0,\\
 e q(I)&=n\,\rho Q\!\left(\sum_{b=1}^{d} X^{-b}\right)
                        =n\sum_{b=1}^{d}G^{-b}V_0=0 .
\end{aligned}                                                    \tag{91}
\]
The last geometric sum gains $2(a-1)$ digits, so the product annihilates $V_0$. Thus the leading condition is unramified. The leading map is an isomorphism from the special local Kummer condition to the entire unramified first condition. Indeed any residue in $\Lambda/\lambda^{2a}$ is available since $G^d-1$ is $\lambda^{2a}$ times an invertible operator and $[n]_G$ annihilates the resulting local primary group. Such a point is norm zero in the primary completion. Varying $V_0$ in (91) therefore gives every first value. The dimension of the local Kummer condition is m by equality of kernel and cokernel sizes on a finite group, since the invariants of $M_\ell$ here have dimension m.

At full positions the leading map is likewise an isomorphism onto the pure condition. Every local residue killed by n occurs, and the formula $e q(I)=n V_0$ follows from $X^{-1}P-P=nX^{-1}$, this time with X acting trivially on reduction. The same dimension count applies. All other local conditions have the leading property and the usual unramified or split description of §46.1. At good unramified positions this uses good reduction of the relative variety, which is a product after an unramified extension.


### 47.3. A sharp Selmer bound

Write $\mathscr S_j$ for the groups with the deck inflation local conditions of §46.1, and $\mathscr S_{\rm rel}$ for the ordinary $\lambda$-Selmer group of $A_{\rm rel}$. The leading images in both cases lie in W. We show
\[
                \dim_k\mathscr S_j\le j+1,\qquad
                \dim_k\mathscr S_{\rm rel}\le \ell+1=n.           \tag{92}
\]
Use $0\to M_{j-1}\xrightarrow{u}M_j\xrightarrow{e}M\to0$. A class in the kernel of the leading map on $\mathscr S_j$ has a global preimage with coefficients in $M_{j-1}$. This preimage belongs to $\mathscr S_{j-1}$. At the full and special places the original local class is zero, since the deck inflation condition projects injectively under e. The kernel on local first cohomology is the connecting image of the local invariants of M. These classes are deck inflations by the triviality of the old residual action. At other places the assertion follows from restriction to inertia for unramified conditions and direct coefficient splitting at split controls. Exactly the same proof applies to the leading kernel of $\mathscr S_{\rm rel}$ at $j=\ell$, by the two local isomorphisms of §47.2. In the latter argument the preimage is still in $\mathscr S_{\ell-1}$.

The map from $\mathscr S_{j-1}$ into the ambient global first cohomology with $M_j$ has kernel of dimension at least one. Indeed the global connecting class of T belongs to $\mathscr S_{j-1}$ and has nonzero leading term $xT$. The same kernel occurs for the relative calculation. Starting with $\dim W=2$, induction proves (92). This proof does not require every class of the shorter group to land in the relative Selmer group.


By the assumed multiplicities the relative completed rank is at least $n-1$, and the relative $\lambda$-torsion has dimension one, since $T$ is killed by n and all upper primary torsion is $kT$. Thus equality holds for the relative bound. Every nontrivial character has multiplicity exactly one and all relative first classes are genuine.

Restriction to L followed by evaluation on $1\in\mathcal R$ is injective on these relative Kummers. In fact, if a norm-zero point R is $\lambda$ times a completed upper point S, the norm of S belongs to $kT$. At the special position every upper primary reduction is killed by $\lambda^{2a}$ and its norm is therefore zero by (91) applied without division. Since reduction detects T, S itself is norm zero. This proves injectivity. It also shows that all the selected actual points, as a group with their torsion, are exactly the zero-norm lattice: if their free rational projection has only nontrivial character components, their norm is torsion and the identical local test makes it zero.

### 47.4. Actual point realization of the two blocks

The long cochain of §46 has zero full and special local classes, since its leading $\kappa T$ is zero there and the local deck inflation condition projects injectively. Hence it is in $\mathscr S_{\rm rel}$. By §47.3 it is genuine. Its coordinate evaluations on L are all point Kummers, by (90). They give the long block of dimension $\ell$ in §46.5.


The full relative point space has dimension $n=\ell+1$, and the norm annihilates it. Therefore every t-block has length at most $\ell$. The long block just found has maximal length, so a single additional singleton accounts for the rest. Its invariants are independent of the torsion Kummer. More explicitly, in the actual point calculation of §40.4 normalize b as there and rescale the negative singleton w so that $\bar g(0)=1$. Formula (85) now gives the same singleton reduction modulo $\lambda$ at both places as in §41.2. By §40.2 this determines exactly the two special inertia readings up to the common normalization fixed in §41.2. Its global descended class has the other required local conditions. Its positive projection therefore equals z by the uniqueness in §45, and its restriction is the genuine Kummer of w since division of a negative point has positive sign. This proves the missing singleton point assertion under the stated hypotheses.

Thus the threshold-one configuration has the predicted first classes even on actual global points, conditionally on the stated original W, local data and ordinary rational character supply. In fact only the upper estimate (92), the support and the first local calculations are needed to force rank equality and genuineness. A contradiction to the threshold computation alone cannot serve as a termination argument. These deductions do not establish the consistency of every arithmetic hypothesis, nor do they imply that W has this form on any specific surface.


### 47.5. A shorter deduction and the necessary hypotheses

There is no need to use the higher cocycle construction of §46 to deduce point realization in §47. Equality in (92) implies that the leading map of $\mathscr S_{\rm rel}$ surjects onto W, since its kernel has dimension at most $\ell-1$. Choose a class leading to $\kappa T$. Its full and special localization vanishes by the two local isomorphisms in §47.2. It is thus already in the deck inflation subgroup with coefficients $M_\ell$. Restricting and evaluating as in §46.5 gives all $\ell$ point Kummers of the long block directly. In particular the assumptions about lifting the local exponent in §46.1, used to prove isotropy for the independent deformation construction, can be dropped throughout §47. Only the short exact coefficient sequences, the local conditions and the rational rank supply are needed for (92) and the long block. Nor does this proof use the self obstruction calculation or the existence of z in §45. Under the signed hypotheses z then follows directly from §40.4 as in §47.4.

More generally put $w=\dim W$ with $xT\ne0$ and $\kappa T\in W$, retaining the exact torsion hypothesis. The same induction gives
\[
             \dim \mathscr S_j\le 1+j(w-1),\qquad
             \dim\mathscr S_{\rm rel}\le 1+(n-1)(w-1).
\]
Thus equality is forced whenever the average nontrivial multiplicity is at least $w-1$. A single nonzero line at each character suffices exactly at $w=2$. Both conclusions concern the relative kernel over the fixed base K, with no upper-field finiteness hypothesis beyond that used to supply the rank lower bound.


## 48. Rigidity at every common maximal threshold

The determinant analysis has a sharper consequence for arbitrary s, independent of §47. Use §40.1–3, including the actual point hypotheses and the injection of §40.2. Assume
\[
                          s\ge \max_i r_i .                     \tag{93}
\]
As before at least one $r_i>0$. Then equality holds in (93), and the entire simultaneous actual lattice of the selected rational directions, including T, is forced up to isomorphism:
\[
 \boxed{\quad \widetilde B\simeq
       \mathfrak m^s/\big(\mathfrak m\Psi\big),\quad T=[\Psi],
       \qquad S=O[[t]],\quad \mathfrak m=(\lambda,t),
                  \quad \Psi=[n]_{1+t} .\quad}                 \tag{94}
\]
The centered version of (94) is precisely (87a) with $J=(\lambda,U)^s$. The hypotheses apply in particular whenever the joint readings at maximal threshold have the residual independence made precise below. This result addresses all integral depths, as an assertion about the lattice with X action. It makes no assertion that the higher digits of all local reduction maps are unique.

### 48.1. Adjugate coordinates on actual points

Let $M(t)$ now denote the square relation matrix of §40.3, of size $s+1$. Set $f=\operatorname{adj}(M(t))e_0$, with first coordinate indexed by b and the remaining coordinates indexed by the $w_j$. The relations give
\[
   M(t)f=\Psi e_0,\quad
   f_b=\det(t1_s-\lambda A),\qquad
   f_w=\lambda\operatorname{adj}(t1_s-\lambda A)g(t).
\]
All entries of f belong to $\mathfrak m^s$. The first entry reduces to $t^s$ modulo $\lambda$, and the others are divisible by $\lambda$.


Write $f_j^{[s]}(L,Z)$ for the homogeneous degree s part, with L standing for $\lambda$ and Z for t. For $r_i=s$ the actual reduction of generator j on Tate numerators at the i-th place is
\[
    \bar\rho_i(j)=
     \left(\overline{\Psi(G_i-1)/\lambda^{2a}}\right)^{-1}
            f_j^{[s]}(1,\bar R_i)\,\bar\tau_i ,
                       \qquad R_i=(G_i-1)/\lambda .             \tag{95}
\]
Indeed after substitution and division of each row by $\lambda$ as in §40.3 the determinant has valuation $2a-s-1=e_i-2$, where $e_i=2c_i+h_i$. The right hand side before applying the adjugate is $\lambda^{e_i-2}\tau_i e_0$ modulo $\lambda^{e_i-1}$. The adjugate column is $f(\lambda R_i)/\lambda^s$, giving (95). For $r_i<s$ all the reductions are zero by (83).

Consequently the s forms $f_{w_j}^{[s]}$ are independent over k. A linear relation would yield a vector of the singleton subspace with all first reductions zero, contrary to §40.2. These forms span the degree s multiples of L. Adding $f_b^{[s]}$ gives every form of degree s. Nakayama therefore gives
\[
                          (f_b,f_{w_1},\ldots,f_{w_s})=\mathfrak m^s .
\]
There must be some $r_i=s$, since $s\ge1$ and the singleton subspace is detected. In particular $s\le2a-2$.


### 48.2. The isomorphism, including the involution

Map each generator j to $[f_j]$ and T to $[\Psi]$ in (94). This respects all actual relations. One may define the map on the explicit O-basis and torsion of §40.3 by taking successive t-powers of $[f_b]$. The equations $M(t) f=\Psi e_0$ check t-linearity on the last basis vector and on the singleton generators, and $\mathfrak m\Psi$ dies by construction. Since $\Psi\in\mathfrak m^{2a}$ the target is defined, and the map surjects by §48.1. The target modulo the line $k[\Psi]$ is $\mathfrak m^s/(\Psi)$, torsion free of O-rank $n-1$ as a finite-index submodule of $S/(\Psi)$. Thus this map is an isomorphism by the rank equality and the nonzero image of T.

Suppose the signed hypotheses of §40.4 hold apart from its restrictions on the number and types of special pairs. Then the isomorphism can be taken c-equivariant. On the target let c act by coefficient conjugation and by $t\mapsto-X^{-1}t$. This preserves $\Psi$ up to multiplication by $X^{1-n}$, so fixes its image. It acts on the head $\mathfrak m^s/\mathfrak m^{s+1}$ by $(-1)^s$.


For each pair at equality $e_i=2a+1-s$. Frobenius inversion under transport cancels the sign of $\lambda$ in $\bar R_i$. The leading normalized norm matrices in (95) transport without a sign by the full even denominator $2a$. The transported $\bar\tau_i$ acquire a minus sign. Thus for any singleton combination w one has $\bar\rho_{i'}(w)=-c\bar\rho_i(w)$, whereas $\bar\rho_{i'}(cw)=(-1)^{e_i}c\bar\rho_i(w)$ by transport of the reduction denominator. By injection, c acts by $(-1)^s$ on $\widetilde V[t]/kT$, viewed as the singleton part of the source head. On its one-dimensional quotient in the head c has the same sign, by $t^{n-1-s}b=T$ modulo $\lambda$. Since c is semisimple on k-spaces, both heads have this single sign. Averaging the isomorphism with its c-conjugate therefore preserves its head and its action on T. By Nakayama and the rank calculation it remains an isomorphism.

### 48.3. Detecting the maximal threshold

Put $r=\max_i r_i$. If the map
\[
 k[Z]_{<r}\longrightarrow \bigoplus_{r_i=r} M,\qquad
             p\longmapsto (p(\bar R_i)\bar\tau_i)_i
\]
is injective, then $s<r$ is impossible by the second line of (83) applied to the monic characteristic polynomial of $\bar A$. Thus (94) is forced. Conversely (95) and the basis of forms in §48.1 give that very injectivity whenever $s=r$. This is an equivalence. In this case the ideal J of §44.1 equals $(\lambda,U)^r$ as well. Indeed a form of initial degree $j<r$ evaluated after division by $\lambda^j$ would give a nonzero reading at a maximal place by injectivity, contradicting membership in J.


## 49. The corresponding exact isogeny calculation

Here is a second test of the equality case. Work over the upper signed base K. Keep the assumptions of §§40,48 and suppose all the full positions have good reduction, trivial normalized deck Frobenius and old displacement at least $2a+1$. At three and at all old bad positions the deck extension splits. All other ramification is among the special pairs. Assume the old dimension is m as in §20, the old polarization is prime to three with Rosati on O equal to conjugation, and all the primitive first Selmer identifications of §40 hold. We use the rational rank supply of §40, obtainable with the indicated finiteness and signs. We use the ordinary isogeny Selmer ratio from finite Poitou–Tate duality.

Let $A_{\rm rel}$ be as in §47, $r_i$ as in §40, and put $r=\max r_i$. If the evaluation test of §48.3 is injective, set $s=r$. Then
\[
 \log_3\#\Sha(A_{\rm rel}^\vee/K)[3^\infty]
       = 2-s(s+1)+\sum_i m\max(r_i-1,0),                        \tag{96}
\]
where i runs over individual places, including both members of every pair. In particular for one pair and one common threshold this is
\[
                         (s-1)(2m-s-2).
\]
This number is nonnegative since $m\ge s$ in the single-pair injective case. It vanishes at threshold one, agreeing with §47, and also at $s=m=2$. It is always even in the presence of the split pairs. The following calculation keeps track of the torsion copies, which affect the constant in (96).


### 49.1. The two lattices

Use the original algebraic $\mathbf Z[\zeta]$-action as in §20, and abbreviate the isogenies by the completed coefficients at three. Write
\[
 \Gamma=S/(\Psi),\qquad
 \Gamma_*=\bigoplus_\chi\Gamma_\chi,\qquad
 \Gamma_\chi=S/(q_\chi),\qquad
 q_\chi=(1+t)^{3^{l-1}}-\zeta^{\pm1}\quad(1\le l\le a).
\]
Here there are $b=2a$ different factors, $\Psi=\prod q_\chi$, and each $\Gamma_\chi$ is the local ring of integers at the corresponding primitive root, with t a uniformizer. Use $\delta=\operatorname{length}_O(\Gamma_*/\Gamma)$. Precomposition with the inclusion gives
\[
       \phi:P=\prod_\chi A_\chi\longrightarrow A_{\rm rel},
\]
where the two varieties have the coefficient descriptions $\operatorname{Hom}(\Gamma_*,A)$ and $\operatorname{Hom}(\Gamma,A)$ with contragredient deck action. This is an actual three-primary isogeny, using the power bases and global polynomials in the display. Indeed after inverting three the factors are comaximal, and the cyclotomic quotients have the indicated integral bases.

Each primitive product twist has first Selmer dimension two, one dimension of rational first torsion, and a nonzero rank by hypothesis. Therefore its rank over $\Gamma_\chi$ is exactly one and its entire primary Sha is zero by Kummer theory. Its entire rational primary torsion is one copy of k by the description as equivariant homomorphisms into the upper torsion $kT$. In particular the selected rational lines exhaust the nontrivial support. The relative points have torsion length one, and §48 applies to the full completed kernel.


Let I and $I'$ be the logarithms to base three of the indices on the completed free point groups for $\phi$ and $\phi^\vee$, respectively. Then
\[
                             I+I'=2\delta .
\]
To see this, both coefficient lattices admit unimodular invariant sesquilinear identifications with their conjugate duals. For each quotient by a monic polynomial use the coefficient of the last basis power in $a\bar b$, where the bar combines coefficient conjugation and inversion of X. These involutions preserve the defining ideals. The multiplication pairing before applying the involution has invertible antidiagonal and zeros below total degree one less than the polynomial degree. This proves perfectness. With the old prime-to-three polarization these identifications preserve the completed point lattices, including torsion, and identify the dual isogeny with a map of determinant valuation $\delta$ on the coefficient modules as well. The composite has determinant valuation $2\delta$ on the coefficient space. It acts by scalars on its rational character lines. With multiplicity exactly one each, the same valuation holds on the rational point space. This proves the equality. The same dual identifications give vanishing of the primary Sha of $P^\vee$.

For $Z_\chi=\Psi/q_\chi$, the image on actual points of that summand of P is the annihilator of $q_\chi$ in the relative kernel, namely
\[
                   Z_\chi\mathfrak m/\mathfrak m\Psi .
\]
Indeed in (94) the relation is exactly $q_\chi f\in\mathfrak m\Psi$ in the domain S. All such multiples belong to $\mathfrak m^s$, since $Z_\chi$ has order $2a-1$ in $\mathfrak m$ by its displayed factors. On the free quotient these images are independent and each has index three in $Z_\chi S/(\Psi)$.


The sum of the $Z_\chi S/(\Psi)$ has index $3^\delta$ in $\Gamma$. For example by adjoining one factor at a time in the Chinese remainder sequence, $\delta$ is the sum of valuations of the pairwise resultants, once for each unordered pair. On projecting the displayed sum to $\Gamma_*$ the index exponent is the sum of valuations of $\det(Z_\chi\mid\Gamma_\chi)$, counting each such pair twice. Thus from (94)
\[
                     I=\delta+b-\frac{s(s+1)}2 .               \tag{97}
\]

### 49.2. Local ratios and duality

Use the local factor $c_v=\#\operatorname{coker}\phi_v/\#\ker\phi_v$. At finite places away from three it is the ratio of the sizes of the local primary point groups for target over source, since the primary completions are finite and the isogeny is a three-isogeny up to iteration. At the good places of unramified deck, equality follows from good reduction and the finite-field point count of isogenous varieties. At the other places away from three of split deck both groups are the same product locally.

At a special place the relative primary group has length $m\min(2c_i+h_i,2a)$. Indeed the full residue-extension group has length $m(2c_i+h_i)$ with equal elementary divisors, and norm acts by $[n]_{G_i}$ of valuation $2a$ times an invertible matrix. Each primitive factor has local primary length m. At order three, $G_i-\zeta^{\pm1}$ is $\lambda$ times an invertible matrix by the stipulated first-matrix condition. At every higher order, $G_i-\xi$ is a primitive uniformizer times an invertible matrix over the corresponding cyclotomic ring. Inertia acts trivially on the resulting first torsion in either case. Consequently
\[
                     \log_3 c_v=-m\max(r_i-1,0).
\]


At a full position the target is the old n-torsion and each primitive factor contributes length m from inertia. Hence $c_v=1$. At places above three the split coefficient map has index exponent $\delta m[K_v:\mathbf Q_3]/2$ on free local completions and equal source and target torsion orders. These exponents sum to $\delta m[K:\mathbf Q]/2$, canceled by the complex places since each has kernel size $3^{\delta m}$ and is surjective.

In the global ratio, the kernel factors cancel against the corresponding rational kernels when one inserts the exact sequences of the two isogeny Selmer groups. Explicitly, with $D=A_{\rm rel}$, the rational quotient for $\phi$ has order
\[
            3^{I+1-b}\# P(K)[\phi],
\]
and the dual one has order $3^{I'+b-1}\# D^\vee(K)[\phi^\vee]$. The first has no further Selmer contribution by vanishing on P. The second has the entire primary $\Sha(D^\vee/K)$ as extra quotient since the primary group on $P^\vee$ vanishes. In particular this group is finite already. The isogeny Selmer ratio is the ratio of the rational kernel orders times $\prod_v c_v$. Hence
\[
 \log_3\#\Sha(D^\vee/K)[3^\infty]
                 =2I-2\delta+2(1-b)-\sum_v\log_3 c_v .
\]
Together with (97) this gives (96).

Thus also the total first isogeny comparison does not rule out maximal threshold equality. This statement concerns these particular cyclic probes, with no claim for the independent geometric argument of §43.


### 49.3. Status of the cyclic investigation

Threshold equality is an affirmative description of an allowed module, conditional on the two-dimensional first space and the rank supply. The actual relative points and first Selmer group meet the predicted boundary in §47. The maximal detectable threshold forces the entire integral lattice in §48, and the total isogeny ratio agrees with this calculation in §49. None of these results proves existence of a prescribed arithmetic family or termination on its own. The independent two-curve arithmetic route considered in §43 avoids the threshold calculation altogether. This concludes the cyclic investigation.
