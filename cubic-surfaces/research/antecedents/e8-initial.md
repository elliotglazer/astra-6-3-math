> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–99*

## 1. Statement and geometric inputs

Let $k$ be a number field not containing $\mu_3$. We can use $k=\mathbf Q$. Suppose the smooth cubic surface $X/k$ has adelic points orthogonal to its Brauer group. Use a general axis $L$ varying in $\mathcal G=\operatorname{Gr}(2,4)$, the pencil of plane cubics containing $L$, and the Prym $A_L$ of the eight nonzero three-torsion points of their Jacobian. Use the integral deck convention of [e8-stop.md, §§1–2](e8-stop.md). Write $\lambda=U=\sigma^2-\sigma$, $\sigma=(-1-U)/2$, $\lambda^2=-3$, and $\chi$ for the cyclotomic sign. Set
$$
  T=T_3(A_L)\otimes\chi,\qquad W=T/\lambda^2 T,\qquad M=T/\lambda T .
$$
Here $W$ is the three-torsion module of $A_L^\chi$ and reduction to $M$ uses multiplication by $\lambda$ on that module, so $M=A_L[\lambda]$. Use the full residual identification of [conductor_three.md, (49)–(53)](conductor_three.md). In particular, on the blowup $S$ of $X$ at the three basepoints $P_i$ put
$$
  F=H_X-E_1-E_2-E_3,\qquad
  V=\operatorname{Pic}(\bar S)/(\mathbf Z F+3\operatorname{Pic}(\bar S)),
   \qquad M=\ker(F\cdot-:V\to\mathbf F_3).
$$
The last identification uses primitivity of the degree map. The mark is the cocycle $\eta_g=gE_1-E_1$ in $M$. Use the coordinate $r=(1,w)=E_1+w$ for every vector of degree one in $V$. We call these the centres. They include the three $E_i$ and all 27 surface lines. We permit **all** centres at auxiliary primes. For an element fixing $r$ one has $w-\rho_g w=\eta_g$, where $\rho$ acts on $M$.

**Claim.** One can choose $L$ over $k$ and a cubic scalar $t\in k^\times$ with the following properties.

1. There is a global Selmer cocycle on the twisted $W$ reducing literally to $\eta$.
2. At arbitrarily many new primes of good original reduction, split in the full residual field, the scalar has valuation one modulo three. There the untwisted action may be required trivial through any fixed finite precision. At every further prime introduced after choosing $L$, the prescribed scalar ramification has a fixed centre. The local two-digit lift at each new prime is a coboundary on the abelian variety.
3. The odd parity of the sum of the two first Selmer dimensions modulo torsion is compatible with these choices under the parity input above. The full first-digit algebra survives.

On a dense open of $\mathcal G$ take the finite normal quotient $G$ of the absolute group of $k(\mathcal G)$ given by $W$, the surface lines, the basepoints and $\mu_3$. A specialization with the same image is required. Off codimension at least two the only inertia on these data is at meeting a geometric line and at an ordinary tangency of the axis. In the first case the corresponding surface line is fixed by the decomposition group, and in the second the third basepoint is fixed. At the generic line divisor inertia on the Tate lattice has order dividing three and splits integrally into scalar eigenspaces. At the generic tangency the same is true after the quadratic extension separating the double pair. These assertions concern the full lattice. A triflection on a nonisotropic root splits its root line and perpendicular summand integrally. Inertia after the quadratic step acts trivially on $V$.

The incidence
$$
          Y=\{(L,P):P\in X,\ P\in L\}\longrightarrow\mathcal G
$$
is a $\mathbf P^2$-bundle over $X$, finite flat of degree three over the complement of the finitely many axes contained in $X$. On $Y$ there is a fixed centre, the exceptional divisor of the indicated basepoint. This replaces the tangent-direction cover in [basejoint.tex](../reductions/basejoint.tex). The degree of the new cover is three, so one cannot descend by dividing a corestriction by its degree.


## 2. The finite group of lifts

Use normalized continuous cochains and additive notation. Let $D=V\chi$, $D^*=\operatorname{Hom}(D,\mu_3)=V^\vee$. In coordinates $V=\mathbf F_3\oplus M$ the action is
$$
                 g(s,w)=(s,\rho_g w+s\eta_g).
$$
Choose a basis of $T$ over the Eisenstein integers at three. On $W$ the action in two digits has the form $(1+\lambda f_g)\rho_g$, with the sign on the second digit. Thus $f_{gh}=f_g+\chi_g\rho_g f_h\rho_g^{-1}$. Write $a$ for a cubic Kummer cocycle. We change the action to $\sigma^{a_g}R(g)$, so $f_g$ changes to $f_g+a_g$. For $x_g=\eta_g+\lambda\xi_g$ define
$$
        B_g=(a_g,a_g\eta_g-\xi_g),\qquad
        C(g,h)=(0,f_g\rho_g\eta_h).
$$
The condition that $a$ and $x$ are cocycles for the indicated actions is exactly $dB=C$, as in [basejoint.tex, lines 121–158](../reductions/basejoint.tex). This also defines the universal group $\mathcal P$ of lifts over $G$. Its elements are triples $(g,a,x)$ with $x\bmod\lambda=\eta_g$, with multiplication
$$
       (g,a,x)(h,b,y)=(gh,a+\chi_g b,\ x+\sigma^a R(g)y).
$$
It is an extension by the abelian group $D$. The coordinate $B$ is a cochain on $\mathcal P$ with $dB$ the inflation of $C$ on $G$. This construction uses no arithmetic primitive of $C$.

For a centre $r=(1,w)$ with stabilizer $G_r$ there is a homomorphism
$$
  s_r:\mathbf F_3(\chi)\rtimes G_r\to\mathcal P,\qquad
           (a,g)\longmapsto(g,a,(1-\sigma^a R(g))\widetilde w),              \tag{1}
$$
where $\widetilde w$ is any lift of $w$ in $W$. For the zero second coordinate lift its $B$ is $B_r(g)+a r$, where $B_r(g)=(0,f_g\rho_gw)$. Changing the lift is conjugation by a translation in $\lambda W$. Over every local field a homomorphism obtained using (1) is locally Kummer, since $x$ is a coboundary on the geometric abelian variety. At good places away from three unramified lifts on $W$ are also locally Kummer by Lang's theorem and étale lifting.

## 3. The universal cochains required for the arithmetic tests

The key is to work with a finite list **before** choosing $L$. Call a normalized two-cochain $b$ on $\mathcal P$ with values in $\mu_3$ relative if
$$
                              db=\operatorname{inf} o
$$
for a normalized three-cocycle $o$ on $G$. We require additionally that for every centre $r$ the restriction by (1), less its value at $a=0$ inflated from $G_r$, be zero in cohomology. This difference is a two-cocycle. We call this condition vanishing of the scalar residues. It is independent of the chosen lift in (1). Indeed over the preimage of $G_r$ subtract the inflation of $s_r(0,-)^*b$ to make an ordinary cocycle. Conjugation by a translation then gives an inner automorphism acting trivially on coefficients and preserving cohomology. There are only finitely many such $b$.

Fix for the moment any specialization with the prescribed finite image $G$, and write $\Gamma=G_k$, $N=\ker(\Gamma\to G)$.

**Linear obstruction.** For $y\in Z^1(k,D^*)$ everywhere locally a coboundary, $y$ factors through $G$. Indeed by Chebotarev on the finite data of $y$ it vanishes on $N$, where the action on $D$ is trivial. Also $g\mapsto y_g(r)$ on the stabilizer of each centre vanishes by applying the same argument to that ordinary character. Thus
$$
                      b=\langle B\cup y\rangle,\qquad o=\langle C\cup y\rangle
                                                                            \tag{2}
$$
give a relative cochain on $\mathcal P$ with vanishing scalar residues.


**Simultaneous quadratic and linear tests.** Suppose $B_0$ is a global solution of $dB_0=C$ over $k$. On $\mathcal P\times_G\Gamma$ let $Z=B-B_0$, a genuine $D$-cocycle. For an equivariant alternating form $\Omega:D\times D\to\mu_3$ and $y\in Z^1(k,D^*)$ the arithmetic tests are the two-cocycles
$$
                   c=\tfrac12\Omega(Z\cup Z)+\langle Z\cup y\rangle .       \tag{3}
$$
Their scalar residue at $r$ is the ordinary character
$$
             g\longmapsto \Omega(r,B_r(g)-B_0(g))+y_g(r)                   \tag{4}
$$
on its stabilizer in $\Gamma$. Indeed on that subgroup $Z$ at scalar $a$ is the value at zero plus the cocycle $a r$. Alternation and interchange of cup slots give exactly the scalar cup with (4) in cohomology. In particular no cyclic extension class on the scalar subgroup is present. This observation matters for finite coefficients.

Suppose all (4) vanish. Put $\psi=y-\Omega(-,B_0)$. Then $\psi(n)=0$ for $n\in N$ by (4) and the spanning property of the centres. Since $d\psi=-\Omega(-,C)$ is inflated and normalized, $\psi$ descends to $G$. In homogeneous notation set
$$
 b_{012}=\tfrac12\Omega(B_{01},B_{12})
        +\langle B_{01},\psi_{12}\rangle
        +\tfrac12\Omega(B_{02},C_{012}).                                   \tag{5}
$$
Inputs are transported to the same vertex. On $\mathcal P\times_G\Gamma$ this differs from (3) by a coboundary and by a cochain inflated from $\Gamma$. Indeed
$$
 d\Omega(B_0,Z)_{012}
      =\Omega(Z_{01},B_{0,12})-\Omega(B_{0,01},Z_{12})
                                    -\Omega(Z_{02},C_{012})
$$
where the one-cochain on the left pairs the two values on each edge. Expanding $B=B_0+Z$ proves the assertion. In particular $db$ inflates from $G$, since after pullback it depends only on the $\Gamma$ coordinates and both projections are surjective. The scalar residue condition on $\mathcal P$ also follows directly. On $G_r$ the cochain $\Omega(r,B_r)+\psi(r)$ is zero by (4). The restriction of (5) at scalar $a$ minus its restriction at zero has cohomology class the cup with this character, by using $B=B_r+a r$ in (5) and the same edge identity. Thus (5) is on the finite list. The specialized $B_0$ itself need not be available over $k(\mathcal G)$.


---

*Original lines 455–783*

## 17. Arranging the scalar degree and the ramification of $d$

We first record a spanning observation for the second Poitou–Tate step below. The differences $\ell-m$ for ordinary intersecting pairs span $P_0$. Every line has at least six ordinary neighbors. Indeed the map to the pencil of tangent planes along that line has degree two and an Eckardt point is a ramification point, accounting for at most two of the five triples. If a linear functional takes equal values on ordinary neighbors it kills $H$, by any ordinary triple. Unless constant on all lines it must take all three values, by connectedness of the meeting graph and the tritangent through a pair with unequal values. The graph is connected since skew lines have common transversals, as is also immediate from the 27 classes in the blowup presentation. Each value occurs at least eleven times. Take a line of that value and six ordinary neighbors. One neighbor has at least four more ordinary neighbors outside this set since meeting lines have just one common neighbor. This gives an impossibility. The result follows since the lines span $P$ and have degree one.

### 17.1. The original controls and their Brauer tests

Take a rational linear form $h$ and work at first in the frame $h(P')=1$ of a point $P'\in X$. Define a class with coefficients in $P\chi$ on this open away from the lines by
$$
   d(P')=\sum_\ell\ell\log s_\ell(P')-
           H\log\big(C\,h(P')^{11}/G(P')\big), \qquad
                      \deg d(P')=\log G(P') .                              \tag{19}
$$
The expression with $h^{11}$ makes the argument a section of weight $2H$. The total weight is divisible by three by (12). The class $\log G$ uses its intrinsic weight, equivalently any homogeneous frame. At the original finite controls choose $P_v$ in the given Brauer–Manin family off the indicated divisors, allowing perturbation preserving the finite Brauer evaluations.


For a prescribed scale $\lambda_v\in k_v^\times$ choose a vector $z_v$ sufficiently close to $\lambda_v P_v$, with
$$
    \log F(z_v)=\log(C/G(P_v)),\qquad
                         d_v=d(P_v)+2H\log\lambda_v .                      \tag{20}
$$
This is possible in any chosen general transverse direction by smoothness. We can have
$\log D_{z_v}F(P_v)=\log F(z_v)-2\log\lambda_v$
by Taylor expansion. On the axis $P_v z_v$ the logarithm of the ratio in (13) vanishes. Indeed the root corresponding to $P_v$ tends to infinity relative to the other two in the coordinate with direction $z_v$, hence the ratio tends to one even over the quadratic splitting field. Choose the limiting axis general through $P_v$, with the point simple and the other two distinct. These open conditions persist on perturbing $z_v$. Thus (16) holds locally and (17) is zero.

Write $G_X$ for the group of the 27 lines. Consider the finite subspace of $H^1(G_X,P)$ given by
$$
             y_g\cdot\ell=0\quad\text{whenever }g\ell=\ell .               \tag{21}
$$
Initially include in $S$ all the usual exclusions, places over 2 and 3, small primes, and all exceptions for spreading the fixed data. If $H\cdot y=0$ then the cup of (19) with $y$ extends to $\operatorname{Br}(X)[3]$. Its residues at the lines vanish by (21), since the coefficient there is $\ell+H$. At $h=0$ the coefficient is a multiple of $H$. These are the only possible residues. Enlarge $S$ for proper spreading of these finitely many classes. With $\lambda_v=1$ the sums of local invariants on $S$ vanish for this subspace.


The remaining functional on (21) factors through the ordinary characters $H\cdot y$. Kill it by taking further good places with suitable Frobenius and prescribing the valuations of $\lambda_v$ in (20). This works by Chebotarev and the local cup with the uniformizer. Choose $P_v$ with good reduction away from the support of (19), so its own contribution is unramified. For later use also insert a split good prime for each tritangent $T$. At it prescribe $z_v$ reducing to a general point of that plane with $v(t_T(z_v))=1$, all other tritangent forms and $F(z_v)$ units. Take $d_v$ unramified of degree $\log(C/F(z_v))$. This is possible by right exactness of coinvariants. No new invariant sums arise. At these controls a general axis with a rational marked point and good reduction will suffice. Such choices exist over the residue field at all sufficiently large primes by the elementary open point count on the smooth cubic surface, or by Lang–Weil. The conditions comprise a bounded set of proper closed exclusions. In particular for any centre outside the surface over a good residue field the general axis has three distinct residual points avoiding the lines, by separability of projection and avoidance of the finitely many line directions.

### 17.2. An auxiliary line and a rank-nine linear problem

Choose a general line $z(T)=a+Tb$ in the ambient three-space, with $a$ close to the chosen $z_v$ and $b$ sufficiently small at the controls. Require
$$
              F(a+Tb)=c\,N_{E/k}(T-\theta)
$$
where $E=k(\theta)$ is cubic with closure of group $S_3$ disjoint from the line field and $\mu_3$. The generic assertion again follows from the transitive incidence and simple tangency, hence can be imposed by Hilbert irreducibility and weak approximation. Require the three geometric points of this line on $X$ to be general for the mixed collision of §16 for **every** line $\ell$. These open conditions hold since a general line avoids any fixed closed curve in $X$.


Take $a,b$ integral off $S$ and arrange that at each further finite place one of $F(a),F(a+b)$ is a unit. Choose general $a$ first, then impose the latter nonvanishing at the finitely many additional primes where needed before integral Hilbert specialization of $b$. Projection from general $a$ has the same geometric $S_3$. Enlarge the controls to $S'$ for the denominators, indices, leading coefficient, discriminant and all exceptions for the generality of the mixed collision points on reduction.

Fix $n=4$ or a larger integer prime to three. At each finite control choose a monic split separable local polynomial $J_v$ of degree $n$ with roots close to zero at the original controls and to a safe parameter at added controls. At one further prime good for $E$ and unramified on the line field and $\mu_3$ insert a monic Eisenstein polynomial reducing to a power of a safe parameter after translation. Let $e_v=\log J_v(\theta)$. Prescribe
$$
 (D_v,e_v)\in H^1(k_v,P\chi)\oplus H^1(E\otimes k_v,\mu_3),\qquad
                     \deg D_v+N e_v=n\log(C/c).                          \tag{22}
$$
Use $D_v=n d_v$ at original controls, and at each additional control take the corestriction sum of unramified classes satisfying (16) for the roots over their local fields. Identity (22) follows from the resultant, with signs immaterial for cube classes.

Seek a global pair $(D_*,e)$ satisfying (22), the old local conditions, and at each additional ramified prime a single nonzero inertia column
$$
                       a'(-\ell,\epsilon_j),\qquad a'=\pm1,                \tag{23}
$$
where Frobenius fixes $\ell$ and the $j$-th root of $E$, and $\epsilon_j$ is its standard basis vector. This prime of $E$ has relative degree one.


### 17.3. Solving (22)

The difference module is $D\chi$ for
$$
 D=\ker(P\oplus\mathbf F_3^3\xrightarrow{\deg+\sum}\mathbf F_3),\qquad
 D^\vee=(P\oplus\mathbf F_3^3)/\langle(H,1,1,1)\rangle ,
$$
with the ordinary dot product in the last three coordinates. Its dual is the module $V$ with the sign of the last coordinates changed. The columns (23) span $D$, by differences in each factor. A dual cocycle $y$ whose pairing with every such column vanishes on the corresponding simultaneous stabilizer factors through $G_X\times S_3$. Indeed it is zero on the residual kernel by spanning, and these readings are invariant under adding coboundaries. Every everywhere locally trivial cocycle satisfies this condition by Chebotarev.

All such classes have representatives in $Z^1(G_X,P)$ satisfying (21). Under $S_3$ alone the dual is a sum of five trivial modules and a permutation triple together with one more trivial module, by eliminating $H$ in a basis of $P$. Its first cohomology is zero by Shapiro. Its invariants are precisely the copy of $P$ in the first factor. This proves the assertion by inflation–restriction, testing each $(g,1)$ on every available line. Thus the old invariant sums against these representatives vanish by (19)–(21).


Here are details for the inhomogeneous equation. Choose the global cochain $A$ lifting a cocycle for $n\log(C/c)$ by its first permutation coordinate, with $P$ component zero. Its differential represents the obstruction in $H^2(k,D\chi)$. The local lifts can be represented by cocycles lifting the same scalar literally, by adjusting coboundaries in the two factors. At unprescribed primes use unramified lifts, available by coinvariants. Hence this obstruction is strict. Against any strict dual representative as above the pairing of $dA$ with it is identically zero, so the primitive in the strict duality formula is zero. The pairing of a local lift less $A$ with that representative reads only $D_v$. The invariant sum vanishes as just proved. Thus there is a global lift.

Subtract the global lift and apply ordinary Poitou–Tate to match the local differences. Enlarge $S'$ temporarily for the ramification of this baseline, using unramified lifts at the extra primes. Consider the finite space of dual tests unramified away from these places. Whenever all the readings on (23) vanish, the invariant sum is still zero by the same argument and reciprocity for the baseline. The remaining functional can therefore be cancelled by finitely many evaluations at simultaneous stabilizers, realized by distinct new primes via Chebotarev, with the inertia prescriptions (23). At these primes only inertia is prescribed, so the dual tests remain precisely the old unramified ones. This proves the claim, in particular giving the prescribed classes on both factors of (22). The new primes avoid all fixed exclusions.

### 17.4. Realizing the cubic-field class as a polynomial value


Choose $e_0\in E^\times$ representing $e$. By multiplying by a cube one can arrange simultaneously:

* approximation to $J_v(\theta)$ at the finite controls,
* valuation $1$ or $2$ at each indicated prime in (23), according to its residue,
* no further valuations outside the controls except possibly one prime of valuation three, with underlying prime avoiding the others.

Indeed use a first approximation for the cube multiplier at the controls. The desired further ideal of its cube root away from the controls is integral in its **exponents** since the unconstrained valuations of $e_0$ are multiples of three. Correct its ray ideal class by a single prime of relative degree one, using Chebotarev in the ray class field, then use the ray generator. This gives exactly the three requirements.

Take $R(T)$ of degree below three with $R(\theta)=e_0$. Let $G_E(T)$ be the monic minimal polynomial of $\theta$. Choose a monic polynomial $J$ of degree $n$ of form
$$
                         J=R+G_E Q
$$
approximating all $J_v$ and integral outside the controls. This is possible by polynomial division at the controls and weak approximation on the coefficients of the monic $Q$, since the index and denominator primes were included. The translated Eisenstein condition gives $K=k[\beta]$, $J(\beta)=0$, of degree $n$, disjoint from the line field and $\mu_3$ by total ramification. Let $z=a+\beta b$. All required generic open conditions on $z$ hold by choosing the original line and control neighborhoods to enforce them. Put $t=\log(C/F(z))$. Then
$$
                        \operatorname{Cor}_{K/k} t=\deg D_*               \tag{24}
$$
by (22). At a prime outside the controls dividing $F(z)$ the common root of $J,G_E$ is unique, simple in $G_E$ and rational over the residue field. Thus there is one prime of $K$ with this reduction, of relative degree one. Its valuation on $F(z)$ is the valuation of $e_0$ by the resultant. Here we impose one additional condition when choosing $Q$. At each indicated prime and the possible extra prime of valuation three, require $J'(\bar\theta)=R'(\bar\theta)+G_E'(\bar\theta)Q(\bar\theta)\ne0$. Indeed $n\ge4$, so the constant coefficient of the monic $Q$ is free and at each such base prime it must avoid just one residue. The underlying primes are distinct. Simultaneous approximation with these finitely many residue conditions and the earlier constraints gives this choice. The simple root of $J$ lifts to a unique degree-one factor over the completion and thus a unique prime on the normalization with that reduction.


### 17.5. Transfer to the field of $z$

Prescribe $d_w\in H^1(K_w,P\chi)$ lifting $t_w$ as follows. Use (20) at the original places with the marked points, and the prescribed unramified lifts elsewhere over the controls. At the primes with $v_w(F(z))=a=1,2$ just constructed use residue $-a\ell$, possible by (23). For instance the fixed vector $\ell$ multiplies the scalar class $t_w$. Elsewhere use unramified lifts. At each old place the corestriction sum is $D_*$ locally. At every other place its difference from $D_*$ is unramified, by (23) and functoriality of residues under corestriction. For the next argument we need the difference as a class in $P_0\chi$, so we give the cochain detail.

The obstruction to (16) in $H^2(K,P_0\chi)$ is strict. Every strict dual class in $H^1(K,P_0^\vee)$ inflates from $G_X$ by Chebotarev, and its corresponding downstairs class is strict as well. Indeed the local restrictions above any downstairs place vanish and their corestrictions add to $n$ times the old class. By (24) the obstruction has corestriction zero. Functoriality of strict duality now proves its vanishing. Choose an ordinary global lift $d^0$.

Align the scalar cocycles literally so that all differences $d_w-d^0$ have values in $P_0\chi$. This alignment is not unique. Globally take a cocycle $D_*$ whose degree is the actual transfer of $\deg d^0$. At each downstairs place the transferred local difference less $D_*-\operatorname{Cor}d^0$ is zero or unramified as a $P\chi$ class. Its vanishing as a $P_0\chi$ class at the controls needs care. This can be arranged locally by the freedom of choosing the degree alignments.


Indeed the kernel in degree one comes from the boundary of $H^0(k_v,\chi)$. Changing the local representatives of $d_w$ by coboundaries whose degrees are invariant changes the aligned classes by exactly these boundaries upstairs. The sum of the transfers on these invariant scalars is surjective, by restriction followed by transfer and $3\nmid n$. At the other places, unramifiedness in $P\chi$ implies unramifiedness in $P_0\chi$ because inertia is trivial on both modules.

Take a finite set containing all the controls, the ramification of the chosen data, the new primes of (23) and the extra cubed prime. In the localization problem for the aligned differences on $P_0\chi$ every dual test inflated from $G_X$ now gives zero. Indeed the sum transfers to the base, where $D_*-\operatorname{Cor}d^0$ contributes zero by reciprocity, and the remaining terms vanish by the preceding adjustment and unramifiedness. All other tests can be cancelled by auxiliary primes split on the lines, with prescribed inertia $\ell-m$ for ordinary meeting pairs. A dual class annihilating these readings vanishes on the kernel of the line action by spanning, hence is one of the inflations already handled. Apply Chebotarev and Poitou–Tate exactly as in §17.3. Choose the auxiliary primes outside all exceptions for generality of the fixed $z$ on the crossing strata. This gives $d$ with (16) and the asserted local conditions, allowing unrestricted unramified parts at the auxiliary primes.

We now have local axes with a marked point satisfying the untwisted two-layer Kummer condition at all fixed bad places and all primes of ramification in the data. This follows from §16 and (20). At any additional finite collection of places away from the exclusions we can use axes with good reduction and a marked residual point, hence with a local marked point by Hensel. In every case these choices preserve the original Brauer–Manin family on $X$ up to the finite evaluations.


## 18. The final vertical reciprocity

Retain the field $K$, the vector $z$ and the solution $d$ of §17. The axis parameter plane $B$ has the 27 distinct lines of axes meeting $\ell$, each defined by a linear form $L_\ell$ chosen equivariantly. We want primes of intersection with $L_\ell=0$ outside the controls to have $\kappa_\ell=0$ locally, or intersection multiplicity divisible by three. We use the cyclic ray test of [conductor_three.md, §1](conductor_three.md), with a new verification of its invariant sums.

For each orbit whose field $K_\ell$ contains $\mu_3$ and whose class (18) is nonzero, choose the corresponding ordinary character $\nu_\ell$ by identifying the roots of unity with $\mathbf F_3$. Write $\rho_\ell=\operatorname{Cor}_{K_\ell/K}\nu_\ell$. Other orbits need no cyclic condition. Indeed the nontrivial Kummer equation without $\mu_3$ has group $S_3$ in its splitting field, where either sign can be represented by a permutation fixing a root. A Frobenius with a fixed root is enough for a unit to be a local cube.

Consider a relation $\sum e_\ell\rho_\ell=0$. For a general rational linear form $L_0$ the corresponding vertical class is
$$
 \mathcal A_e=\sum_{\rm orbits} e_\ell
       \operatorname{Cor}_{K_\ell/K}(\nu_\ell,L_\ell/L_0)\ \in
                                      \operatorname{Br}(K(B))[3].          \tag{25}
$$
Use a consistent cup convention here and below. After restriction to the compositum of all line fields and $\mu_3$ the relation gives
$$
                    \sum_{\text{all }\ell}\tilde e_\ell\kappa_\ell=0.
$$
Here $\tilde e$ extends the weights by zero and cyclotomic-sign transport after choosing a single identification of $\mu_3$ with $\mathbf F_3$. This follows directly by the conjugate sum formula for corestriction and includes the choice of identification in each $\nu_\ell$.


At the auxiliary prime for $T$ in §17.1, taking valuations gives
$$
                         \sum_{\ell\subset T}\tilde e_\ell=0
$$
since $d$ is unramified there and only $t_T(z)$ has nonzero valuation. Thus $\tilde e_\ell=u\cdot\ell$ for a unique $u\in P_0$, with the sign action making $u\in(P_0\chi)^{G_K}$. To see this in a blowup basis write $e_i'$ for the six exceptional classes, $h'$ for a plane class, $m_{ij}=h'-e_i'-e_j'$ and $q_i=2h'-\sum_{j\ne i}e_j'$. The triples $e_i',m_{ij},q_j$ and their interchanges force the weights of $e_i'$ and $q_i$ to differ by a common $c'$. The weight on $m_{ij}$ is then $c'$ minus the two exceptional weights. The triples from partitions into three pairs force the sum of the six exceptional weights to vanish. These are exactly the values of a functional killing $H$ with value $c'$ on $h'$. The sign assertion follows by uniqueness. This description reproduces the actual residue character at each individual line divisor in (25), since on its own stabilizer the chosen weight is the given identification itself. Where the cyclotomic sign is nontrivial on that stabilizer the value is zero.


On $X$ (with $p_i$ marked) compare the pullback of (25) with the cup under the intersection form
$$
                              B_i\cup f(u).                               \tag{26}
$$
Here $g\mapsto f_g u$ is an $M$ cocycle since $u$ is fixed after twisting by $\chi$. It is up to the common digit unit the Kummer class of the rational torsion point $u$ for the dual isogeny. Use the common sign of (26) matching the convention for the residue of the cup of an unramified class with a uniformizer. The two classes differ by an element of $\operatorname{Br}(X)$.

In detail, over a line divisor of the axis plane, order the basepoints by a residue extension of degree at most two. Let the incident root be $r=\ell-E_h$. For the marking $i\ne h$, the inertia of $f(u)$ is $r(r\cdot u)$ while $B_i$ is unramified with $r$ projection (18). Thus the residue is exactly the transported character of (25). For the marking $h$ one can still use the preceding calculation since the change in $B$ is the appropriate $f(E_h-E_i)$ up to sign. Its cup with $f(u)$ has zero residue. Indeed the integral splitting along $r$ permits a choice of linear digit section respecting that splitting. On the complementary summand both cocycles are unramified. On the root the two projections are multiples of the same one-dimensional first digit. If $r\cdot u=0$ the second projection vanishes, and otherwise the sign is trivial on this subgroup and alternation gives zero. The calculation applies because the decomposition group preserves the integral splitting. Section changes on these fixed vectors are coboundaries. At tangency the corresponding projection of $u$ is zero, so the same argument applies after the quadratic step. The marked simple point has unramified $B$ there. Elsewhere the classes are unramified by (13) and §14, with the denominator residues in (25) cancelled by the relation. Restriction through the quadratic steps detects residues, so purity gives the asserted difference.


At each of the chosen local marked axes (26) has zero invariant by local duality. Indeed the first class is Kummer by construction, and the second is the dual torsion Kummer. The polarization identifies the residual pairing with the intersection pairing up to a unit. The old local choices consequently have zero sum for every (25). To apply this argument include the spreading exclusions for the **actual** finitely many constant representatives in the difference, as well as all primes at which a term of (25) or its primitive frames is ramified. Outside the original bad set any good marked choice preserves the required evaluations on $X$ modulo constants. Outside the enlarged set proper spreading gives zero for the actual representatives. This explains why no restriction on the constants in the comparison with (26) is necessary.

One may include a parity prime here. Choose a fresh large place inert in the sign field. The general tangency through $z$ gives an open on the smooth geometrically integral polar curve with simple remaining basepoint. There is a rational point of this open over the residue field at large such places. Impose valuation one at this tangency and use the remaining marked point, as in §16. This is compatible with all the sums just proved. The quadratic base change of [e8-parity.md, §9](e8-parity.md) may thus be made after the final specialization.


## 19. Specialization of the axis

Here are the details linking the vertical calculation to the closed-point construction. On vector representatives for the local axes, take the individual invariant sums for the numerators in (25) at the enlarged controls. By §18 every relation among the $\rho_\ell$ annihilates this vector of sums, since the $L_0$ terms cancel. Thus at finitely many further good places use suitable Frobenius vectors $(\rho_\ell(g))$ and scale representatives of safe axes by uniformizer powers to make **all** the individual sums zero. This is exactly the linear operation used for the planes in [conductor_three.md, §1](conductor_three.md). Take axes avoiding all the numerator lines at these new places before scaling.

Pass a general rational parameter line $y(T)=a'+Tb'$ through the open local conditions in $B$, using $a'$ close to the prescribed representatives and $b'$ small there. It can be chosen to avoid all the codimension-two excluded loci on $B$ and to have full finite monodromy on restriction to this line. Indeed take a finite cover carrying the required monodromy, the marked lift and the line data. Over the algebraic closure a general hyperplane pullback of each integral surface component stays integral by Bertini, since its linear system is basepoint free on the finite normalization and has two-dimensional image. The components over the constants keep their original transitive action. This proves the assertion for the full arithmetic quotient. Include the finite levels of [e8-monodromy.md](e8-monodromy.md) needed for the first digit, and the open on which the formulas (13) and (17) specialize. These are open requirements on the rational parameter line. Arrange also that the roots
$$
                      \theta_\ell=-L_\ell(a')/L_\ell(b')
$$
are finite and pairwise distinct. Thus the field of each root is its line field. Use vectors integral outside the controls such that at every additional prime one of the parameters zero and one misses all the numerator lines in a primitive frame. As in §17.2 one chooses $a'$ first, imposing a further finite set of congruences on $b'$.


In this last avoidance use the stronger safe open also excluding tangencies and other bad reductions. Its complement has bounded degree at all remaining primes, so the same congruence argument applies after increasing the original small-prime exclusion. Alternatively for any added finite set we may choose a safe parameter wherever the line has good nonconstant reduction and meets that open. Include in the controls the finite exceptions for this parameter line, in particular the denominators and leading coefficient, index, discriminant, resultant and avoidance exceptions. Choose split separable local monic polynomials of degree $m>27$ prime to three with roots close to zero at the original controls and to a safe parameter at the additional ones. In each cyclic orbit the sum of the ray invariants of their evaluations at $\theta_\ell$ is zero. It is $m$ times the original numerator sum, less the contribution of $L_\ell(b')^m$, zero by reciprocity, with all safe numerator contributions unramified.

For each orbit approximate these local evaluations in $K_\ell$ by an element with only a single prime in its ideal outside the controls, of relative degree one and with Frobenius fixing a cube root of the unit representing $\kappa_\ell$. Indeed in the cyclic case the ray class is compatible with the trivial Frobenius by the preceding zero sum. In the noncyclic case the common abelian quotient with the ray field is at most the sign, and a root-fixing element of either required sign exists. This is the ray class and Chebotarev argument of §1 cited above. Use distinct underlying primes for distinct orbits. Chinese remaindering gives a polynomial $R'$ of degree below 27 with these evaluations. It is integral off the controls. Let $G'$ be the monic product of all 27 linear factors. Use a monic polynomial of degree $m$ of the form
$$
                          J'=R'+G'Q' .
$$
The coefficients of the monic $Q'$ can be chosen integral outside the controls and approximating all the prescribed local polynomials by division. They may simultaneously be chosen by integral Hilbert irreducibility to preserve the entire indicated finite cover.


Indeed the incidence of a root $\alpha$ of $J'$ with the free coefficients is birational to the product of the parameter line and affine space, by solving for the constant term of $Q'$. Its field has degree $m$ over the coefficient field since $J'$ is irreducible there, being linear in that constant term with coprime coefficients. The composite with the finite cover has degree multiplied by the full degree on the parameter line. Hilbert specialization of this composite preserves both degrees, so the specialized root field has degree $m$ and the desired monodromy. The local polynomial choices can include the usual dense open exclusions.

At a new prime off the controls, the specialized axis either misses every line divisor or meets exactly one at a simple valuation with a degree-one residual root of $G'$. This follows as in §17.4 from the resultant and the prescribed ideals. In the latter case $\kappa_\ell$ is locally zero by the root-fixing condition. In the former case §16 applies at good and simple tangency reductions. In testing unramifiedness or the vanishing of a projection it is enough that the displayed Kummer formulas hold as identities on the specialized number field, with units computed on its good integral frame. No extra branch from the initial choice of a cochain representative matters. The parameter line avoids the exceptional codimension-two strata after spreading. This gives the untwisted two-digit Selmer condition on the specialized Prym over a field of degree prime to three. If needed, use the fixed quadratic extension described in §18 to obtain odd parity. The marked lift restricts with all its local conditions.

**Scope of §§13–19.** Subject to the indicated geometric identifications and local inertia inputs, the argument constructs $X_2$ on the **original** pencil Prym over a fixed field, before any auxiliary scalar characters are chosen. It does not deduce from this that the class is genuine, and it supplies no transfer of genuine classes from a different twist without further input.


## 20. All prescribed initial polynomial moments once the untwisted lift is fixed

Suppose the untwisted $x^0=\eta+\lambda\xi^0$ is a Selmer lift on the fixed pencil, retaining odd parity as above. For $U=\mathbf F_3^r$, $I=U^\vee-\{0\}$ and $0\le m<2r-1$, let
$$
 W_m=\{b\in\mathbf F_3^I:\ \sum_i P(i)b_i=0
                   \text{ for every polynomial }P\text{ of degree }\le m\}.
$$
It contains the linear functions since the sum over the whole vector space of a monomial of positive degree below $2r$ is zero, and omitting zero does not change that sum. Use the simultaneous module of [conductor_three.md, §21.2](conductor_three.md) with $W_m$ in place of $\mathcal L$ on the **differences** from the constant baseline $B^0=-\xi^0$. Then one may arrange on the nonzero scalar twists initial two-digit Selmer lifts with
$$
                (\xi_i(g)-\xi^0(g))_i\in W_m\otimes M\quad\text{for every }g.
$$
In particular the average is the prescribed cocycle and all nonconstant monomial moments through degree $m$ vanish literally. On the joint kernel of the residual data, $f$, the vector scalar $a$ and $x^0$, the readings $(\xi_i(g))_i$ can be made to surject onto $W_m\otimes M$.


Indeed use just the final split-prime step in §8, with initial global difference zero, all old tuples zero and no $Q_0$. Require splitting of all fixed data including $x^0$ at these primes. The columns
$$
       (e_j,b),\qquad b\in W_m\otimes M,\qquad
                 \operatorname{supp}(b)\subset\{i:i_j\ne0\}
$$
are Galois-stable for the affine action and locally allowed. The Frobenius target is proportional to the entire column as in §8. At an active index this gives the local section with the appropriate centre, and at an inactive index both readings are zero. The old local lifts are unchanged in cohomology up to the scalar frame. Thus the same alternating-form reciprocity and padding argument gives the assertions once the columns span.

To check spanning it suffices by duality to test a scalar-valued function $P$ on $I$ agreeing on each $\{i:i_j\ne0\}$ with a polynomial of total degree at most $m$. Extend it to zero arbitrarily and write its unique reduced polynomial with each exponent at most two. On the indicated set one reduces $i_j^2$ to one, giving the unique expression with degree at most one in that variable. Hence every coefficient above degree $m$ with an exponent one vanishes. For the remaining coefficients $c_\alpha$ above degree $m$ one has $c_{\alpha+2e_j}=-c_\alpha$ whenever $\alpha_j=0$. All high all-even multi-indices connect to the all-twos multi-index by such steps. Their contribution above degree $m$ is therefore that of a multiple of $\prod_j(1-i_j^2)$, the indicator of the excluded origin. Subtraction gives a polynomial of degree at most $m$ on $I$ as required. The split inertia columns with zero scalar in aggregate give the asserted joint image. This is an **initial** statement and does not address the later pairings on an average that is now fixed.


## 21. An auxiliary rational divisor for the third-digit pairing

There is a strengthening of §§13–19. Before the last specialization one can make the **untwisted** value of (24) of [e8-stop.md](e8-stop.md) vanish on all the common inflated opposite classes occurring there. This uses the tritangent controls of §17.1 a second time. The scalar reduction below uses the finite calculation of [e8-affine.md, §6](e8-affine.md), checked independently on the fifty subgroups. The author of [conductor_three.md](conductor_three.md) also identified the auxiliary pole calculation independently.

Continue over $K$ as at the end of §17, and at first use the generic axis over $K(B)$. The residual finite group is $G_X'\times S_3$, where $G_X'$ includes the sign field. Consider the subspace of $H^1(G_X'\times S_3,M\chi)$ with zero restriction on $(g,1)$ for the cyclic subgroups in a Sylow three-subgroup of $G_X'$. The condition is necessary for the common opposite space after the probes of [e8-affine.md, §6.2](e8-affine.md). Every such class is cyclically trivial and has a representative
$$
                          y=\gamma H,\qquad
                   \gamma\in Z^1(G_X',\mathbf F_3(\chi)).                 \tag{27}
$$
Indeed by the $S_3$ calculation these are classes on $P_0\chi$. Their images on $P\chi$ restrict to a Sylow subgroup as cyclically trivial classes, so by §6.1 cited above they are character multiples of $H$ there. Corestrict and divide by the index, obtaining (27) on $P\chi$. The map on first cohomology from $P_0\chi$ to $P\chi$ is injective since $H^0(K,\mu_3)=0$. The same criterion gives cyclic triviality on $P_0\chi$ itself, hence local triviality whenever the action on the lines and sign is unramified. Fix linear representative choices throughout.


Let $J$ be the permutation space on the 27 lines, with coordinatewise multiplication, trace $\operatorname{tr}$ the sum, and $\mathbf1$ the constant vector. Choose $u\in J\chi$ satisfying
$$
                               du=\gamma\mathbf1 .                          \tag{28}
$$
Indeed on a stabilizer of a line $\ell$ every element $g$ of positive sign has $\gamma(g)=0$, by pairing the cyclic coboundary on $P_0$ with $\ell$. Hence the class of $\gamma$ restricts trivially to that whole stabilizer. This proves (28) by Shapiro. In coordinates $u_{g\ell}=\chi(g)u_\ell-\gamma(g)$.

Put the classes $\kappa_\ell$ of (18) together as a cocycle $\boldsymbol\kappa$ in $J\chi$ over $K$. Its trace class is zero. Indeed the line vector sum is $9H$, the scalar $\log F(z)$ is repeated 27 times and each tritangent occurs three times. Choose a representative with **literal** trace zero by changing it by the coboundary of an arbitrary vector lifting the required scalar. Define the ordinary character
$$
                w_y(g)=\operatorname{tr}(\boldsymbol\kappa_g\,u)
                      =\operatorname{tr}(\boldsymbol\kappa_g\,g u).
                                                                         \tag{29}
$$
The equality and cocycle identity follow from (28) and trace zero, or by taking the derivative of $\operatorname{tr}(\boldsymbol\kappa\cup u)$. Use the fixed identification $\mu_3^{\otimes2}=\mathbf F_3$.


**Independence.** The map $y\mapsto w_y$ is injective modulo the span of the ordinary ray characters $\rho_\ell$ in §18. Suppose $w_y$ is a combination of these characters. Restrict to the line and sign splitting field. As in §18 we get
$$
                   \sum_\ell (u_\ell-\tilde e_\ell)\kappa_\ell=0 .
$$
The isolated tritangent primes again give zero triple sums of the weights. Thus $u_\ell-\tilde e_\ell=D\cdot\ell$ for $D\in P_0$. The vector $\tilde e$ is invariant in $J\chi$. Taking differentials in (28) and using spanning of the lines gives
$$
                           \chi(g)g D-D=\gamma(g)H.
$$
So $y$ is zero. This proves the asserted independence, including when the ray space is zero.

### 21.1. A scalar expression for the obstruction

Use the finite-module conventions of [conductor_three.md, §22](conductor_three.md), with $x$ the two-digit lift of §15. Choose a normalized cochain lift $\widetilde x$ through the third digit, using a set section sending zero to zero. Let
$$
            O=d\widetilde x\in Z^2(K(B),M),\qquad O_H=H\cdot O .
$$
Our scalar choice of the intersection identification or of the digit introduces only a fixed nonzero factor in the comparison below. Choose the digit section isotropic so that $f$ is self-adjoint. With $L_0$ a general rational linear form in the axis plane put
$$
          Z=(\log (L_\ell/L_0))_\ell\in Z^1(K(B),J\chi).
$$
There exist a constant $c\in Z^2(K,\mathbf F_3)$, a unit $\epsilon\in\mathbf F_3^\times$ and a cochain $A\in C^1(K(B),\mathbf F_3)$ such that
$$
             O_H=c+\epsilon\operatorname{tr}(\boldsymbol\kappa\cup Z)+dA.
                                                                         \tag{30}
$$


Indeed away from the line and tangent divisors the action through three digits is unramified by the geometric monodromy hypothesis, and $x$ is unramified by (13) and (17). To see this even when no local root is fixed, the ordering extension is unramified there, so inertia can be computed upstairs. At a line divisor of incidence with $p_h$, pass to the at most quadratic step and mark $p_i$ with $i\ne h$. The boundary class restricted to the bottom inclusion of (17) is given up to a fixed nonzero factor by $f\cup B_i$, by the second sequence of (63) in [conductor_three.md](conductor_three.md). Changing the two-digit representative by a coboundary has no effect on this class. Thus $O_H$ is represented there by the cup of $f(H)$ with $B_i$. The inertia of the former is the root $r_{\ell h}$ since $H\cdot r_{\ell h}=1$. The latter is unramified with that root projection $\kappa_\ell$. At tangency take the simple remaining point and order by the quadratic step. The tangent root pairs trivially with $H$ so the residue there is zero. The quadratic steps detect the residues. This proves equality of all residues with the indicated trace term for a common choice of $\epsilon$, including zero residue at $L_0$ by the trace-zero identity. Unramified degree two on the rational plane with constant coefficients comes from $K$ by homotopy invariance. This proves (30).


We can require $A$ unramified as a cochain at every divisor away from the line and tangent divisors. Indeed there $dA$ is unramified as a cochain, also at $L_0$ since the inertia increment in $Z$ is a multiple of $\mathbf1$ and the trace of $\boldsymbol\kappa$ vanishes literally. Thus $A$ on inertia is a homomorphism with residue in $H^0(K(D),\mathbf F_3(-1))$ at each such divisor $D$. A nonzero residue requires the divisor to split over $K(\mu_3)$. Each can be removed by a global $\mathbf F_3$ character ramified just there. Over $K(\mu_3)$ use the Kummer class of the ratio of the two conjugate equations of equal degree. The sign of inversion cancels the cyclotomic sign upon conversion to a constant character, which descends through the quadratic extension. Take the multiple giving the desired residue. There are only finitely many to remove. Here and below unramifiedness of a cochain means that it factors through the residue group locally. In this argument it follows from zero inertia values and the unramified differential.

Choose a constant two-cochain $p_c$ with $dp_c=c\cup\gamma$, possible by cohomological dimension at three. Put
$$
 p_y=p_c+\epsilon\operatorname{tr}(\boldsymbol\kappa\cup Z\cup u)+A\cup\gamma.
                                                                         \tag{31}
$$
By (28) and (30), $dp_y=O_H\cup\gamma=\langle O\cup y\rangle$. The finite-module pairing is, up to a fixed unit, the sum of the invariants of
$$
             p_y-\langle(\widetilde x-\widetilde x_v)\cup y\rangle         \tag{32}
$$
for local Kummer cocycles $\widetilde x_v$ through the third digit projecting to $x$. Use the cochain comparison of [conductor_three.md, §22.1](conductor_three.md). At places with $y=d m_v$, (32) is cohomologous to $p_y-\langle O,m_v\rangle$ by the cup differential.


### 21.2. Local evaluation outside finitely many controls

After the usual spreads the only contributions of (32) at new primes will come from the single **rational** divisor $L_0=0$.

At an incidence with $\ell$ the line is fixed by the decomposition group, so $y=d(u_\ell H)$ there, using the indicated coordinate of (28). The class in (32) equals the class of
$$
 p_c-c\,u_\ell+
     \epsilon\operatorname{tr}\big(\boldsymbol\kappa\cup Z\cup
                                   (u-u_\ell\mathbf1)\big).
$$
The terms with $A$ cancel modulo a coboundary. The only possible ramification in $Z$ occurs on the $\ell$ coordinate, whose paired coefficient vanishes. Thus the local invariant is zero. The cube-root condition of §19 is still used to secure local Kummer membership.

At a good reduction avoiding all the displayed divisors take an unramified local lift and all terms are unramified. At $L_0$ away from the other divisors the same holds except for the common denominator term in $Z$. Its contribution is
$$
               -\epsilon\operatorname{inv}_v
                              \big(w_y\cup\log L_0(a_v)\big),               \tag{33}
$$
where $a_v$ is any primitive frame of the axis at this prime. Indeed in $Z$ the common denominator is multiplied by $\mathbf1$, and replacing $g u$ by $u$ in its traced coefficient does not matter, by (28) and literal trace zero. The numerator unit terms are unramified. This proves (33), with the same convention for the invariant throughout.


For the tangency calculation work first on the henselization at its generic point and separate the double pair by the ramified quadratic step. The residue field is unchanged and does not contain $\mu_3$, since the tangency divisor is geometrically integral. The polar curve is smooth and connected for general $z$ and maps dominantly to this divisor. Mark the remaining simple point. By (13), (17), $x$ is cohomologous here to a bottom inclusion of an unramified class whose projection on the tangent root is zero. Indeed the ratio term is a principal unit. Use the integral complement of that moving summand to represent this class by an unramified cocycle. Choose an arbitrary unramified cochain lift on that complement through the third digit, then add a coboundary lifting the change of two-digit representative. This gives a cochain $\widetilde x'$ projecting literally to $x$ with $O'=d\widetilde x'$ unramified. Set
$$
                 D=\widetilde x-\widetilde x',\qquad A'=A-H\cdot D .
$$
Its scalar differential $dA'=H\cdot O'-c-\epsilon\operatorname{tr}(\boldsymbol\kappa\cup Z)$ is unramified. As before the inertia of $A'$ is a character with residue in $H^0(-,\mathbf F_3(-1))$, which here is zero. Hence $A'$ is unramified. Formula (31) with $A'$ thus gives an unramified adjusted primitive $p_y'=p_y-\langle D\cup y\rangle$.


These finite identities spread as in §6, now on the normalization ordering the double pair. After removing codimension two downstairs, shrink the neighborhoods of the generic divisor so that the unramified cochains come from finite étale data on the neighborhoods. The defining identities hold on the punctured neighborhoods. A new local specialization of tangency type lies in this calculation after at most the same quadratic step, by Hensel lifting. The residual action is then unramified, and (27) is a cyclic coboundary. The local invariant in (32) is the invariant of $p_y'-\langle O',m_v\rangle$, zero by unramifiedness. Restriction through degree two detects it. This proves the asserted calculation on the entire generic tangency stratum needed in §19.

For precision concerning representatives, (32) is invariant in cohomology under changing the geometric place used to evaluate the finite data. One can work on the finite group carrying the action, $x$, $\widetilde x$, $y$, $O$, and $p_y$. Above it take the group of all third-digit lifts of $x$, an extension by the last $M$. There the tautological third-digit cocycle $x_3$ makes
$$
                       p_y-\langle(\widetilde x-x_3)\cup y\rangle
$$
an ordinary cocycle. Inner conjugation in that group, with coefficient transport, preserves its class. A conjugated lift is still Kummer locally, since this changes its transported abelian-variety cocycle by a coboundary. Any two local Kummer lifts of the prescribed two-digit cocycle give the same invariant by local duality against a local Kummer $y$. This also verifies compatibility of the spread and the various choices of the marked branch.


### 21.3. Simultaneous realization

Repeat §§18–19 with the enlarged finite data, using $L_0$ above as the rational denominator there. Include all the additional spreading places. First fix the marked local axes and their neighborhoods as before. Retain the subspace of (27) satisfying the local opposite Kummer conditions there. This space is unchanged by sufficiently small perturbations. Indeed the relevant finite étale data over a good characteristic-zero axis specialize locally constantly, and a local Kummer witness extends to nearby axes by smooth lifting of a local point and the finite étale division map. The Kummer subspaces themselves are locally constant, by the same argument in both dual groups and their orthogonality. At places with unramified lines and sign every such $y$ is already locally zero. The parity prime can be included. Denote by $Q(y)$ the sum of (32) at these controls, in the chosen invariant convention. These sums are linear in $y$ and constant on suitably small neighborhoods by the same finite-data argument.

Choose vector representatives $a_v$ for the axes. In addition to making the individual numerator sums of §19 zero impose
$$
        \sum_{\mathrm{controls}}\operatorname{inv}_v
                  (w_y\cup\log L_0(a_v))=-\epsilon^{-1}Q(y)                \tag{34}
$$
for all retained $y$. This is possible. At additional good places where all data are integral choose axes in the safe open with all displayed values units and with a marked point. Scaling a representative by a uniformizer power changes the sums by a multiple of the vector of the $\rho_\ell$ and $w_y$ evaluated on Frobenius. It leaves the **projective axis** unchanged. In particular (32) is unchanged and is zero there. The only linear dependencies in these characters are among the $\rho_\ell$ alone, by §21, and the old sums satisfy those dependencies by §18. Chebotarev thus realizes both requirements. All sets of places here are finite.


In the interpolation in §19 include the extra factor corresponding to $L_0$, with no root-fixing condition, and use $m>28$ prime to three (for example $m=29$). Include all additional denominator, dependence and resultant primes in the local interpolation controls using primitive safe frames there, so that neither (34) nor the numerator sums acquire new contributions. In the line-choice avoidance argument include the divisor $L_0=0$. The extra interpolation value can have a single additional prime by the ordinary ray class theorem. Hilbert specialization is unchanged. Use the resulting vector representative $a'+\alpha b'$ over the degree-$m$ field. At all places off the controls it is primitive, since the two vectors have independent reductions and the parameter is integral.

The old controls contribute $m Q(y)$ in (32), by the local splitting and approximation. Only (33) can contribute further. By ordinary reciprocity for $w_y\cup\log L_0(a'+\alpha b')$ its contribution summed off the controls is $\epsilon m$ times the left side of (34). Thus the total is zero. The full residual finite group has been preserved, so the indicated subspace still includes all the common opposite classes. The optional parity quadratic change can be made disjoint and split at all original bad controls for the line and sign action. The same classes and conclusions then persist by restriction, since no newly eligible class can arise at a split old control.

This gives the untwisted two-digit Selmer lift together with vanishing of its marked third-digit pairing on the common opposite space. The argument only uses the residual classes specified at the beginning of §21. It does not assert vanishing on arbitrary opposite Selmer classes of the original pencil.
