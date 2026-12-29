> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2737–3011*

## 41. A cubic intermediate field and a restriction on the comparison there

### 41.1. Exact scalar action by cubing

Here is a useful exact way of killing the B section defect in §40.6. It comes with a constraint on the first comparison over the intermediate field, described below.

Use a new central C of order nine, inverted by c, and set \(B=C^3\). Take a primitive horizontal order \(3n,\ 3\mid n\), with \(X^n=\zeta\) on the actual point group under consideration, including the lifts of the selected free lattice. Require that the old torsion is T killed by three and fixed by X and C. On a chosen saturated free packet suppose \(C^3=\zeta\) rationally. One can take an X-field subpacket on which \(C=X^{a n/3}\) with \(a=1,4,7\). These three possibilities exhaust it since X generates the primitive cyclotomic field and \(u^3-\zeta\) has distinct roots there. On the preimage of this subpacket in actual points,
\[
             U=C X^{-a n/3},\qquad (U-1)P\subset T,\qquad
             (U-1)T=0,\qquad U^3=1.
\]
The last equality follows by cubing \(1+(U-1)\). Thus \(B=X^n=\zeta\) **on actual lifts**. Any old-cyclotomic linear section is B-equivariant. This calculation does not give a simultaneous equality on the saturation of the sum of the three subpackets.

Over the intermediate field cut out by the reduction of C modulo three, B supplies an additive scalar character b. A full C inertia becomes B inertia. Thus a pure scalar \(bT\) over that field is conceivable when the normalized old Frobenius is deep on this inertia. The comparison on the intermediate field is subject to a further restriction even in the wholly commuting case.


### 41.2. A Jordan block obstruction for a cyclic first comparison

The following is a linear lemma in characteristic three. Let \(V\) have an order-dividing-three operator \(\tau\), an involution c with \(c\tau c^{-1}=\tau^{-1}\), and put \(D=\tau-1\). Suppose
\[
 \dim V^\tau\ \text{is even},\qquad
 \dim(V^\tau\cap DV)\ \text{is odd}.
                                                               \tag{RT76}
\]
Let \(U\) be a two-plane in \(V^\tau\), stable under c, with \(U\not\subset DV\). Then there is no symmetric bilinear form on V with radical U which is \(\tau\)-invariant and changes sign under c.

Indeed, if it exists, every Jordan size on \(V/U\) has even multiplicity. To see this let \(D_-=(\tau-\tau^{-1})/2\), a nilpotent with the same Jordan sizes as D, skew-adjoint for the nonsingular form on \(V/U\) and negated by c. On
\[
 P_j=\ker D_-^j/(\ker D_-^{j-1}+D_-\ker D_-^{j+1})
\]
the pairing \((u,D_-^{j-1}v)\) is nonsingular. Its radical before quotienting consists precisely of u for which \(D_-^{j-1}u\) lies in \(\operatorname{im}D_-^j\), by skew-adjointness. Writing it as \(D_-^j w\) puts \(w\) in \(\ker D_-^{j+1}\) and gives the asserted description. On even j this pairing is alternating. On odd j it changes sign under c and the two signs are isotropic and perfectly paired. In each case \(\dim P_j\), which counts size-j blocks, is even.


Now the number of blocks on \(V/U\) is
\[
        \dim V^\tau-2+\dim(U\cap DV).
\]
It must be even, forcing \(U\cap DV=0\). Thus U removes two blocks of size one and leaves all the longer blocks. Equivalently, the dimensions \(\dim D^i(V/U)=\dim D^i V\) agree for every \(i\ge1\). The number of blocks of size at least two therefore remains odd by (RT76), a contradiction.

Here are precise hypotheses for applying (RT76) to the proposed intermediate field. They separate the linear assertion from any arithmetic realization. Write \(W\) for the ordinary lower first space, \(V\) for the ordinary first over the cubic field, and assume the following control properties.

* The lower dimension is even. The torsion in the coefficient module is one-dimensional on both fields. The kernel on W of restriction is the line \(c_0T\) of the cubic character.
* The invariant space of V is the restriction of W plus one independent scalar \(bT\). In particular b is the next digit of \(c_0\). This line is detected outside \(DV\). For example, evaluation on a cube of a lift of the cubic generator acting trivially on the old residual coefficients annihilates \(DV\), and gives a nonzero value on \(bT\). Indeed conjugating this cube by that lift fixes it, and coboundaries evaluate to zero there. The same argument works with a projection to a trivial summand detecting T.
* The subspace \(V^\tau\cap DV\) is the restriction of the kernel of a first alternating pairing on W, with \(c_0T\) in this kernel. This is the two-digit control hypothesis for the first deformation by \(c_0\). It requires the indicated local lift and division assertions. It is not presumed merely from an equality of Euler characteristics.

The second condition gives even invariant dimension. The third gives odd dimension for the subspace of invariant vectors in the image of D, since an alternating form has even rank, W is even-dimensional and one line is lost on restriction. These are exactly (RT76).


In particular take a proposed commuting comparison with X, Y, C and no H marker, or the pure part of a comparison with markers when the listed control properties hold. If the active places are stable under \(\tau\) and the weights are constant on its orbits, the symmetric form
\[
                       G(u,v)=\sum_i a_i\beta_i(I_i u,I_i v)
\]
is \(\tau\)-invariant. With the opposite weights at c mates it changes sign under c. One cannot make its radical exactly \(U=\langle xT,bT\rangle\) over the cubic field under the hypotheses above. In particular, replacing the problematic extra cubic scalar by the cube of a horizontal ninth root, although solving the indicated section problem, does not suffice for that first comparison.

The same obstruction applies at any generic tilt where the quotient by the two lifted scalar classes carries such a nonsingular symmetric pairing with the same cyclic Jordan counts. A different local comparison on the cubic sheets, or a failure of two-digit control, must be checked before using the lemma there.


## 42. The two polarizations of an independent order-27 group

Here is a different way to remove the residual B obstruction. It gives an exact algebraic exclusion for a single horizontal line under a pair of minimal first comparisons. It also gives a sum bound useful without minimality. This section makes no assertion about realizing both first comparisons. The sign in the Fourier argument matters.

### 42.1. Group and exact hypotheses

Keep the order \(3n\) horizontal X of §41 and \(X^n=\zeta^{\pm1}\) on the **actual** lifts including T, where \(T=k T_0,\ cT_0=T_0,\ k=\mathbf F_3\). Let \(O=\mathbf Z_3[\zeta]\), \(\lambda=\zeta-1\), \(O_n=O[X]/(X^n-\zeta^{\pm1})\), \(K_n=\operatorname{Frac}(O_n)\), and \(t=X-1\). Thus \(O_n\) is a DVR with \(\lambda=t^n\) times a unit. A sufficient old hypothesis for this exact action is the shallow unit X inertia of **quartic_centralizer** §165.

Independently of X use the exponent-three Heisenberg group
\[
       UVU^{-1}V^{-1}=B,\qquad B\ \text{central},\qquad
       U^3=V^3=B^3=1.
\]
Let c invert X, U and B, fix V and act on O by conjugation. Work on a rational point packet on which B acts by \(\xi=\zeta^\epsilon\), \(\epsilon=\pm1\), with the stated T the entire old torsion on the upper lattice, fixed by the deck group. Use saturated rational intersections with the point lattice modulo torsion. Write \(L_U,L_V\) for the lattices in the U-fixed and V-fixed rational spaces of this packet. Suppose c preserves the packet. The assumption on X makes the lattices free over \(O_n\).


Require that any lift \(\tilde p\) of a point \(p\in L_U\) is U-fixed and similarly for V. It suffices to have one good inertia U, respectively V, acting on all actual points with injective reduction on T. Indeed \((U-1)\tilde p\) belongs to T and has zero reduction there. This argument works also when the inertia is at a different conjugate place from a prescribed one, by transporting the place first.

Define the intrinsic error \(\eta(p)=(B-\xi)\tilde p\) on the upper torsion-free lattice. It takes values in T and factors through reduction modulo t. It is independent of the lift, because the two operators agree on T. It satisfies
\[
  \eta(Up)=\eta(Vp)=\eta(p),\qquad \eta(cp)=-\eta(p).
\]
For the sign use \((B^{-1}-\xi^{-1})=-B^{-1}\xi^{-1}(B-\xi)\) and that \(B,\xi\) act trivially on T. These assertions apply on both sublattices, with the restriction names \(\eta_U,\eta_V\).

### 42.2. The Fourier relation including the missing torsion digit

Put
\[
    F=1+V+V^2,\quad G=1+U+U^2,\quad
    P=F/\lambda:\ L_U\otimes K_n\longrightarrow L_V\otimes K_n .
\]
On the rational spaces \(GF=3\) on the first, and \(FG=3\) on the second. For example \(U V^j p=\xi^j V^j p\) for a rational U-fixed vector. Thus \(P^{-1}=(\lambda/3)G\). Both \(P\) and \(P^{-1}\) are a unit times the corresponding norm divided by \(\lambda\).


One has the two vanishing assertions
\[
    \eta_V(L_V\cap t P L_U)=0,\qquad
    \eta_U(L_U\cap t P^{-1}L_V)=0 .                              \tag{RT77}
\]
To prove the first, let \(q=tFp/\lambda\in L_V,\ p\in L_U\), and choose actual lifts. Rationally \(Fp=(\lambda/t)q\), so
\[
               t F\tilde p=\lambda\tilde q
\]
holds **on the lifts**, since the error before multiplying by t was in T. The same argument would not apply to the claim \(F\tilde p=\lambda\tilde q\) without t. In the actual group we have, up to T,
\[
          (U-1)\tilde q
                = t\sum_{j=0}^2 {\,\xi^j-1\over\lambda} V^j\tilde p .
\]
Indeed the displayed coefficients are integral and the equality holds rationally. Apply \(V-1\). On the right, cyclically shifting the index gives
\[
   t\,{\xi^{-1}-1\over\lambda}
             \sum_{j=0}^2 \xi^j V^j\tilde p
     =t\,{\xi^{-1}-1\over\lambda}U F\tilde p
     =(\xi^{-1}-1)U\tilde q ,
\]
where t kills any torsion difference in the first equality. On the left use \(V\tilde q=\tilde q\), obtaining
\[
        (V-1)(U-1)\tilde q=(B^{-1}-1)U\tilde q
                        =(\xi^{-1}-1)U\tilde q-\eta_V(q).
\]
This proves the first assertion. Interchange U and V, invert B, and absorb the unit in \(P^{-1}\) for the second. The use of exact U and V invariance here is essential.


Let \(\mathcal L=L_U+P^{-1}L_V\) in the common U rational space. Then (RT77) means that \(\eta_U,\eta_V P\) on their own domains descend to linear forms on the respective images in \(\mathcal L/t\mathcal L\). Indeed \(L_U\cap t\mathcal L=t L_U+(L_U\cap tP^{-1}L_V)\), and likewise for the other side. The two forms have opposite signs there. In fact \(cPc^{-1}=(\lambda/\bar\lambda)P\), with \(\lambda/\bar\lambda\equiv-1\bmod t\). Hence \(\eta_U\) has sign minus and \(\eta_V P\) has sign plus. Both domains are c-stable. Each form extends in its sign to all of \(\mathcal L/t\mathcal L\) by linear algebra and the two idempotents of c.

In particular, in rank one over \(O_n\), **at least one of \(\eta_U,\eta_V\) vanishes identically**. This includes intermediate gluing. In one-dimensional notation, if \(Fp\) has order a in \(L_V\) for a generator p of \(L_U\), (RT77) kills one error when \(a<n\) and the other when \(a>n\). The sign argument is needed for \(a=n\).

A single c-stable rank-one choice here is available in any nonzero such rational packet. The U-fixed space is nonzero since its three U eigenspaces are transitively exchanged by V. It is preserved by c. Take a nonzero c-eigenvector for the underlying rational action of c and its \(K_n\)-span. Include the three V translates of this line. They span a c-stable group subpacket with the required rank-one U and V fixed spaces. Saturated intersections preserve the hypotheses on actual lifts.


### 42.3. A conditional exclusion with two minimal first spaces

Here is the direct application without any second horizontal coordinate. Let \(E_U\) be the degree-three field cut out by the V coordinate, so its residual deck group is \(\langle X,U,B\rangle\). Define \(E_V\) by interchanging U and V. Let x and b denote the exponents of X and B modulo three on the relevant subgroup. Suppose in addition to §42.1 that the ordinary first comparison over **each** of these fields gives a space
\[
                          W_S=\langle xT_0,bT_0\rangle ,
                           \qquad S=U,V.                        \tag{RT78}
\]
The required comparison is for the upper Kummer cocycle at its closed X-coordinate when the scalar section error \(\eta_S\) vanishes. In particular it must include its old protected conditions. Suppose also that the full actual upper torsion is as stated in §42.1, that the intersections are saturated in the upper free points, and that the comparison permits ordinary coboundary changes.

Then no such nonzero rational packet exists. Indeed choose a rank-one subpacket and the side with \(\eta_S=0\). There is an \(O_n\)-linear section of the free lattice because it is free over the DVR and \(X^n=\zeta^{\pm1}\) holds on actual lifts. This section is S-equivariant by inertia, and B-equivariant because its action is exactly the scalar \(\xi\). Thus the section is equivariant on the whole subgroup. Take the nonzero t-socle of the free rank-one lattice modulo \(\lambda\), represented by \(t^{n-1}p\) with p primitive. Its image modulo \(\lambda\) under the section is invariant on this subgroup. Its upper Kummer class is nonzero modulo the image of old torsion by saturation.


For clarity the descent to a genuine first cocycle uses the full equivariant section s, not just invariance of a Kummer class. Write \(p_0=t^{n-1}p,\ P_0=s(p_0)\) and choose a division point \(R_0\) with \(\lambda R_0=P_0\). Then
\[
        g\longmapsto gR_0-R_0-s\left((g-1)p_0/\lambda\right)
                                                               \tag{RT79}
\]
is a cocycle valued in the old residual representation. The argument of s is integral by the invariance of \(p_0\bmod\lambda\), and is a 1-cocycle since the lattice embeds into its rational space. On the upper group the last term vanishes. By the comparison, (RT79) lies in (RT78), whereas both scalar classes restrict to zero on the upper group. This is the contradiction.

Several local calculations for this comparison are immediate. At a good site where the indicated S is inertia with no other selected inertia, (RT79) is unramified since the lift itself is S-fixed. At an S site which splits in \(E_S\), the three conjugate inertia generators can be \(S, SB, SB^{-1}\) up to units. On the two nontrivial sheets the inertia displacement is a unit times \(\lambda\). If normalized Frobenius in the selected group is one and the old Frobenius is one modulo \(\lambda^2\) on the good summand, the ordinary reading has zero Frobenius. Indeed every actual lift there has reduction killed by \(\lambda\), hence its division point has reduction killed by \(\lambda^2\). The correction in (RT79) is zero on that Frobenius. At a good site with unit X inertia and normalized Frobenius one, the section point \(P_0\) reduces to zero for \(n>1\), by X-invariance of reduction. An old Frobenius which is the identity modulo \(\lambda\) suffices there. All local claims presume that the cohomology summands being used are the stated good ones and that reduction detects their residual readings.


### 42.4. More than one horizontal line

The Fourier obstruction survives on the chart with an additional central anti-coordinate Y commuting with this Heisenberg group and X. Suppose that on a packet of rank r over \(K_n\) on each polarization, \(Y_i=X^{e_i a_i}\) on the rational lines with \(e_i>1\). No integral splitting between them is needed. Define on the **point** side \(z=(Y-1)/t\), and for each of the lattices \(A=L_U,P^{-1}L_V,\mathcal L\) in §42.2 use
\[
                  A^\flat=\bigcap_{j=0}^{r-1}\{p:z^jp\in A\}.
\]
The monic polynomial \(\prod_i (Z-(Y_i-1)/t)\) of z has nonleading coefficients divisible by t. Consequently \(A^\flat\) is a full lattice stable by z, with \(z^r=0\) on its reduction. It is c-stable since \(czc^{-1}=XY^{-1}z\), with X and Y preserving A. On this reduction c commutes with z since \(Y=1+t z\). For either error let \(l_S\) denote the dimension of the span, on the corresponding \(A^\flat/t A^\flat\), of the functionals \(p\mapsto\eta_S(z^j p)\) for all j, transporting the V case by P.

Then
\[
                                l_U+l_V\le r.                  \tag{RT80}
\]
Indeed the two extensions from §42.2 restrict to opposite signs on \(\mathcal L^\flat/t\mathcal L^\flat\). Their z-spans retain these signs. Each respective restriction to \(A^\flat/tA^\flat\) cannot increase the dimension even if the inclusion of lattices is no longer injective on reduction. The sum of the two sign dimensions on the larger lattice is r.


The same dimensions occur on the dual chart. Write \(\Lambda=\operatorname{Hom}_O(A,O)\) with contragredient action and \(\Lambda^\#=\sum_{j<r}z^j\Lambda\). Under evaluation the transpose of z on points is \(XY^{-1}z\), so \(\Lambda^\#\) and \(A^\flat\) are O-dual by duality of sums and intersections. The reduction \(\Lambda^\#/t\Lambda^\#\) is perfectly paired with \(A^\flat/t A^\flat\) by evaluation on \(t^{n-1}p\) modulo \(\lambda\): in the full reduction modulo \(\lambda\), this is the perfect pairing against the t-socle. For an integral lift \(\widehat\eta\in\Lambda\), the divided error
\[
                        C=t\widehat\eta/\lambda
\]
belongs to \(\Lambda\) since t annihilates the original error. Under the pairing just described it acts by
\[
    C(t^{n-1}p)=\widehat\eta\left({(X^{-1}-1)t^{n-1}\over\lambda}p\right).
\]
The multiplier of p is a unit reducing to a nonzero scalar modulo t. Thus C represents the same functional up to a nonzero scalar, and the transpose of z on the reduction is z. In particular (RT80) bounds precisely the lengths generated by such divided errors, not merely those of the undivided socle rows.

For the rank-r argument the needed lower bound on each side is \(l_S\ge r-O(1)\) (or \(r-o(r)\)). The case of a commuting X,Y tower with the same first tests as §40.5 admits the following conditional criterion. Assume uniform upper generation modulo torsion and uniform bounds on the ordinary first list, that the X,Y retraction is available as in §168 of **quartic_centralizer**, and the only section error is from B on each polarization. At the active places the exponents are \(I=X,\ F=Y^{a_i}\), with the extra group split, and at the passive sites use the scalar and local hypotheses of §40.5 with no h coordinate.


At each fixed r take n large. On \(\Lambda^\#/t\Lambda^\#\), quotient by \(k[z] C\). There the raw section cochain is a genuine cocycle. For the calculation, order the commuting exponents with B last and lift the error on \(X^aY^d S^j B^i\) as \(X^aY^d[i]_B\widehat\eta\), with the harmless common scalar from passing between the section and coefficient conventions. The B action on the dual before reduction is the scalar \(\xi^{-1}\), with \([3]_B=0\). There is no wrap error. The terms involving the undivided errors disappear since t kills them modulo \(\lambda\), so they are in \(t^{n-1}(\Lambda/\lambda\Lambda)\). The divided multiplication error is a multiple of
\[
           (X^{a'}Y^{d'}-1)\widehat\eta/\lambda ,
\]
which reduces into \(k[z]C\), by \(Y-1=t z\) on this chart and geometric summation. This is the same section computation as (N180), with B in place of H and no commutator term. The tame identity at the active places gives \(F_i=a_i z I_i\) on this reduction when the stated local comparison holds. The cancellation of t in the identity requires one extra digit on \(\Lambda^\#\). Its reduction before cancellation is free over \(k[t]/t^n\), so the t-socle ambiguity dies at the final digit. At a good active S-switch the old depth \(\lambda^3\) suffices even with the B error, since \((\xi^{\pm1}-1)\operatorname{red}(\tilde p)\) belongs to T, and a division point then has reduction killed by \(\lambda^3\).


Suppose \(G=\sum_i a_i\beta_i(I_i,I_i')\) on the corresponding ordinary list \(W_S\) with pure active conditions has radical exactly \(\langle xT_0,bT_0\rangle\). Assume the two scalar classes lift by \((x+z y)T_0,bT_0\), with y the additive Y exponent, and that the protected local terms are zero in this comparison. On each cyclic z-summand of the quotient, a class extending one digit has first term in that radical by ordinary reciprocity. Subtract the scalar lift and iterate. The upper restriction of every class is therefore annihilated by z modulo old torsion. By upper generation the quotient itself is annihilated by z. Its dimension is at most the bounded ordinary first dimension g, by applying arbitrary scalar functionals to the quotient after killing z and using upper detection. This gives \(l_S\ge r-g\). With both comparisons available, (RT80) gives \(r\le 2g\).

**Status.** This proves the algebraic incompatibility of the two comparisons and the forcing of one zero error in rank one. It does not supply the first spaces or the finite-Shafarevich and primitive-line inputs. In particular the ordinary lists over the two different cubic fields are coupled through the same base choices. They cannot be prescribed independently without an arithmetic construction.


## 43. A one-dimensional target inside larger torsion

The one-dimensional assumption on the error target in §42 can be imposed locally under a first displacement hypothesis. Keep the same action assumptions but allow the entire old torsion T to be any k-space killed by \(\lambda\) and fixed by the deck group. Choose a c-stable line \(T_*\subset T\), for example the positive surface line. The point comparison in §42 still uses an actual horizontal equality, for which one may require an injective old shallow displacement on T at a separate X-only site.

Take a good place of residue characteristic different from three, split in the two degree-three fields, with inertia B and normalized tower Frobenius one. Assume the old linear Frobenius on the \(\lambda\)-primary Tate module has
\[
               \rho(F)=1+\lambda f,\qquad
               \ker(\bar f|_T)=T_* .                              \tag{RT81}
\]
Here one can use a splitting summand detecting all of T. The condition can equally be imposed by intersecting kernels at several such places. The \(\lambda\)-adic symbol \(\lambda\) denotes a uniformizer acting on the old Tate lattice throughout.

Then \(\eta\) takes values in \(T_*\) on **all** lifts of the packet. Indeed inertia fixes reductions and \((B-\xi)\tilde p=\eta(p)\), so
\[
                  (1-\xi)\operatorname{red}\tilde p
                                  =\operatorname{red}\eta(p).
\]
Consequently the reduction is killed by \(\lambda^2\). As F acts trivially on the tower, \(f\lambda\operatorname{red}\tilde p=0\) also. Cancelling the unit between \(1-\xi\) and \(\lambda\) on the resulting residual vector gives (RT81)'s assertion. This is a statement about an actual reduction, independent of the choice of section.


Conversely, on the side where \(\eta=0\), (RT79) has the following local graph at this place:
\[
                  F_Z=-\bar a^{-1}\bar f\, I_Z,\qquad
                  a=(\xi-1)/\lambda .                             \tag{RT82}
\]
In fact inertia fixes the reduction of the division point, so its reading is \(-a\operatorname{red}P_0\). The old Frobenius reading is \(\bar f\operatorname{red}P_0\) since the tower Frobenius is one. The reduction of \(P_0\) is killed by \(\lambda\). This proves (RT82) in the trivial residual summand.

Thus the scalar \(bT\) is admitted at this place precisely along \(bT_*\), whereas \(xT\) has zero readings there. If the ordinary comparisons on both sides are
\[
                  W_S=xT\oplus bT_*,\qquad S=U,V,                    \tag{RT83}
\]
the single-line argument in §42.3 applies unchanged, using a basis of \(T_*\) in the Fourier comparison and all of T for the torsion quotient. The old torsion rank a then gives \(\dim W_S-a=1\). If \(T_*\) is positive and \(\Delta=\dim T_+-\dim T_-\), the required signed difference of \(W_S\) is \(-\Delta-1\) because x and b are both anti. The difference of the signed indices contributed by a split pair of such sites is zero. Availability of the old Frobenius in (RT81), and the ordinary spaces (RT83), still need arithmetic verification.


## 44. Mixed Frobenius slots and consequences of a nonzero intrinsic error

### 44.1. A strict refinement of the norm bound

Use the hypotheses of §42, with T of any dimension. At a good auxiliary place of inertia X and normalized Frobenius
\[
                       X^\ell U^a V^b B^k,\qquad b\ne0
\]
assume the old Frobenius is trivial on residual reductions. Let \(\rho\) be the actual reduction, using an equivariant projection to an old good summand if appropriate, detecting T. The X inertia gives \(\rho(t\tilde p)=0\) and the exact horizontal equality gives \(\lambda\rho(\tilde p)=0\) on all lifts. Thus the stated deck Frobenius preserves the reading.

For \(p\in L_U\) put \(r_j=\rho(V^j\tilde p)\), with \(U\tilde p=\tilde p\). The intrinsic error in §42 gives
\[
                   r_j=r_{j+b}+(a(j+b)+k)\rho(\eta_U(p)).
\]
Here \(B^m\) acts on a lift by \(\xi^m\) times the lift plus \(m\eta\) in T, since \(\xi\) acts trivially on T. Starting at \(j=0\), the two successive values are \(r_b=r_0-(ab+k)\rho(\eta_U(p))\) and \(r_{2b}=r_0-2k\rho(\eta_U(p))\). Therefore
\[
             \rho(F\tilde p)=-ab\,\rho(\eta_U(p)),\qquad
                         F=1+V+V^2.                              \tag{RT84}
\]
If two slots have opposite nonzero \(ab\), then
\[
                Fp\in tL_V\ \Longrightarrow\ \eta_U(p)=0.        \tag{RT85}
\]
Indeed in that case \(F\tilde p=t\tilde q+\delta\) for a *single* \(\delta\in T\). Both reductions identify \(\delta\) with the corresponding scalar times \(\eta_U(p)\). The scalars differ and both reductions detect T.


The reversed statement holds with U and V exchanged and B inverted. For the orientations of §42 a c-pair of slots with \(a,b\) units gives the opposite products. In the rank-one case, nonzero \(\eta_U\) forces \(F\) to take a generator to a generator. In particular \(p,Vp,V^2p\) are a basis of the full integral lattice in the three-dimensional packet. Their reductions modulo t are independent since \((V-1)^2p=Fp\ne0\) there. For a pure Frobenius \(U^aB^k\), \(a\ne0\), the same recurrence with \(b=0\) forces \(\eta_U=0\) outright. In using this last case one must account for the new first Frobenius readings at the three split slots over \(E_U\).

### 44.2. A lower class when (RT85) is used

Suppose \(p\) has nonzero error and \(q=Fp\) is primitive. Choose the lift \(Q=F\tilde p\). There is a genuine first cocycle already over the lower field with restriction the Kummer class of \(t^{n-1}Q\). To see this, let \(e_j=V^j p\), \(j=0,1,2\), and choose the \(O_n\)-linear section s with lifts \(V^j\tilde p\). It is V-equivariant and
\[
   U s(e_j)-s(Ue_j)=j\eta_U(p),\qquad
   B s(e_j)-s(Be_j)=\eta_U(p).
\]
Put \(q_0=t^{n-1}q\) and \(q_g=(g-1)q_0/\lambda\) in the free rational group. These \(q_g\) are integral. For X the assertion uses \(t^n/\lambda\in O_n^\times\), for V the row vanishes, and for U and B it follows from \(\xi\equiv1\bmod\lambda\). Modulo t they all lie in the span of q, since the action on q modulo t is trivial and \(n>1\).


Every section defect therefore vanishes on \(q_g\), because \(1+1+1=0\) and \(0+1+2=0\) in k, and the defects are t-annihilated. They also vanish on \(q_0\). Consequently \(s(q_g)\) is an actual cocycle and the formula in (RT79) with \(q_0\) in place of \(p_0\) applies over the lower field, despite the section not being fully equivariant. At each mixed place as in (RT84), the Kummer inertia with generator X is
\[
                     ab\,\overline{t^n/\lambda}\ \eta_U(p)
\]
in the trivial residual summand. Indeed reduction kills the inertia comparison of a division point, leaving the negative of the correction, and \(\rho\) reads \(O_n\) scalars modulo t. This gives a necessary lower first class with a fixed nonzero ratio between the two opposite inertia readings. It is not by itself a contradiction.

### 44.3. An exponent-nine variant

Suppose instead \(U^3=C\) is central and acts by \(\zeta\) rationally, \(B=[U,V]\) still has order three, and \(X^n=\zeta\) on lifts with \(3\mid n\). Set \(R=U X^{-n/3}\), so that R has order dividing three on the free group. If \(q\) is a V-fixed vector of the free lattice, then
\[
   (C-\zeta)\tilde q\ne0\quad\Longrightarrow\quad
                          (1+R+R^2)q\notin tL
\]
for L the full free lattice of the packet. In fact if \((1+R+R^2)q=t p\), then \(Rp=p\) in L. Hence \((R-1)t\tilde p=0\). The discrepancy between the lifted norm and \(t\tilde p\) is in T, also fixed by R. Applying \(R-1\) would therefore give \((R^3-1)\tilde q=0\), contradicting the stated hypothesis. In rank three the orbit of q must then be an integral basis, by the same argument as in §44.1.
