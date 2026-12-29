> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 10678–10778*

## 145. A necessary inequality for the two intermediate fields

This lemma addresses the two independent order-three polarizations of **rank_transition** §42. It uses the ordinary residual comparison and its first local graph. It applies before any change of the earlier ordinary data by a rank cut. There is a parity obstruction even to the graph version of the two comparisons under the complementary local conditions below.

### 145.1. The pullback and its dual

Take one cubic field \(E/K\), with \(K\) containing \(\mu_3\), additive character h and generator \(\tau\). Write \(k=\mathbf F_3\). Let M be the finite residual module with symmetric perfect pairing \(\beta\), identified with its Tate dual over K. Assume
\[
                 T=M^{G_K}=M^{G_E},\quad
                 \beta(T,T)=0,\quad a=\dim T .
\]
Use the ordinary self-annihilating local conditions \(\mathcal L\) on \(H^1(E,M)\), with resulting global space W. Write \(\mathcal A_v\) for their local inverse images on \(H^1(K_v,M)\), using all places over v simultaneously. Let A and C be the two global Selmer spaces over K for \(\mathcal A\) and \(\mathcal A^\perp\). Thus corestriction takes W into C, and restriction maps A to W with kernel \(hT\). Let x be the independent horizontal character, and assume \(xT\subset A\). The image of A has dimension \(\dim A-a\).

At a finite set of good places, split in E with trivial old residual action, consider a symmetric graph form on W given by summing the same local weighted pairing on all three lifts. Write \(R_v\) for the local reading entering this graph and \(d_v\) for the scalar weight, so the pairing is
\[
      G(w,w')=\sum_v d_v\sum_{j=0}^2
                \beta\big(R_{vj} w,R_{vj} w'\big).
\]
In particular \(G(\operatorname{res} w_0,w')\) factors through \(\operatorname{cor} w'\). Suppose its radical meets the restriction of A in precisely the restriction of \(xT\). This holds for the proposed radical \(xT+bT_*\) if the conjugate of b differs from b by an independent nonzero scalar character. It follows without any assumption on \(h\cup x\) that
\[
                    \dim A-2a\ \le\ \dim C .                    \tag{393}
\]
Only the elementary pairing of the restricted subspace with the corestriction image is used in (393).

### 145.2. The middle horizontal term

For the sharper inequality use the following hypotheses.

* The characters h and x have disjoint local supports wherever either is ramified, meaning that the other is locally zero there. It suffices more generally that \(h\cup x\) vanish locally everywhere and that the local lift below exist.
* Let \(s=(\tau-\tau^{-1})/2\) in the Shapiro module \(J=M\otimes k[\tau]\), choosing its orientation so that the action on the second factor is multiplication by \(\tau^h\). Thus \(s^3=0,\ s^2=1+\tau+\tau^2\). For \(p\in T\) take \(l_p=s x p+s^2 y_0p\) where \(d y_0=-h\cup x\). Such a primitive exists by the Brauer local-global injection over K. At every v suppose one can subtract an invariant local class \(s^2 a_{p,v}\), with \(a_{p,v}\) valued in T, to make \(l_p\) satisfy \(\mathcal L_v\). Where x is zero one can subtract the entire local class. Where h is zero and the ordinary condition is identical on the three copies and admits \(xp\), it suffices to subtract \(s^2 y_0p\). At shared unramified good places one only has to subtract any ramified part of the primitive. For this use the inertia value of \(y_0\) defines an additive local character with zero Frobenius, since \(K_v\) contains \(\mu_3\). Choose the adjustments linearly in p and zero at almost all v.
* Assume \(xT\subset C\). The graph weights are those of an independent additive scalar y. More precisely, pairing a local class w against \(yp\) in the Tate sum at the active places is, with a common sign convention, \(\sum_v d_v R_v(x)\beta(p,R_v w)\). At the other places require zero local contributions for the classes in the calculation below. It suffices that y vanish locally at all earlier controls and be unramified elsewhere. The active places can be \(I=Y,\ F=X^{a_v}\) with \(R_v=F,\ d_v=1/a_v\), or \(I=X,\ F=Y^{a_v}\) with \(R_v=I,\ d_v=a_v\), up to one sign between the two conventions.
* The radical of G intersects the span of the restricted classes and the admitted middle \(xT\) lifts in precisely the restriction of \(xT\). For the proposed radical \(xT+bT_*\), this follows because b has middle coefficient the other independent character, nonzero modulo \(xT+hT\). In fact multiplication by s on the Shapiro class of b gives the restriction of that other character up to sign.

Define
\[
      \theta(p)(z)=\sum_v\langle a_{p,v},z_v\rangle_v,\qquad
      \theta:T\longrightarrow C^*,\quad r=\operatorname{rank}\theta.
\]
It is independent of choices of local adjustments and of the global primitive. Indeed the former differ by \(\mathcal A_v\) and the latter changes the adjustments by the image of a global class. By Poitou–Tate exactness, \(l_p\) can be adjusted by a global invariant class into W exactly when \(\theta(p)=0\). This is the usual localization problem modulo \(\mathcal A_v\), applied to the finite tuple of local adjustments. Every row of \(\theta\) annihilates \(xT\) by isotropy. It also annihilates \(\operatorname{cor} W\), since the sum against any \(z'\in W\) of the local pairings with \(s^2 a_{p,v}\) equals that with the global class \(l_p\). Here one uses the local annihilator property of \(\mathcal L_v\) and restriction-corestriction adjunction.

Let L be the span in W of the image of A and these adjusted global lifts. Then
\[
                         \dim L=\dim A-r .
\]
Indeed multiplying a lift by s gives the restriction of \(xp\), which is nonzero for every nonzero p, and s kills the restricted classes.

For \(z'\in W\) with \(\operatorname{cor}z'=x p'\), we have
\[
                            G(L,z')=0 .                       \tag{394}
\]
For the restricted part this follows by pairing its K class against \(y p'\). For an adjusted lift, write a Shapiro representative of \(z'\) as \(z'_0+s z'_1+s^2 z'_2\), taking \(z'_0=x p'\) exactly by a coboundary. Then \(\beta(p,z'_1)\) is a genuine scalar cocycle, because \(d z'_1=-h\cup x p'\) and \(\beta(p,p')=0\). At a split active place, the dot product on the three coefficients in the group basis pairs \(s^2\) with 1 by one and s with s by minus one, with the other products involving \(s^2\) or s zero. The invariant adjustment pairs trivially by ordinary reciprocity against \(y p'\), and the invariant term \(s^2 y_0p\) pairs trivially by isotropy. The remaining sum is the pairing of \(-\beta(p,z'_1)\) against y, hence zero. At a good place outside the indicated supports, unramifiedness in the Shapiro module gives unramifiedness of this scalar cocycle, and at earlier controls the stipulated local vanishing of y suffices. This proves (394), also when the adjusted primitive itself has added ramification.

By (394) the pairing embeds \(L/(xT)\) into the dual of
\((\operatorname{cor} W+xT)/(xT)\). The latter space is a subspace of
\(\operatorname{Ann}_C\theta/(xT)\). Counting dimensions gives
\[
                   \dim A-r-a\le\dim C-r-a,\qquad
                   \boxed{\dim A\le\dim C}.                   \tag{395}
\]
This argument does not require a choice of primitive \(y_0\) unramified outside a previously prepared finite set. It also does not require \(\mathcal L\) to be stable under the cyclic group.

### 145.3. Complementary polarizations

Apply (395) for both fields, assuming their pullback conditions over K are dual to one another. Then \(\dim A_U=\dim A_V\). The minimal-space proposal without a graph likewise requires equality since in that proposal only \(xT\) among the global restricted classes can survive, and both kernels have dimension a.

Here is an explicit setting in which equality is impossible. Take only split c-pairs at the U, V, B and ordinary horizontal controls, except for an odd number of old correcting tangencies. The following are the local hypotheses on the pullbacks. At U-only places the U-fixed comparison imposes unramified on one split copy and zero Frobenius on the other two, giving the strict condition over K. In the other comparison a totally ramified cubic base change with unramified ordinary condition gives the relaxed pullback over K for trivial residual old Frobenius. The roles are interchanged at V-only places. Take identical self-dual comparisons elsewhere except at the correcting tangencies.

At each such tangency assume the moving residual line over K is trivial, with old inertia scalar \(\zeta^a\), \(a\ne0\), on the integral line. Use the letter a in this local description only. Take V-unramified Frobenius of order three in the auxiliary group, with U and B inertia trivial. In the U-fixed comparison the unramified cubic base change sends an old residual K Frobenius reading to zero and the moving line has zero first Frobenius displacement after cubing. The pullback is relaxed on that line. In the V-fixed comparison the three split copies have Frobenius shifts \(B^j\), so the ordinary moving-line graphs are \(F=c_j I\) with distinct slopes, since the old inertia displacement is a unit after dividing by the uniformizer. The common pullback is strict. The unramified complementary old summand has unramified pullback on both sides. These assertions require the displayed moving-line graph hypotheses, in particular no other local change on that summand.

The Wiles formula for \(\dim A_U-\dim C_U\) relative to an ordinary self-dual comparison over K is then odd. Every split c-pair contributes an even integer, with equal local dimension changes at its mates. Each correcting tangency contributes one from the relaxed moving line. Thus neither simultaneous minimality nor the two perfect graph comparisons can hold in this arrangement.

### 145.4. Mixed inert Frobenius as an attempted correction

For example, add one split c-pair of places where \(I=X,\ F=UV\) on the auxiliary group at one mate, trivial old residual action, and ordinary zero Frobenius on the inert cubic extension in either comparison. Then each pullback is relaxed there, because the Frobenius reading is killed by the degree-three restriction. In particular the dual pullback is strict. The earlier complementary places contribute opposite amounts to \(\dim A_U-\dim C_U\) and \(\dim A_V-\dim C_V\). Each added place contributes \(\dim M\) to each difference. If the graph probes are still split in both cubic fields and the restriction parts of their radicals are \(xT\), (393) would force
\[
                       4\dim M\le 4a ,
\]
which is impossible for a nonzero nondegenerate M with totally isotropic T. Here no middle lift at the inert places is used. For nontrivial residual Frobenius g the added local dimension is the nullity on unramified classes of restriction to an unramified cubic extension, provided all inertia readings remain admissible. This nullity equals the number of Jordan blocks of g at 1 of length one or two. Indeed restriction is multiplication by \(1+g+g^2=(g-1)^2\) from coinvariants modulo \(g-1\) to coinvariants modulo \((g-1)^3\).

The conclusions of this section concern these specified comparisons. They do not exclude a different graph on nonsplit active places, auxiliary groups of higher exponent or a direct argument on actual rational points.


## 146. A simultaneous first-order vector in a three-dimensional packet

Let L be free of rank three over a DVR O with uniformizer t and residue field \(k=\mathbf F_3\). Let a group of exponent three act by U,V with central scalar commutator \(B=\xi\), and suppose \(3\in t^{2n}O,\ \xi-1\in t^nO,\ n\ge4\). Write \(D_g=g-1\) and bar for reduction mod t. There exists a primitive \(r\in L\) with
\[
               D_g r\in tL,\quad D_g r/t\bmod tL\in\bar D_g\bar L
                    \quad\text{for every }g.                   \tag{396}
\]
Write \(D=D_U,\ E=D_V\). Their commutator is divisible by \(t^n\), and \(D_g^3=-3D_g-3D_g^2\). We can change generators in the abelian quotient. If \(\bar D\) has one block of size three, take \(r=D^2a\) primitive. Each \(\bar D_g\) is a polynomial in \(\bar D\) with zero constant term. Write \(D_g a=D u+t z\), so \(D_g r\equiv t D^2 z\bmod t^2L\). Every nonzero \(\bar D_g\) has image containing \(\bar D^2\bar L\). If it vanishes then \(D_g/t\) is nilpotent on reduction, commutes with \(\bar D\) and kills \(\bar r\).

Otherwise all \(\bar D_g^2=0\), hence \(\bar D\bar E=0\) by squaring the displacement of UV. Put \(R=\bar D\bar L+\bar E\bar L,\ S=\ker\bar D\cap\ker\bar E\), so \(R\subset S\). The three operators \(D^2/t,DE/t,E^2/t\) are integral and their reductions commute with \(\bar D,\bar E\) and are nilpotent, by commuting factors in their cubes with loss at most three t-orders. When \(R=0\), lift any common kernel vector of the commuting nilpotent reductions of \(D/t,E/t\).

If \(\dim R=\dim S=1\), the divided products kill R by nilpotence and have image in S by commutation. Take \(r=Da\) primitive. For each g with \(\bar D_g\ne0\), \(D_gD/t\) likewise has image in \(S=\operatorname{im}\bar D_g\). Otherwise \(D_g/t\) kills R by commutation and nilpotence.

If \(\dim R=1,\ \dim S=2\), choose \(\bar D\ne0,\ \bar E=0\). Let \(Da\) be primitive. The reduction of \(E/t\) kills R and has image in S. Thus \(r=Da\) works if \((D^2/t)a\bmod t\in R\). Otherwise take \(r=(D^2/t)a\), reducing into \(S\setminus R\). The reduction of \(D^2/t\) kills both R and \(\bar r\), hence all of S. Therefore \(Er/t\equiv(D^2/t)(E/t)a\equiv0\bmod t\), and \(Dr\in t^2 L\).

Finally if \(\dim R=2\), then \(R=S\) and \(a,Da,Ea\) form a basis for a lifting any vector outside S. The divided products have image in S modulo t since each induces a nilpotent on the one-dimensional quotient. Hence \(L'=Oa+O(Da/t)+O(Ea/t)\) is stable by \(D/t,E/t\). On \(L'/tL'\) these operators commute and are nilpotent, since the enlargement loses at most one more t-order in the commutator and cube formulas. Lift a nonzero common kernel vector to \(p\in L'\). Its reduction cannot be a multiple of \(\bar a\) since \(Da/t\) is a basis element. Thus \(r=tp\) is primitive in L and \(Dr,Er\in t^3 L'\subset t^2 L\), as required.

This is only a free-lattice assertion. Applying (396) to local readings of actual lifts needs a separate argument removing additive torsion discrepancies after division by t. No global comparison or arithmetic realization follows here.
