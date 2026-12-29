> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 10054–10257*

## 175. Independent arithmetic check of family_geometric §72, step 7

Take the inputs of FG §§52–53 and 63 over the signed quadratic extension $k=k^+(\mu_3)$, with $D_0$ even, $r$ odd, both divisible by three, $D_0\ge6$, $r\ge7$, $g(D)\ge2$. Assume the full image (144), the initial parity (143), local solubility of $C$, the given rational point $P$ of $D'$ above $p$, uniform local branch weights on each cover, and finiteness of the three-primary Tate–Shafarevich groups used in FG §53. I obtain the simultaneous scalar conclusion. This check treats the realization of (144) as a geometric input. The parity check below requires the particular local collision of FG §64.

### 175.1. Exact kernels and the last descent

For $Y=(D')^u$, the pullback on Jacobians is injective. A nontrivial kernel line, necessarily killed by three, would make the cover factor through the corresponding degree-three étale cover, contradicting ramification. Thus $B=\ker\pi_*$ is connected, with dual $A=J(Y)/\pi^*J(D)$. Write $\psi:B\to A$ for the restricted polarization, and $\varphi:A\to B$ for the map induced by $\rho-\rho^{-1}$. The latter is skew-adjoint, since the adjoint deck rotation is its inverse. We have $\lambda_B=\varphi\psi$, $\lambda_A=\psi\varphi$ and $\lambda_B^2=\lambda_A^2=-3$ on the new part by the norm formula. The signed involution preserves $\psi$ and negates $\varphi$. The kernel of $\psi$ is $U=\pi^*J(D)[3]$.

The other kernel $T$ on $A$ is the augmentation submodule on the $r$ labels modulo constants. Indeed, a relation among degree-zero branch differences modulo pullbacks is witnessed by a function with deck-invariant divisor, hence an eigenfunction. Its branch orders are all equal modulo three. Conversely an eigenfunction of primitive weight realizes the constant relation modulo pullbacks, using $3P_i=\pi^*Q_i$ to adjust lifts. This accounts for the full kernel since $\dim B=2g(D)+r-2$ and $\deg\psi=3^{2g(D)}$. The same argument over a line yields the first kernel $V$ for $C$.

Let $\xi_p$ be the torsor in $\mathrm{Pic}^1(Y)$ of norm $p$. It is killed by three using $\pi^*p$ in degree three. Starting at $P_1-\pi^*q_1$ with $3q_1=Q_1-p$ shows $\psi_*\xi_p$ is the image of the literal branch mark in $H^1(k,A)$. Thus the local norm assumption puts the mark in $S_T=\mathrm{Sel}_\varphi(A)$ without any lifting assumption on its cocycle in $B[\lambda_B]$. The degree-one class of $C^u$ gives the analogous mark in $S_C$. Both are positive for $c$, and unchanged under every scalar.

If $S_U=\mathrm{Sel}_\psi(B)=0$, then $\psi$ induces an injection on three-primary Tate–Shafarevich groups. It is an isomorphism by finite perfect duality. Pulling the Cassels–Tate pairing back along $\psi$ in its second argument gives a perfect alternating pairing on $\Sha(B)[3^\infty]$ by symmetry of $\psi$ at the odd prime. The pairing is $c$-invariant by functoriality of local invariants. The endomorphism $\lambda_B$ is skew-adjoint since $\lambda_B^\vee\psi=-\psi\lambda_B$.

Its kernel has dimension at most $\dim S_T$. The corresponding bound for $J(C^u)$ is $\dim S_C$. In either case write $H$ for the finite group and $l$ for this skew endomorphism. If the bound is one then a nonzero $H$ is cyclic over the discrete valuation ring $\mathbf Z_3[\sqrt{-3}]$ by the equality of orders of kernel and cokernel of $l$. Its length $b$ is even since the perfect alternating pairing forces square order. Choose a generator $z$ of one $c$-sign by projection modulo $l$. Then $l^{b-1}z$ has the opposite sign and pairs trivially with $z$, and by skew adjunction with $lH$ as well. This contradicts perfection. Vanishing implies the local-to-global assertion for the two degree-one classes. Actual divisors follow from local points and the Brauer injection for $k$. The scalar is the same element of $k^{+\times}$ in the two action conventions of FG §52.4.

### 175.2. Local comparison with signs

Set $W=B[\lambda_B]$, $W'=A[\lambda_A]$. Both are unchanged by twisting since the deck group acts trivially there. Write $\chi$ for the lower quadratic character. Over the lower field the two sequences are
\[
0\to U\to W\to T\to0,\qquad
0\to T\to W'\to U^\chi\to0.
\]
The isogeny pairing identifies $W'$ with the ordinary linear dual of $W$. Indeed the cyclotomic sign in its root of unity values is cancelled by the sign of $\lambda_B$. The annihilator of $U$ is $T$ by the factorization through $\psi$, or by functoriality of the isogeny pairing. Thus the second sequence is dual to the first, using the symmetric form on $T$ and the alternating form on $U$ with multiplier $\chi$.


At a good inert lower prime away from three let $F$ be lower Frobenius and $P_0=F^2$. On $P_0$-invariants and coinvariants $F$ has genuine signs. For either sign $s$ the dimensions in invariants and coinvariants of any one module agree by applying rank-nullity to $F-s$ on its generalized $s$-space. In particular the two fixed signs of $U$ have equal dimension $d$ by the perfect pairing of its invariants with its coinvariants, which pairs opposite signs. This argument allows nonsemisimple Frobenius.

Let $D:T^{P_0}\to U_{P_0}$ and $E:U^{P_0}\to T_{P_0}$ be the respective connecting maps over $k$. If $e_s$ is the rank of $D$ on sign $s$, then $E$ has rank $e_s$ from sign $-s$ of $U$ to sign $s$ of $T$. This is the transpose relation under the invariant versus coinvariant pairings. Explicitly moving $P_0-1$ across the perfect pairing gives $P_0^{-1}-1$, which contributes only an invertible factor and a minus sign.

After scalar ramification the local primary points of $B,A$ are $W^{P_0},(W')^{P_0}$. Indeed inertia takes invariants for a primitive rotation on the unramified old torsion, and Frobenius on those invariants is unchanged. At residue characteristic away from three the primary points compute the isogeny quotients by passage past an open pro-residue-characteristic subgroup. For $\psi$, lift $x\in (W')^{P_0}$ to $y$ with $\psi y=x$. Then $\lambda_B y=\varphi x\in U$, so $3y=0$ and the inertia difference is a nonzero scalar times $\varphi x$. The unramified intersection is $\mathrm{im}\,D$, obtained by taking $x\in T^{P_0}$ and $y$ in $W$. Interchanging the isogenies gives inertia $\ker D$ and intersection $\mathrm{im}\,E$ for $\varphi$.

Tame readings reverse the value sign since $F$ inverts cubic inertia. Thus for $\psi$ the new sign-$s$ transverse rank is $d-e_s$, with unchanged total sign dimension $d$. For $\varphi$ the new plus dimension is $e_++t_--e_-$ in the notation of FG §55.3, and for the first curve it is $v_-$. These comparisons use the actual coefficient signs in cohomology. In particular the anti-equivariance of $\varphi$ has already been used in forming the second sequence.

For $U$ the two signs are separately self-dual for the symmetric cup pairing. For $V,T$ the two signs are dual to one another under the alternating cup pairing. This follows from the lower multipliers of the three forms and from local Tate duality for the two isogenies, with adjoints $\psi$ and $-\varphi$. Changing only one lower place, the Poitou–Tate dimension formula for the plus group and its dual gives changes to the signed differences exactly as in (125). The relaxed localization image is self-annihilating by the same duality. If $L$ is that image and $J$ the common local intersection, $((L\cap J^\perp)+J)/J$ is self-annihilating in $J^\perp/J$. In the symmetric sign plane a nonzero old reading fills the old line in this reduced image, so a transverse change drops that sign dimension by one. For a split lower place on $V$ or $T$ with one old line per upper place, one nonzero reading on each sign fills both old lines together. The two vectors are independent by their opposite signs. The reduced image is the old plane and the transverse change drops both signed dimensions by one. No choice of angular component of the scalar is required.

### 175.3. The combined Frobenius and scalar problem

For $n=D_0,r$ write $A_n$ for the permutation augmentation and $R_n=A_n/\mathbf F_3\mathbf1$. A nonzero vector modulo constants has unequal entries, hence a transposition difference gives a nonzero root difference. Its orbit spans $R_n$, also after extending scalars. Shapiro and the augmentation sequence give $H^1(S_n,A_n)$ equal to the marked line, since $3\mid n$ and $H^1(S_{n-1},\mathbf F_3)=0$. The same follows for $R_n$ from $H^1(S_n,\mathbf F_3)=H^2(S_n,\mathbf F_3)=0$. For the latter vanishing, in a central extension by order three each simple transposition has a unique involution lift. Their pair products have the prescribed square or cube since the appropriate power is central and inverted by conjugation by either lift. The Coxeter presentation splits the extension.

On the symplectic factor $U$ is absolutely simple. For instance transvections isolate a nonzero rational direction from a nonzero vector over any coefficient extension, and these directions span. A central minus gives vanishing first cohomology. The product linear group has the same first cohomology on each of the three modules as its relevant factor since there are no fixed vectors. The translation group $L=\mathrm{Hom}(\mathbf F_3^r/\mathbf F_3\mathbf1,U)$ of (144) has no equivariant map to either branch module by the symplectic minus. A map to $U$ would give an invariant of $\mathbf F_3^r/\mathbf F_3\mathbf1$ by the scalar commutant. Such an invariant is zero by the coordinates untouched by each transposition. Inflation-restriction therefore gives only the two marks and zero, respectively, for first cohomology of (144).


Choose a signed basis of each current Selmer group extending its mark where present. Extend nonmarked representatives to the lower field using the actual module for plus and its quadratic twist for minus, by invertibility of the index two. Their simultaneous restriction to the kernel of (144) is surjective onto the sum of the corresponding modules. Indeed the image is a submodule. A proper image in the sum of simple modules would yield an equivariant map to one simple summand annihilating the image, hence an inflation relation by the scalar commutants and inequivalence. This is excluded by the choice modulo the marks. Therefore one may first prescribe the lower linear and affine Frobenius and then all nonmarked readings. At an inert place the upper reading on sign $s$ is $(1+sF)$ times the lower reading modulo $F^2-1$. It spans the intended sign since the factor is two there.

These simultaneous finite quotients have no quotient of order three. The additional evaluation modules and $L$ have zero coinvariants and the symmetric factors have no such quotient. In the symplectic group of dimension at least four, transvections of a fixed scalar are conjugate and generate. On an independent orthogonal isotropic pair $v,w$, the transvections for $v+w,v-w$ multiply to the squares of those for $v,w$ multiplied together, so the common abelianized class of order dividing three is zero. Adjoining the sign coset preserves this property. Consequently the intersection with a lower ray class field has degree prime to three. For a deep modulus on the frozen finite list, lift the required ray restriction into the prime-to-three part of the ray group. Chebotarev then realizes the chosen simultaneous class with ray order $m$ prime to three. A ray generator of the $m$-th power of its prime ideal is locally a cube on the list and ramified as a cubic scalar only at this new place. This construction applies afresh at each stage, freezing all prior changes.

### 175.4. Simultaneous choices preserving the norm

At an inert prime with $F$ on $U$ of multiplier minus, take one symplectic pair with diagonal $(1,-1)$ and the remaining planes with polynomial $z^2+z-1$. Then $d=1$. On $V$ take type $(1,D_0-1)$, giving zero invariants for $P_0$. For the branch deformations on $T$ write $b_i(F)$ for the translation in the indexing of FG §63. For a degree-zero sign-$s$ vector $a$ lifted to an actual sign vector, its contraction for $D_{P_0}$ up to a common minus is
\[
 \sum_i a_i b_i(F^2)=(1+sF)\sum_i a_i b_i(F).
\]
This follows by applying $F$ twice to the chosen thirds. Constant residues have zero contraction. One can lift the sign here as there is a fixed label, which kills the displacement for plus and permits a constant correction for minus. No division by a cycle length is needed.

To remove a plus $U$ class take type $(1,r-1)$ and opposite minus translations on two opposite parities of the even cycle. Then $(t_+,t_-)=(0,1)$, $e_-=1$. To remove a minus class take $(1,1,r-2)$ and opposite plus translations on two coordinates other than the first on which the plus invariant has distinct values. Such coordinates exist since otherwise the augmentation forces the remaining coordinate equal as well. Now $(t_+,t_-)=(1,0)$ and $e_+=1$. These assignments have sum zero and fix the first third $q_1$. Thus $\pi^*q_1$ gives the needed correction for the local norm and the fixed label supplies a point. In each case $\varphi$ has transverse rank zero, and only the desired sign for $\psi$ changes, with transverse rank one. Prescribe one nonzero current reading as in §175.3 and use §175.2. Repetition kills $S_U$.


For the difference adjustments use only the planes $z^2+z-1$ on $U$. Then $U^{P_0}=0$. Zero third translations suffice. For the two branch permutations the respective lists of signed changes are
\[
\begin{array}{c|rrr}
 V&(2,D_0-2)&(1,D_0-1)&(1,1,1,D_0-3)\\
 &2&0&-2\\
 T&(1,r-1)&(1,1,r-2)&\\
 &1&-1&
\end{array}
\]
by (125). For the first entry the length-two cycle forces any constant displacement to vanish. In all entries $F^2$ fixes a branch point. Choose the number of steps large and of the parity needed by the second difference. The first difference can simultaneously be made one by (143) and the available zero changes. Finally choose split places with $-1$ on $U$, zero translations, a permutation $(1,1,n-2)$ on the branch group to be decreased, and $(1,n'-1)$ on the other. Both branches have points and a local norm correction is available. A signed difference of one leaves a nonmarked plus and a minus whenever dimension exceeds one. The split comparison removes both with the other groups fixed.

The initial list contains all bad, small and three-adic places and the infinite places. Freeze the scalar there. Elsewhere at good unramified twists, one has local points by the smooth-curve point bound and norm surjectivity on local Jacobians by smooth lifting and Lang's theorem for the connected kernel. The two marks therefore persist throughout. The product of the finitely many ray generators now satisfies all the local and global conditions used in §175.1.

### 175.5. The initial parity

Use the particular single collision and quadratic lower change of FG §64. Over the new local lower field the two colliding roots are $b\pm r$ for $r=\sqrt{a\varpi}$, with the remaining roots distinct modulo the old uniformizer and away from $b$. After passing to the upper completion and $s^3=r$, the separated tail has equation
\[
 z^3=\overline{d_0G(b)}(x^2-1).
\]
The main normalization has one branch of exponent two. The meeting is totally ramified, with one node and no cycle in the dual graph. Thus the special Jacobian is a product and the identification of prime-to-residue-characteristic torsion with the special torsion respects descent. Inertia acts trivially on the main factor and by a primitive rotation on the elliptic tail. One can extend lower Frobenius fixing $s$, and the tail first-kernel line, generated by the difference of the two separated branch points, is rational over the lower residue field. This line gives exactly the upper three-primary local points on the tail. Their Kummers are minus because the dividing isogeny is anti-equivariant. Accordingly the plus local dimension minus the plus invariant dimension on this factor is $0-1=-1$. The main unramified factor contributes zero.

For the signed global Poitou–Tate dimension formula the two global invariant terms vanish by the full first branch group. Every other exceptional place, including those above three and infinity, occurs twice in the quadratic change. Good places away from three have the unramified first condition with zero contribution. A new ramified prime imposing disjointness may be taken good outside the old finite extension. This yields (143) by the first Selmer space comparison alone. No root number or parity conjecture is required. The finiteness assumption in §175.1 remains essential to the stated argument.


## 176. Interface between the geometric pencils and (144)

This check starts at the smooth surface $\Sigma$ and the branched cubic of FG §65.1, with (146), the independent symmetric actions on the two branch sets over $k$, the marked free orbit, and the line bundle relation $3L=\sum E_i$ defined over $k^+$. The assertion needed for §175 is the full **joint** image. There are two useful points when passing from a pencil to the signed specialization.

### 176.1. Purpose of the entire smooth system

On the blowup at $p$, the line bundle for the moving system is the pullback of $mH-L$ less the exceptional curve at $p$. Each contracted rational curve has degree-one restriction. The formal neighborhoods give surjection to these restrictions since the graded kernels have degree $1+3j$ at an old exceptional and $1+j$ at $p$, for $j\ge1$. The corresponding completed stalk maps of the pushforwards are surjective by formal functions. As the targets have finite length, high twisting on the contracted surface supplies the simultaneous restrictions and prescribed finite jets elsewhere. Jet conditions of bounded length can be made uniform by taking their finite-type parameter space of subschemes away from the exceptional curves. Equivalently use the incidence family on the Hilbert scheme of bounded length on the contracted projective model, with high twisting on the fixed coherent pushforward.

Containing one designated exceptional curve imposes two conditions. Outside these cases intersection there is one transverse smooth point. Off these curves the incidence of divisors singular at a moving point is irreducible, the fixed-point constraints having constant rank three. A second singularity and a degenerate quadratic part both give images of codimension at least two in the complete system by the jet counts. The general singular member is integral by Bertini irreducibility at a fixed double point with no fixed curve. This gives an irreducible nodal discriminant and a general pencil with irreducible reduced fibres, meeting the smooth stratum of the discriminant transversely.

The pencil supplies spanning cycles by (146) and the topological description of the blown-up surface by the smooth fibre, the vanishing disks and a section over the base. For the orbit assertion use meridians in the **whole** smooth system. The ambient projective system is simply connected, the discriminant irreducible, and additional exclusions of complex codimension at least two do not affect generation. Thus the transvection lines form a single orbit. The graph of their nonzero pairings is connected since each transvection preserves each component of that graph. If all lines in a symplectic subspace $A$ are available, a mixed line $a+b$ with $0\ne a\in A$, $0\ne b\in A^\perp$ occurs unless $A$ is already everything. By spanning find $a'+b'$ with $b$ pairing nontrivially with $b'$. If $a'=0$, act on $a+b$ by the transvection of $b'$ to obtain such a line with nonzero $A$ component. Acting by $\operatorname{Sp}(A)$ on the two lines separately produces $a+b,-a+b',-a-b'$. Their nonorthogonal sums produce $b+b',b-b'$. These generate all lines of their plane by the two possible transvection powers over $\mathbf F_3$. Its group, together with $\operatorname{Sp}(A)$ and the mixed line, supplies all lines of the enlarged orthogonal sum. Starting with any nonorthogonal pair proves the full geometric linear group. If one further shrinks the open of parameters for an evaluation condition, a connected finite étale cover of the smooth parameter space stays connected there.


### 176.2. Arithmetic symmetry enters before specialization

Work over geometric constants on an arbitrary sufficiently general pencil. Write $E_p,E_z$ for the exceptional sections of its ordinary base points $p$ and another point $z$ off all $E_i$. The degree of the system is large enough to have this second section. If $\sum_i a_i(Q_i-p)$ is a triple on the generic Jacobian, the section $p$ permits the third to be represented by a divisor. Extend it to the smooth pencil surface. With $F_0$ a fibre and $B$ a divisor on this surface, one then has
\[
        \sum_i a_i E_i-\Big(\sum_i a_i\Big) E_p
                        \ \sim\ 3B+jF_0.
\]
Indeed subtract the principal divisor extending a function on the generic fibre and use reduced irreducible fibres. Intersecting first with $E_z$ and then $E_p$ gives $j\equiv\sum a_i\equiv0\bmod3$. Thus $\sum a_i E_i$ is divisible by three in $\operatorname{Pic}(\overline\Sigma)$ by the blowup decomposition.

The relation space of this last divisibility on the fixed surface is arithmetic $S_r$-stable, even though the pencil itself need not descend. It contains the constant vector by $3L=\sum E_i$. Any nonconstant relation would give a transposition difference and hence divisibility of $E_i-E_j$, excluded by its square $-6$. The only relation on the generic Jacobian is therefore the constant one. This conclusion applies to the full system by restriction to a general pencil meeting any domain on which a proposed third is defined.

Take thirds $q_i$ summing to the rational class $L|_D-(r/3)p$. On the geometric function field the labels are constant. The Kummer map is injective on the Jacobian modulo three, and restriction to the torsion field remains injective since $H^1(\operatorname{Sp}(U),U)=0$. The simultaneous image over the torsion field is an $\operatorname{Sp}(U)$-submodule of $\{(b_i)\in U^r:\sum b_i=0\}$. Any proper submodule yields, by absolute simplicity and the scalar commutant, a nonconstant linear combination annihilating the image. This contradicts the pencil computation. The full geometric image therefore contains the whole translation kernel and projects onto the whole symplectic group, giving their full semidirect product.

Over $k$ the remaining projection onto the two independent constant permutation groups is surjective. The group just computed is already the entire kernel allowed by the rational sum and the symplectic form. Hence the combined image is (144), without requiring a chosen splitting of an arithmetic exact sequence. Over $k^+$ the nontrivial sign acts by the other multiplier coset, with no change to the rational sum. Apply Hilbert irreducibility over $k^+$ to a connected normal cover realizing this combined finite quotient, including $k$ and both constant permutation fields. A specialization with full image over $k^+$ retains its whole index-two kernel over $k$. The later quadratic base change preserving these data can be made ramified at a separate prime unramified in this finite extension. Thus the signs, the two independent permutation groups, the translation space in §175, and the parity prescription are compatible.


## 177. Higher-dimensional reduction and large line groups

Independent audit of sections.tex and dimensions.md, 29 December 2026. Let $K$ be a number field. The slicing statement and the automatic existence of a locally soluble torsor of identity type with zero line trace follow as below. The passage to a rational point still assumes the surface implication over the field in question. In particular this reduction alone cannot promote an implication proved only over $\mathbf Q$ to every number field.

### 177.1. Local conditions before specialization

Use a fixed homogeneous cubic equation, excluding the finite set where the equation fails to define a smooth model, as well as the places above two and three. For a smooth reduction of dimension $n\ge3$, the polar quadrics have no common zero on the hypersurface. They define a projective morphism with ample pullback of $\mathcal O(1)$, hence a finite map onto its image. The singular points of any geometric hyperplane section lie in a single Gauss fibre. A uniform set-theoretic bound follows by cutting with $n$ general combinations of polar equations defining that fibre, of total intersection degree $3\cdot 2^n$. One chooses the combinations successively to avoid all positive-dimensional components. No hyperplane is contained in the smooth hypersurface. A nontrivial factorization on the hyperplane would have intersecting components in dimension at least $n-2\ge1$, or a repeated component. Each possibility contradicts finiteness of the singular set. Thus every such hyperplane section is geometrically integral.

The lower bound for its number of residue points is $q^{n-1}-O_n(q^{n-3/2})$, uniformly also for singular sections. [Ghorpade–Lachaud, Theorem 11.1](https://arxiv.org/pdf/0808.2169#page=35). It exceeds the singular point bound outside a fixed finite set. A primitive local hyperplane equation then gives a smooth point that lifts over the local ring. This proves the uniform assertion for a single cut.

At each remaining place choose any local point and any hyperplane through it distinct from its tangent hyperplane. Smoothness there gives an open local prescription. Weak approximation and the open condition of geometric smoothness allow a cut over $K$. Recompute the finite list for each new smooth variety. Taking the last cut from a threefold leaves finite open conditions to combine with the line group prescription.

### 177.2. Integral monodromy

For a smooth complex cubic threefold $Z$, the Gauss image is a hypersurface by finiteness. In characteristic zero the differential has rank three generically. At a smooth image point, differentiating the tangent incidence shows that the point of contact is its dual tangent hyperplane in the double dual. Thus there is a unique contact over the generic image point and the invertible differential means nondegenerate second fundamental form. A general pencil is Lefschetz with a smooth connected plane cubic base $B$. Write $Y$ for the blowup and $S$ for a smooth fibre. The inclusion into $\mathbf P^4$ gives $H_2(Z,\mathbf Z)=\mathbf Z$ via hyperplane degree, by integral weak Lefschetz for the positive bundle $\mathcal O(3)$ of type four. [Halpern-Leistner, Corollary 2.8](https://arxiv.org/pdf/1008.0891#page=7).

For clarity the blowup assertion can be checked directly. Set $U=Z-B=Y-D$ for exceptional divisor $D$. By Thom isomorphism $H_i(Z,U)=0$ for $i=2,3$ since the real codimension of $B$ is four. Thus $H_2(U)\simeq H_2(Z)$ and $H_2(U)\to H_2(Y)$ is injective. The quotient is measured by $H_2(Y,U)=H_0(D)=\mathbf Z$, and an exceptional fibre maps to $-1$. Hence a class in $H_2(Y)$ is zero precisely when its pushforward and its intersection with $D$ vanish.

On $S$, the strict transform is canonically the original hyperplane section since $B$ is Cartier there, and $D|_S=B$ is another hyperplane divisor. Consequently the integral kernel in middle homology is $H_S^\perp=E_6(-1)$. Over the disk containing all critical values the relative third homology with respect to $S$ has an integral thimble basis. Its boundary classes are the vanishing cycles. [Lairez–Pichon-Pharabod–Vanhove, §2.2 Lemma 1 and (11)](https://arxiv.org/pdf/2306.05263#page=7). The complementary disk contributes relative third homology $H_1(S,\mathbf Z)=0$ by excision and the product trivialization. The pair and triple exact sequences therefore give equality over $\mathbf Z$ between the lattice spanned by the vanishing cycles and this kernel. This integral equality is essential for the determinant argument.

For dimension three the Picard–Lefschetz formula on the surface gives $x\mapsto x+(x,\delta)\delta$. [Lairez–Pichon-Pharabod–Vanhove, (8)](https://arxiv.org/pdf/2306.05263#page=6). The vanishing sphere has self-intersection $-2$, also seen by identifying the normal bundle of the real sphere in the local complex quadric with its tangent bundle with reversed orientation. Closing these roots under their reflections gives a simply laced root system with the same lattice. Its determinant three excludes a product of factors of ranks at most six, since every such irreducible factor has determinant at least two. The determinants $7,4,3$ distinguish $A_6,D_6,E_6$. This identifies the system with all the $E_6$ roots, for instance by the common count 72.


The family of lines is finite étale over the smooth section locus, since on each cubic surface a line has normal bundle $\mathcal O_{\mathbf P^1}(-1)$, giving zero tangent and obstruction spaces relative to the base. In blowup coordinates the six exceptional classes and the line through two blown up points already generate the lattice. The classes distinguish the lines by their negative self-intersection. Thus the geometric group on lines contains the preceding Weyl group, and the arithmetic group preserves the line configuration and intersection form. Its upper bound is exactly $W(E_6)$. [Saito, p. 19](https://arxiv.org/pdf/1110.1717#page=19). An independent direct statement for varying hyperplanes of a fixed smooth cubic threefold occurs in [Krämer, Theorem 9(2) and its proof](https://arxiv.org/pdf/1501.00226#page=8).

### 177.3. Specialization with prescribed completions

Use the torsor of markings respecting incidence, or one corresponding connected component of the cover of arbitrary orderings. The cover of every ordering has many components. Since the two groups just computed coincide, the marking torsor has group $G=W(E_6)$ and is geometrically connected. A connected fibre gives a surjective line action because a subgroup acting transitively on the regular $G$-set must equal $G$.

One may prove the needed Hilbert assertion directly. Shrink the smooth parameter open to a nonempty affine chart and take a geometrically integral affine model of the marking torsor there. Outside finitely many primes the model and its residues retain geometric integrality and the finite étale torsor structure. For each conjugacy class choose a separate sufficiently large prime outside the prescribed list. Over its residue field twist this marking torsor by the cocycle sending Frobenius to a representative of the class, with inverse if required by the action convention. The twist has a rational point by the uniform affine estimate. [Ghorpade–Lachaud, Remark 11.3](https://arxiv.org/pdf/0808.2169#page=36).

For uniformity embed this affine torsor by generators and all their $G$-translates. The geometric twists become linear changes in that ambient affine space by finite-field vector space descent, with unchanged bounded equation degrees. Project the chosen points to the parameter space. Weak approximation realizes all these reductions simultaneously with the original local neighborhoods, shrinking to a common affine chart if needed. Étale specialization places every conjugacy class in the resulting Galois image. A proper subgroup would miss some class, since a transitive action on its cosets of size greater than one has a fixed-point-free element by averaging the number of fixed points. This proves the specialization assertion without any arithmetic genericity restriction on the original smooth threefold.

### 177.4. Large line groups on a cubic surface

Fix a cubic surface $X/K$. In dimensions.md interpret $W^+$ as the kernel of the determinant on the Picard lattice, equivalently the even Coxeter length subgroup. This is the index-two group of order 25920. [Saito, p. 19](https://arxiv.org/pdf/1110.1717#page=19). The permutation sign on 27 lines is trivial on all of $W$. Indeed a reflection exchanging the first two exceptional labels swaps six pairs of lines, and all root reflections are conjugate.

Write $\Lambda=\operatorname{Pic}\bar X$ with basis $h,e_1,\ldots,e_6$ and $H=3h-\sum e_i$. The five successive differences and $h-e_1-e_2-e_3$ form a basis of $H^\perp$. Subtract the multiple of the last root given by the $h$ coefficient and use the sum-zero condition on the exceptional coefficients. One may adjoin $e_6$, which has degree one. Thus all six pairings can be prescribed integrally by unimodularity, and also modulo integers. Write $\alpha_i$ for the roots, $s_i$ for the reflections, $g_i=s_1s_i$ for $i>1$. The latter generate $W^+$ since an even word splits into products $s_is_j=g_i^{-1}g_j$ with $g_1=1$.

For $G=W$ or $W^+$ an integral one-cocycle becomes $(g-1)v$ over $\mathbf Q$ by averaging. In
\[
 (g_i-1)v=(v,\alpha_1)\alpha_1+(v,\alpha_i)s_1\alpha_i
\]
the two displayed roots form a primitive pair of basis vectors by an integral triangular change. All pairings are therefore integral. Match them by some $w\in\Lambda$. Then $v-w$ is fixed by every simple reflection, proving $H^1(G,\Lambda)=0$.

By the connecting isomorphism the cyclic-test kernel in $H^2(G,\Lambda)$ becomes the analogous kernel in $H^1(G,\Lambda\otimes\mathbf Q/\mathbf Z)$. For $W$ a cocycle $b$ in this kernel takes each $s_i$ to a multiple of $\alpha_i$, and matching the six pairings gives a coboundary. For $W^+$ write
\[
 b(g_i)=c_i\alpha_1+d_i s_1\alpha_i .
\]
Then
\[
 b(s_js_i)=s_j\big(-(c_i-c_j)\alpha_1+d_i\alpha_i-d_j\alpha_j\big)
\]
for distinct $i,j>1$. The cyclic condition puts this in the span of $\alpha_i,\alpha_j$. In the integral basis tensored with $\mathbf Q/\mathbf Z$ the $\alpha_1$ coefficient is exactly $-(c_i-c_j)$, so there is a common $c$. The six pairings $(c,d_2,\ldots,d_6)$ give the desired coboundary. This proves precisely vanishing of the cyclic-test kernel. The argument makes no assertion about the full second cohomology.


### 177.5. Global duality and the type sequence

Let $M/K$ be the splitting field of the lattice and $T$ the torus with character lattice $\Lambda$. Continuous characters of the absolute Galois group of $M$ with values in the trivial free lattice are zero. Inflation-restriction gives $H^1(K,\Lambda)=0$. A locally trivial class of degree two restricts over $M$ to a character with values in $\Lambda\otimes\mathbf Q/\mathbf Z$ by rational acyclicity, valid by passage to finite quotients. Such a character vanishes by Chebotarev. The class therefore inflates from $H^2(G,\Lambda)$ by the low-degree sequence with $H^1(M,\Lambda)=0$. Local inflation from each decomposition group is injective for the same reason. All cyclic subgroups up to conjugacy are realized at unramified places. Section 177.4 gives $\Sha^2(K,\Lambda)=0$.

Apply both exact sequences of [Demarche, Théorème 6.3](https://arxiv.org/pdf/0906.3453#page=42) to the multiplicative type group $T$. With $P^i$ the local restricted product and superscript $D$ duality, the relevant segments are
\[
 H^1(K,T)\longrightarrow P^1(K,T)\longrightarrow H^1(K,\Lambda)^D
       \longrightarrow H^2(K,T)\longrightarrow P^2(K,T)
\]
and
\[
 P^1(K,\Lambda)\longrightarrow H^1(K,T)^D
       \longrightarrow H^2(K,\Lambda)\longrightarrow P^2(K,\Lambda)_{\rm tors}.
\]
In the first row $P^1(K,T)=\bigoplus_v H^1(K_v,T)$ since the integral subgroups vanish at good places by Lang's theorem and smooth lifting. The real-place Tate convention agrees with ordinary cohomology in positive degrees. The first row gives surjectivity on local first classes and $\Sha^2(K,T)=0$. In the second row the rightmost map is injective by the preceding paragraph, hence all characters on $H^1(K,T)$ come from local pairings.

Characters separate points of this discrete torsion group, so $\Sha^1(K,T)=0$ as well. This uses no finiteness hypothesis on Tate–Shafarevich groups of abelian varieties.

For a smooth geometrically integral projective $X$, the type sequence is
\[
 H^1(K,T)\to H^1(X,T)\to
 \mathrm{Hom}_{G_K}(\Lambda,\operatorname{Pic}\bar X)\to H^2(K,T)\to H^2(X,T).
\]
See [Harari–Skorobogatov, Proposition 1.1 (2)](https://arxiv.org/pdf/1012.1765#page=3) and the [proper case in the subsequent remarks](https://arxiv.org/pdf/1012.1765#page=5). Here it also follows from Hochschild–Serre since the only geometric global units are constants and the torus splits geometrically. Local points split the last arrow locally. Thus the boundary of the identity is locally zero and hence zero. Choose a torsor of that type. Its evaluations on any chosen local points vanish almost everywhere by spreading out, properness, Lang and lifting. Apply the first row above to the negatives of these evaluations. A single constant twist makes all chosen points lift.

### 177.6. The trace check without a general zero-cycle theorem

Write $e$ for evaluation of this torsor and $d$ for its trace on a transverse line section, computed by summing corestrictions. Two elementary facts supply all the rational-equivalence invariance needed here.

First, on $\mathbf P^1_F$ a torsor under a constant base change of an $F$-torus evaluates at every rational point over any extension by restriction of a single class over $F$. Indeed its type is a cocharacter, realized by pushing the torsor of frames of $\mathcal O(1)$ along that cocharacter. This part has zero point evaluations. The difference is constant by the type sequence.

Second, over an infinite field of characteristic zero, line traces agree even for tangent lines having finite intersection. Two lines with finite intersection with the surface can be joined by two pencils of lines through points outside the surface. Choose one such point on each given line and take their joining line as intermediary. Each pencil has a finite flat family of intersection schemes of length three on its parameter line. Take the norm of the pulled-back torsor along this family. For a torus this is obtained after splitting by taking norms of the line bundles for the characters. The tensor identities and descent follow from the multiplicative norm, which commutes with base change. On a fibre supported at closed points this evaluation adds the corestrictions with local lengths as multiplicities, by the determinant norm on a finite local algebra filtered by powers of its maximal ideal. The first fact applied to the parameter line proves trace equality.

At any completion, the image of the torsor contains an analytic neighborhood of the chosen local point by smoothness. Choose $P$ there off the 27 lines. Its tangent plane section is geometrically integral since otherwise a singular point of a reducible plane cubic must belong to a line component. It has a double point at $P$ and is normalized by $\mathbf P^1$ via projection from $P$. A general tangent-plane line through $P$ gives the cycle $2P+Q$ with $Q$ smooth and rational. Consequently $d_v=e(Q)$ since $e(P)=0$. The preimage of $P$ on the normalization has degree two, including multiplicity in the cuspidal case. By the first fact its evaluation is $2e(Q)$, while by pullback it is $2e(P)=0$. Thus $2d_v=0$ everywhere. Since $\Sha^1(K,T)=0$ we get $2d=0$. Twisting by $-d$ preserves local solubility using the points $Q$ and changes trace to $d-3d=0$.

Therefore for the two stated surface groups the proposed locally soluble identity-type torsor criterion, with the trace condition included, is automatic from local solubility of the surface. Whenever the sufficiency direction of that criterion over $K$ is available for the full Weyl group, §177.3 gives the Hasse principle for all smooth cubic hypersurfaces of dimension at least three over that $K$. The cited cohomology and geometric results establish the reduction. They do not themselves supply that sufficiency direction.
