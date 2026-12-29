> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 3807–3886*

## 63. Independent audit of the c-signs in the two fixed curves

This section uses [family_geometric §§52–55,63–65](../antecedents/family_geometric.md), abbreviated FG. It concerns **the two fixed curves**. The sign line \(L_s\), the old pencil torsion T, the extra involution and the submodule deficits in the gluing calculation of §§44–62 play no role here. Use the notation V,T,U of FG, and c for the nontrivial element of \(k/k^+\). Assume the stated full image (FG144), together with the geometric and local inputs of FG63. I find the signed arithmetic argument valid under these hypotheses. The only restriction needed on the initial c-parts of the three Selmer groups is the one parity (FG143). The checks below give explicit switch data and the point at which the parity is used.

### 63.1. Duality and the signs on the connecting maps

On a fresh inert place take lower Frobenius F and upper Frobenius \(P=F^2\). The involution on upper unramified readings is F on the module coinvariants. On tame inertia readings it is \(-F\) on module invariants since conjugation raises inertia to the lower residue cardinality, congruent to minus one modulo three. Use these rules even when the chosen Frobenius on the whole finite Galois extension has order divisible by three. One need only split the signs on the P-invariants or P-coinvariants. On those spaces F has square one.

The numerical first pairing on each of V and T is symmetric and F-invariant; its identification with the Tate dual introduces the cyclotomic sign. The numerical first pairing on U is alternating with multiplier minus for F, so on U the Tate-dual identification is equivariant. This is the pairing distinction between the skew isogenies \(\lambda,\varphi\) and the symmetric polarization \(\psi\). The induced local cup pairings on V,T therefore pair opposite c-signs perfectly, whereas each c-sign of U has a symmetric perfect pairing on its own. All old and new Kummer subspaces are self-annihilating for these pairings by local isogeny duality. In particular on an old U summand one can change just **one** c-sign when the other has transverse rank zero.

For \(W=B[\lambda_B]\) the arrows \(U\to W\to T\) are equivariant, whereas \(A[\lambda_A]\to U\) is anti-equivariant for c since induced by \(\varphi\). Write the latter quotient as \(U\otimes\epsilon\) over the lower field, with \(\epsilon\) the cyclotomic sign. These two exact sequences are dual for numerical F-invariant pairings. To see the signs directly, the perfect isogeny pairing of \(B[\lambda_B]\) with \(A[\lambda_A]\) is multiplied by the cyclotomic character times the sign of \(\lambda\), hence fixed numerically. The restricted pairings on corresponding graded pieces are given, up to signs, by the isogeny pairings for \(\psi\) and \(\varphi\) by composition. For an invariant t of T lift it to W and take the displacement under P. Pair this displacement with a lift on the other side of an invariant u of U. Moving P across the pairing gives \(P^{-1}-1\), which acts as minus the corresponding displacement in coinvariants. Thus the two connecting maps are transposes up to sign.

Consequently if \(D_P:T^P\to U_P\) has ranks \(e_\pm\) on the indicated signs, the opposite \(E_P:U^P\to T_P\) has ranks \(e_\mp\). In particular a plus element of \(U^P\) contributes the rank \(e_-\). The sign of the new \(\psi\)-inertia class, read in the domain of \(E_P\), is also reversed by F. Both reversals are essential. In the notation of FG55.3 the resulting ranks, with the second column giving the common dimension of the old and new local subspaces in that sign only for U, are
\[
\begin{array}{c|c|c|c}
 &\text{old dimension}&\text{intersection}&\text{new dimension}\\ \hline
 V^\pm&v_\pm&0&v_\mp\\
 T^\pm&t_\pm&e_\pm&e_\pm+t_\mp-e_\mp\\
 U^\pm&d&e_\pm&d
\end{array}
\]
Indeed on **unramified T values**, \(E_P(U^\mp)\) has T sign \(\pm\) and rank \(e_\pm\).

Use Poitou–Tate over the lower field for the V or T problem and its dual, identified with the minus problem by restriction of degree two. Holding all other local conditions fixed, the change of the signed global difference is the change in the plus local dimension. The two formulas are therefore
\[
             \Delta_C=v_--v_+,\qquad
             \Delta_T=t_--t_++e_+-e_- .
\]
For U the two transverse ranks are \(d-e_+\), \(d-e_-\), separately. The incident prime need not have a specified angular unit for its twisting scalar. In rank one the old relaxed image, if it contains the old line, is equal to it by maximal isotropy, and the new line is transverse.

### 63.2. Explicit choices on the translation tuple

Here are details checking the norm constraint on the two rank-one U switches. Let \(r\equiv0\bmod3\) be odd and let \(D_0\equiv0\bmod3\) be even. In all the inert switches for U use \((1,D_0-1)\) on V, giving zero plus and minus. On U use one symplectic plane on which F acts by \(1,-1\), and the remaining planes with characteristic polynomial \(z^2+z-1\). This is an anti-symplectic operator with just one P-fixed plane. Write \(u_\pm\) for its eigenbasis. The indicated planes have no eigenvalue \(\pm1\). 

For a T vector t whose cycle entries have eigenvalue \(\sigma\) under the branch permutation, put \(B_F(t)=\sum t_i b_i(F)\). On the displayed choices this can be read on an actual augmentation vector. The cocycle rule gives
\[
                   D_P(t)=(1+\sigma F) B_F(t)
                       \quad\bmod(P-1)U
\]
up to overall sign. This follows by lifting the ramification differences via the thirds of \(Q_i-p\) as in FG53.1. Choose the fixed label 1 with \(b_1(F)=0\), so \(Q_1-p\) has a rational local third, and impose \(\sum b_i(F)=0\).

* To remove a plus class of U use \((1,r-1)\) for F on the second labels. Take an alternating vector on the even cycle and put \(u_-,-u_-\) in two consecutive positions of the translation tuple, zero elsewhere. Then \((t_+,t_-)=(0,1)=(e_+,e_-)\).
* To remove a minus class of U use \((1,1,r-2)\). A plus generator has cycle values \(0,1,-1\), using \(r-2\equiv1\bmod3\). Take \(u_+\) at the second fixed label and \(-u_+\) at one position of the long cycle. Then \((t_+,t_-)=(1,0)=(e_+,e_-)\).

Thus even the full T subspace is unchanged in each case, and the U change has transverse rank one in just the desired sign. The required old class can be given a nonzero reading there. The two calculations on translations and on the class can be made simultaneously by §63.4 below.

### 63.3. Independence of the two difference adjustments

After removing U, always take F on U without eigenvalues \(\pm1\). The available changes of the signed differences are the full product
\[
                             \{2,0,-2\}\times\{1,-1\}.
\]
For the first coordinate use \((2,D_0-2),(1,D_0-1),(1,1,1,D_0-3)\). In particular in the first case F need not fix a label, but P does. In this case the plus vectors modulo constants have zero displacement since the length-two cycle is prime to three. Hence the fixed dimension counts still apply. The second coordinate uses the same two permutations as in §63.2 with zero translations. All these choices give local points over the upper completion, and a local norm for p.

Let the current signed differences be \(s_V,s_T\). The only prerequisite is that \(s_V\) be odd. Choose an integer
\[
       n\ge\max\{|1-s_V|/2,\ |1-s_T|\},\qquad n\equiv1-s_T\bmod2 .
\]
Use \((n+1-s_T)/2\) of the positive second changes and the others negative. Independently choose \(|1-s_V|/2\) nonzero first changes in the required direction and all the others zero. This gives exactly one for each difference as an equality of integers. Newly created classes at the adjustment places are permitted.

For the remaining removals at a split prime the full signed old condition modulo the common intersection is two-dimensional for the selected branch module. The opposite signs with nonzero readings at a distinguished prime give independent vectors in this space by the two conjugate coordinates. Thus the relaxed image is exactly the old two-space and there is an exact decrease of one in both signs. If the signed difference is one and the mark is plus, there is always a removable pair until the whole space is the mark. The other two modules are unchanged by the choices of FG63.5.

### 63.4. Simultaneous classes and the ray condition

For completeness \(H^2(S_n,k_3)=0\) with trivial \(k_3=\mathbf F_3\) can be checked without a multiplier table. In any central extension by this group each simple transposition has a unique lift of order two. The lift of a product of two simple transpositions has its Coxeter power in the central kernel. That power is inverted by conjugation by the first lift, and so is one, because the kernel has odd order. The Coxeter relations give a section. Together with Shapiro for the permutation module and the two augmentation sequences, this gives exactly the one mark in \(H^1(S_n,V_n)\) when \(3\mid n,\ n\ge6\). Absolute simplicity and scalar commutant follow by taking a transposition difference of a nonconstant representative. All these statements apply also at \(n=6\).

For the full group (FG144) the translation kernel has no equivariant maps to V or T by the central minus in the linear symplectic factor. A map to U would require an invariant of \(k_3^r/k_3{\bf1}\), impossible by the untouched coordinates of each transposition. These statements are for the linear quotient acting on the translation kernel, which does not require the minus to be central in the affine group. Inflation-restriction gives precisely the mark lines and no U inflation as claimed in FG63.1. Restricting a sign basis independent modulo the marks to the kernel of (FG144) therefore gives surjectivity onto the direct sum of all corresponding copies. A missing quotient would have a simple quotient, hence give a linear dependence over \(k_3\) among the restricted classes of one kind. No semisimplicity assertion for arbitrary modules of the finite group is used.

For an inert place, choose a lift of lower Frobenius with the indicated affine action. On either sign an independently adjustable value at F gives upper reading \(1\pm F\) times that value in P-coinvariants. This map surjects onto the required sign since two is a unit. At the split primes there is no trace constraint at the distinguished prime. The independent adjustments and the affine tuple are compatible with adjoining the lower ray class field. The group of all these data has no abelian quotient of order three by the same absence of trivial quotients, the perfect symplectic factor and the symmetric groups. Its intersection with the abelian ray class field has order prime to three. Thus the chosen element can be lifted to the compositum with ray component of order prime to three, allowing a principal power coprime to three with a generator locally a cube at the protected places. All new ramification outside the protected list is at the chosen prime. Any previously chosen places belong to the list for the next step. This justifies iteration on the **current** spaces without a bound on their prior dimensions.

### 63.5. Cusp parity and the terminal Cassels–Tate step

The controlled place of FG64 gives a local term \(-1\) in the lower-field Wiles formula after the indicated ramified quadratic extension. Indeed on the tail both separated branch points are rational over that completion, so its first kernel has plus sign and contributes one to \(H^0\). Its whole primary point group over the cyclotomic completion equals this line, because the order-three inertia scalar differs from identity by \(\lambda\) times a unit. Its Kummer under the anti-equivariant \(\lambda\) is entirely minus. The unramified complement contributes zero, since the unramified signed first cohomology has dimension exactly the invariant dimension. At the other old places including the infinite and 3-adic places the two split copies give an even total. Elsewhere the local conditions are unramified. The global \(H^0\) terms vanish for both dual problems by the full branch action, preserved by disjointness. This proves the odd parity input. The choice requires only one local branch with the specified cusp over an inert prime. Other places above the same original prime need not have that cusp, since the later quadratic may be chosen split at all of those which are exceptional. No effective knowledge of a Mordell–Weil parity enters.

Finally the claim that a finite nonzero alternating module with skew \(\lambda\) and an isometric c anticommutes with \(\lambda\) cannot have one-dimensional \(\lambda\)-kernel has the following direct check. Such a module would be cyclic over the Eisenstein DVR and have even positive length h by square order. A signed generator has opposite sign from its nonzero bottom \(\lambda^{h-1}\) multiple. The latter pairs trivially with the generator by c-invariance and with the remaining maximal submodule by skew adjunction. This contradicts perfection.

In the second-curve application \(\psi\) is an isomorphism on the finite primary Tate–Shafarevich groups because its kernel there vanishes and duality gives equal orders. Thus the alternating form transported by the symmetric polarization \(\psi\) is perfect on the B group and c-invariant. The order bound on the \(\lambda_B\)-kernel follows from \(\lambda_B=\varphi\psi\) and the final T dimension. The argument applies to this module and separately to the principally polarized C group. This uses finiteness on the particular twists and their duals. No uniform exponent is implied.

The signed conclusion therefore reduces to the geometric inputs, especially construction of the full affine image and preservation of the single cusp when imposing the pointed cover. For the symplectic pencil itself the transvections and the third-division translations in FG65 are calculated over the geometric ground field. After retaining the two arithmetic branch groups, the lower group includes every required negative-multiplier choice by a coset of the upper group. This last assertion needs the affine description over the lower field, as supplied by the **rational** cube-root bundle of the branch divisor and the ordinary point p. It would not follow from a geometric symplectic quotient alone.
