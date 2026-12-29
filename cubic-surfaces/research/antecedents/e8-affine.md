> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 5–226*

## 1. The deck transformation is integral on the actual Prym

Write $\pi:D\to D_+$ for the étale double cover, $\iota$ for its involution and $A$ for the connected Prym. The symbol $U$ means the correspondence of §20.2, including its action on $\operatorname{Jac}D$. On the Prym $U^2=-3$ and $U^\dagger=-U$. Then
\[
                  U\pi^*=-\pi^*
           \quad\text{on }\operatorname{Jac}D_+ .                    \tag{1}
\]
Indeed in a smooth fibre and for a fixed nonzero $T$, the three $S$ with $e_3(T,S)=\zeta$ give one representative from each of the three other sign pairs. The associated operator on classes pulled back from $D_+$ is the sum over the whole four-point fibre of $D_+\to\mathbf P^1$, minus the original pair. The first part factors through $\operatorname{Jac}\mathbf P^1=0$. Moving degree-zero divisors off the branch set proves (1) on the Jacobian.

Every point of $A[2]$ lies in the image of $\pi^*$ on geometric points. In fact $\iota$ acts as $-1$ on $A$, so the corresponding line bundle is invariant. Take any isomorphism with its pullback by $\iota$. Its composite with the pulled-back isomorphism is a scalar. Rescale by a square root of its inverse to satisfy the descent identity. Étale descent gives a line bundle downstairs, of degree zero since its pullback has degree zero. By (1) the endomorphism $1+U$ kills $A[2]$. In characteristic zero the subgroup is étale, so the endomorphism factors uniquely through $[2]$ on $A$. Thus
\[
       \sigma=-\frac{1+U}{2}\in\operatorname{End}(A_{\bar k}),\qquad
       \sigma^2+\sigma+1=0,\qquad \sigma^2-\sigma=U=\lambda.
                                                                    \tag{2}
\]
The factorization descends to the field of definition of $U$. In particular $\sigma^\dagger=\sigma^{-1}$, and $g\sigma g^{-1}=\sigma^{\chi(g)}$ by the sign rule on $U$. The principal polarization of the étale Prym is preserved, since the calculation of the adjoint with the restricted Jacobian polarization differs by the common scalar two. This gives actual principally polarized cubic twists by $\sigma^{\phi(g)}$ for the cubic Kummer cocycles $\phi$ on a working field $k$ of nontrivial cyclotomic sign $\chi$.

Consequently $T=T_3(A)\chi$ is free of rank eight over $\mathcal O=\mathbf Z_3[\sigma]$, the DVR with uniformizer $\lambda$. Indeed it is finite and torsion-free and has $\mathbf Z_3$-rank sixteen. Use $T_s=T\otimes s$, with $s=1,\chi$. As in `mastersetup.tex` the length-$a$ quotient with first sign $s$ is $A_{s\chi^{a-1}}[\lambda^a]$, including the current twist. Since $\lambda^\dagger=-\lambda$, its Cartier partner has first sign $s\chi^a$. The two local Kummer conditions are exact annihilators. Projection of a prescribed local Kummer to a shorter level is onto by division on the same local target point. Under bottom inclusion preserving the source variety the preimage of the longer Kummer condition is the shorter one, since the class on the abelian variety is unchanged. These statements apply at 3 and at bad places.

The perfect alternating Weil pairing on the lattice gives the symmetric nondegenerate residual form $\beta$ of `affineswitch.tex` lines 423–490. For example use $e(\lambda v,w)\bmod 3$, with a compatible generator of the target and the appropriate common sign. Its radical on the lattice is $\lambda T$ because $e$ is perfect and $\lambda^2=-3$. Its two sign factors under Galois cancel. The first digit on the joint residual kernel is self-adjoint for this form, since the cyclotomic multiplier there is one modulo three. No comparison of $\beta$ with a chosen multiple of the intersection form on a reducible residual representation is required.

## 2. A spanning affine set and the exact initial data

Use $R=F^\perp/\mathbf Z F$ on $S=\operatorname{Bl}_{L\cap X}X$ and the isomorphism $j:R/3R\to A[\lambda]=M$ of §20.2. With origin $E_1$, take
\[
 \mathcal C=\{E_1,E_2,E_3\}\ \cup\ \{\text{the 27 surface lines}\},
 \quad w_c=j(c-E_1),\quad r_c=(1,w_c),\qquad
 \eta(g)=j(gE_1-E_1).
\]
The linear action on $V=\mathbf F_3\oplus M$ sends $r_c$ to $r_{gc}$ via $(a,w)\mapsto(a,\rho(g)w+a\eta(g))$. In particular the set is stable under all the affine transports. It need not be transitive.

The differences of this set generate $R$ **integrally**. Indeed the surface lines generate $\operatorname{Pic}X_{\bar k}$, since in a blowup basis they include all $e_i$ and a line of class $h-e_1-e_2$. Together with $E_i$ they generate $\operatorname{Pic} S_{\bar k}$. Each generator has intersection one with the fibre $F$, so any combination in $F^\perp$ has coefficient sum zero. It is a sum of the indicated differences. Passing to $R$ and then modulo three proves that the differences span all eight dimensions and the columns $r_c$ span all nine. Equivalently $V$ is the reduction of $\operatorname{Pic} S_{\bar k}/\mathbf Z F$ with the map to the first coordinate given by intersection with $F$. Although the representation can have fixed vectors, this proof uses neither complete reducibility nor vanishing of $H^1$ of the line group.

Both types of centres matter. Differences between the surface lines alone span a space of dimension at most six. Even the sum of their span and the span of differences **within** the basepoint triple lies in the kernel of the functional “sum of the last three exceptional coefficients modulo three” on $R/3R$. This functional vanishes on $F$ and is nonzero on $\ell-E_1$. Thus one needs mixed differences. The constructions may take such a difference directly between two types at separate split primes. There is no requirement that a Galois element send one centre to the other.

Here are sufficient initial data for a given final height $N\ge3$. The interpolation below takes them as hypotheses.

1. Work over $k$ with nontrivial $\chi$. Choose the finite Galois field $L/k$ containing $\mu_3$, splitting $M$ and factoring the affine action and $\eta$. It may contain any **fixed** extra data, in particular the residual order representation needed in `finalpacket.tex`. Put $G=\operatorname{Gal}(L/k)$. Enlarge the old set to kill the class group of $\mathcal O_{L,S}$ modulo three, using good unramified places as needed.
2. Fix a finite $H\ge N+2$. At the pointed old places take fixed local scalars and actual Kummer lifts through every needed precision, including the marked first reduction with its precise representative. Retain identifications of twists and the frame vectors in $\lambda T$ as in `mastersetup.tex`. At additional good places use unramified data. At all other scalar primes require good reduction before the scalar ramification, splitting in $L$, a normalized inertia acting by $\sigma$, and scalar action through the required precision, with the chosen Kummer lift in the form $(1-R)w$ and centre in the indicated list. The standard choice has old untwisted Frobenius identity through that precision. The full scalar action implies triviality of the coefficient multiplier to the necessary precision by the perfect pairing. One may enlarge the fixed precision to cover these conditions.
3. Require a global length-two mark $X_2=\eta+\lambda\xi$ on that twist with the stated local comparisons. Reserve at least one ordinary split reference inertia $\delta_c$ per centre, with $X_2(\delta_c)=-\lambda w_c$. Extra copies are allowed. Require $\mathcal I_2(\mathbb B)=0$ for every alternating scalar-invariant form of level $\le H$ whose coboundary has level $\le2$, as defined in `mastersetup.tex`. The initial comparison at a pointed place includes the frame, even when that frame has zero coboundary at the precision being considered.
4. For the terminal packet argument also require a bound on the **number** of old places and first dimensions independent of $N,H$, with any fixed minimum reference counts and the residual order field chosen in advance. The field-of-definition and disjointness requirements of the terminal argument must hold on the chosen $k$. Odd total first dimension modulo torsion is an additional hypothesis for that stopping argument. It is unnecessary for the finite-height interpolation by itself.

The initial forms and frames in item 3 are genuine conditions. A length-two class in a Selmer group alone does not furnish them. The separate initial argument must justify them or another stopping argument must avoid them.

## 3. Arithmetic interpolation under these hypotheses

**Transfer of the marked induction.** Assume the scalar source, symbol prescription, filtered elimination and cochain calculations in `affineswitch.tex`, `tower.tex` and `prism.tex`, with the hypotheses listed above. For each fixed $N$ one can continue the given data, changing the scalar, to one actual length-$N$ global mark with its pointed comparisons and pure conditions. All ordinary scalar sites retain the allowed first centres and all original references remain available. When $m=2$ there is a bounded preliminary support change for the inflated pairs. Afterwards the successive applications for $X_m\to X_{m+1}$ use at most three collections of orders $2m-3,2m-2,2m-1$, omitting the first at $m=2$. In each collection one may retain at the origin any fixed finite list of additional outputs of strictly smaller arity and bounded exponent independently of the number of repetitions. The first collection at $m\ge3$ needs only triple templates. This is the interpolation interface in `finalpacket.tex` lines 45–79, except for its separate parity condition.

Here is the reduction, spelling out where a dependence on the fivefold, a transitive orbit or a division by its order would have mattered.

### 3.1. Regular sources and the two graphs

Use the left regular module of $G$ throughout, including when $3\mid |G|$. For the designated reference $\delta_c$ take its scalar column supported at the one distinguished place above its split prime, the unramified character dual to the chosen inertia. Its evaluation on every old scalar character is that character's value at $\delta_c$. The translates of these columns are mutually isotropic. For the preliminary step use identity Frobenius and zero column. These are exactly the natural types used in `affineswitch.tex` lines 12–205. In the global scalar equations the $S$-class condition makes localization in degree two injective over $L$, and the localized scalar degree-one classes a Lagrangian subspace. The scalar source $B_q$ is then obtained by fixing its single new valuation and correcting its old localizations by an old scalar class. For a residue $v$ in any coefficient module the projection $e_g\mapsto gv$ gives the corestriction. There is a single residue $v$ at the distinguished prime. There is no application of restriction followed by division by $[L:k]$.

The symbols and paired duplication in lines 206–422 are on scalar arrays. Balanced arrays have sum zero for every type and orientation, hence vanish upstairs at the old places. The ordered commutator used in the prescription adds $b(s)c(t)-b(t)c(s)$ to a primitive with differential $-b\cup c$. Thus one can insert the indicated pair and triple entries without altering the underlying old data. Exchanges of orientations have the factor $\chi$. The prescription on distinguished orientations followed by simultaneous translates is essential for the later three-input cancellation. A projected regular source may use all eight coordinates. The proof of the scalar prescription occurs before this projection.

In the antidiagonal completion take the number of pairs in each required subtype strictly larger than the largest dimension of the **actual** systems, including $D_{\rm ord}/\lambda D_{\rm ord}$ when using the terminal auxiliary order $D_{\rm ord}$. This is the spectral avoidance in the paired-prime lemma. A symmetric matrix over $\mathbf F_3$ with irreducible characteristic polynomial of degree greater than every such dimension has no eigenvalue in common with any of the represented diagonal defects. The trace-form proof adjusts the determinant by the norm, valid in even dimension too. Padding by multiples of three preserves the requested residue-array equations and does not consume additional binary variables.

On a newly active block the local representation is unramified before twisting and its inertia after twisting is $\sigma$. There is no nonzero fixed vector of $\sigma$ in the rational Tate space, by (2). Its fixed vectors modulo the lattice are precisely $(\sigma-1)^{-1}T_s/T_s$. Thus an arbitrary inertia reading $v$ gives the whole Kummer graph
\[
                 X(\operatorname{Frob}_q)=
                 \frac{R(\operatorname{Frob}_q)-1}{\sigma-1}\,v .
\]
Use Frobenius with new scalar reading zero. The quotient is integral at split residual primes. This is the exact graph of lines 496–554, including higher length. The old Kummer conditions have the required lifting and division properties by §1. The preservation of both first groups for an invertible block and the existence of exact length-two affine continuation in lines 555–776 now use only regular subtraction and the two affine endpoint types
\[
  d=w_c-w_{c'},\qquad d=g*w_c-w_c,\qquad g*w=\eta(g)+\rho(g)w .
\]
Both stay inside the allowed list in the sense of the end-block lemma. For the optional adjusted third endpoint the spare weights exist because one can solve $\sum b_c=0,\ \sum b_c w_c=-d$ by §2. This verifies the geometric hypothesis at every endpoint without requiring an orbit of size 30.

The filtered inverse and finite extraction in lines 777–1733 use only the lattice, the graph, the lift and division properties, and prescribed finite data at the old Frobenii. The old strict representatives remain valid on all blocks since the strict degree-one kernel over $L$ is zero and a strict class downstairs is then inflated. Local trivializations for balanced maximal terms are taken on the regular module and projected. When retaining last-order tests the allowed projection is on the subgroup of errors concentrated at that order. The earlier errors must be retained as well. In particular the use of finite extraction here does not replace a last digit of a cyclic group by an additive coordinate.

### 3.2. The duality step and the affine exceptional tests

For $m\ge2$ use the pairs $(\mathbb B,z)$ of `tower.tex` with
\[
 U_m=\lambda^mT/\lambda^{m+1}T,\quad
 C_g(w)(\lambda^m v)=d\mathbb B_g(\widetilde w,\lambda^m\widetilde v),
 \qquad dz=-C\cup\eta .
\]
The matrix part has adjoint sign $(-1)^{m+1}$. The compact-support test $\mathcal J_m$ is defined using the true local comparisons, including invariant frame vectors at pointed places. Vanishing for $\mathbb B=0$ first gives a true lift by duality. The effect of homogeneous changes on the pure tests is the pairing with $C\cup\eta$, including the pointed correction on frame vectors. Orthogonality of localized images yields exactly the indicated equation on $z$ with its local conditions. This is the duality argument of lines 34–212. It works with any finite residual module with the stated pairing, including nonzero rational first torsion. The resulting values are killed by three on actual solutions satisfying the earlier pure tests because $3z=0$ and $3\mathbb B$ drops two levels in its coboundary.

For completeness, at a full path let $e$ be the probe reading on the test. Vanishing of the two-ended coefficients
\[
        \beta(d_A,e_B)+(-1)^{m-1}\beta(d_B,e_A)
\]
for all endpoint choices implies that every relation among the $d$'s is a relation among the $e$'s. Indeed test a relation in the first argument and use nondegeneracy and spanning in the second. Hence $e=P d$ with $P^\dagger=(-1)^mP$. Applying this to differences shows $z(\delta_c)=P w_c+b$ for a **single** constant $b$, common to the 27 and the three. Applying it to transports and subtracting the equations for two centres gives
\[
        P\rho(g)=\chi(g)^m\rho(g)P,\qquad
        P\eta(g)=\chi(g)^m\rho(g)b-b .                              \tag{3}
\]
This need not force $P$ or $b$ to vanish. Use the exact correction of `tower.tex` lines 213–309. A lift $\Pi$ of $-P$ with the required adjoint sign is obtained by averaging any $\mathcal O$-linear lift with its signed adjoint. The corresponding alternating form of level $m+2$ and the lifted functional for $b$ satisfy the cancellation identity on the last layer by (3). Their pair has zero trace and subtracts precisely the affine readings on all the references. The available level $H$ includes this correction. This step is especially important for $E_8$ because an invariant functional need not vanish.

For a normalized pair use
\[
           \Delta_g(a,w)=C_g(w)+a\{z_g-C_g(\eta(g))\}.
\]
This is a cocycle in $\mathcal R_m\subset\operatorname{Hom}(V,U_m^*)$ with the indicated matrix symmetry. It vanishes on the references. A coboundary **in that submodule** has zero evaluation by the level-$(m+1)$ correction of `tower.tex` lines 310–end and the already imposed pure tests. The symmetry assertion in the next step is needed here. Mere exactness in all bilinear forms would be insufficient.

### 3.3. The three collections, including the order-two insertion

Use `prism.tex` lines 36–667 for the continuation of pairs, cochain expansion, cancellation of the one-input terms and the three-input calculation. The following checks specify the algebraic content of this use.

* In a collection with invertible residual matrices the old primitive $z$ changes by the regular sources of its residual readings. The equation on $z$ is independent of the new scalar. It has zero inhomogeneous term on the new decomposition groups, because $\eta$ vanishes and $d\mathbb B=0$ there. Conversely subtraction of its new residues makes the primitive descend. This retains exactly the same group of tests with the same old local conditions. Normalized pairs have zero change. Inflated normalized pairs have $z$ already factored through $G$.
* A marked change of order $i\ge1$ has at most $2i-1$ binary labels in its additive expansion, using the exact first affine correction. The top mixed orders at costs adding to $m$ can be read before any choice of digits. The term with one affine column and one last translation is $\Delta\cup U\cup Z$, where the first inputs have the signed affine action on $D=V\chi$ and the last input has sign $\chi^{m-1}$. The extra $\chi$ on $D$ gives the correct last sign. For $m=2$ use instead the alternating form
\[
 \Omega_g((i,u),(j,v))=C_g(u)(\lambda^2v)
                +iN_g(\lambda^2v)-jN_g(\lambda^2u),\qquad
 N_g=z_g-C_g(\eta(g)).
\]
Restriction of the second argument to translations identifies the alternating module with $\mathcal R_2$. This holds since the quotient by translations has dimension one. For this pencil the dimensions are $\binom{9}{2}=36=28+8$. The identity uses alternation, not a particular decomposition of $M$.
* The primitives for one maximal input and for the discrepancy contracted with a regular input use Shapiro with the distinguished coordinate normalized to zero over $L$. That coordinate before normalization is a character and can be subtracted by Shapiro. For the three-input comparison the relevant tensor of regular modules is free for the diagonal action since every orbit is free. The anchor prism chooses the orientation of one label, then sums over the orientation tuples before projecting out of the regular modules. With the equal-orientation triple tensors, only the distinguished triple could meet the distinguished inertia. Its coefficient in the primitive is zero by the repeated-vertex identity. These steps use $G$, its free regular modules and the leading affine and linear actions. They impose no transitivity or simplicity on the smaller modules. This is precisely the point where a quotient calculation using just one constituent could give the wrong equation.

For $m\ge3$ the first collection has degree $2m-3$. Use eight spanning rows $a_i$ and nine spanning columns $r_c$. The row-and-column prescription in `prism.tex` lines 713–775 imposes
\[
     \sum_{c,g} h_{icg}\,g r_c=0,\qquad
     \sum_{i,g}h_{icg}\chi(g)^{m+1}\rho(g)^{-1}a_i=0 .               \tag{4}
\]
The eight rows arrive as linear combinations of differences of the available centres, possibly mixing the two sets. Take distinct subblocks for these differences, with common scalar labels along the path. The row weights may be chosen with zero sums, one of squared sum zero and mutual product one as in the source. Interior probes of squared sum one exist already on two physical pairs, with opposite signs. The extra rows therefore do not increase the number of binary labels. The antidiagonal padding of §3.1 applies to each subtype.

The surviving coefficient under (4) is a unit times
\[
                    \sum_{i,c,g}h_{icg}\Delta_g(g r_c)(a_i).
\]
All old error coefficients on these templates are zero by balance. A dual combination killing this span has
\[
           \Delta_g(g r_c)(a_i)
                =\alpha_i(g r_c)+\chi(g)^{m+1}b_c(\rho(g)^{-1}a_i).
\]
At $g=1$ the two families are opposite evaluations of one bilinear form. Indeed one can use bases here, or use spanning on each side to see that all relations on one list are respected on the other. Hence $\Delta=dS$ in the unrestricted module. For a joint annihilator including the order-$(m-1)$ errors one also uses the two-ended difference and transport paths. The contraction formula of lines 776–844 absorbs the reference term $S(r_i^0)$ into the old test readings. The adjusted displacement test has the same form as (3) with $m$ replaced by $m-1$ and $e$ replaced by $e-S_1d$. It gives a matrix $P$ of adjoint sign $(-1)^{m-1}$, and the matrix $P+S_1$ together with the constant column defines an equivariant map $V\to U_m^*$. Subtract it from $S$. The new matrix $-P$ has sign $(-1)^{m+1}$ as necessary. Thus the joint annihilator has initial evaluation zero by §3.2. All these first paths use **triple** prescriptions only.

At $m=2$ the preliminary insertion of lines 845–906 uses two disjoint copies of a spanning list of nine columns each, padded by paired duplicates. In both equations replace the list of 27 by these spanning columns. The equations are
\[
          \sum_{j,g}h_{ijg}g r_j=0,\qquad
          \sum_{i,g}\chi(g)h_{ijg}g^{-1}r_i=0.
\]
They preserve the designated two-layer centre readings and the scalar equations. The resulting coefficient is the contraction with $\Omega_g(g r_j,r_i)$, up to a unit. The same argument at $g=1$ gives an unrestricted bilinear primitive. Antisymmetrize it, valid since two is invertible, to obtain the primitive in the alternating module. This proves the annihilator statement. The changes need not preserve the first dimensions. Compute those spaces only after this insertion. Its size is bounded in terms of the fixed residual group and the two fixed spanning lists, because all inflated discrepancies factor through that group. Increasing $H$ only changes which finite data the chosen Frobenii must respect.

For the second collection use the path of lines 907–987 with separate scalar block of centre $w_c$, and the two-centre difference $d$. The tensor evaluation is a unit times
\[
                             \Delta_h(r_c)(\lambda^m d),\qquad h\in\Gamma_L .
\]
The old scalar character entries of $\Delta|_{\Gamma_L}$ vanish at all the references and their translates, exactly the prerequisite for the pair prescription. Vary $d$ and $r_c$ independently. Their spans are $M$ and $V$, so only the inflated discrepancies annihilate these coefficients. They were treated in the preceding collection. The degree is $2m-2$.

The third collection has degree $2m-1$ and gives the affine readings of §3.2 on the moving $z$'s, by lines 988–1069. Its annihilator reduces to normalized pairs by (3). Thus all three joint annihilators have zero value on the initial solution at the indicated stage. For the full extraction keep the lower equations, old strict and local errors, earlier pure conditions, and any fixed further outputs of strictly lower degree. The finite groups to which the error expressions belong are fixed before repetition at this stage. Each nonzero leading character has arbitrarily many isolated detecting products. The finite extraction argument of `affineswitch.tex` and the joint extraction of `prism.tex` then give a common choice. One re-evaluates the actual marked solution and the finite data at each of the at most three stages. The compact-duality step gives the next length with its pure conditions. This proves the stated transfer.

## 4. Boundary of the conclusion

* The characteristic-three finite constructions above require only $2^{-1}$, the alternating and symmetric identities, and nonzero scalar normalizations. No coefficient is divided by $8$, $9$, $27$, $30$ or the splitting degree. In particular the nine-dimensional affine module presents no denominator obstruction.
* In the proposed finite stopping argument the usual negative-sign good-prime parity adjustment for dimension five **fails** here. If $g$ has two-power order and negative sign, its residual action is semisimple orthogonal. All eigenvalues other than $1,-1$ come in inverse pairs, so $\dim M^{g=1}-\dim M^{g=-1}$ is even in dimension eight. Existence of a fixed line or a fixed basepoint at that prime does not fix the parity. A different place or another stopping argument is necessary. The scalar-reference collections preserve parity after it has been arranged because their new places have positive sign and the two local Kummer spaces are exact dual annihilators there.
* The element $\sum_{i=1}^3 E_i-3E_1$ gives a fixed residual vector. It is nonzero since its square is $-6$, incompatible with being a multiple of three in $R$. The torsion quotient in the parity test must be the actual one. An ordinary scalar inertia still forces rational three-primary torsion into the first kernel. Its first Kummer on inertia is nonzero for every nonzero such target point. Thus an inflated nonzero mark is never lost modulo that torsion.
* The size restriction on the preliminary insertion does not by itself give a uniform bound for the previous initial construction. This is an independent input. The full rational order condition is used in the terminal argument rather than in the interpolation here. A lift at each prescribed height with a changing scalar does not give infinite divisibility on any single twist.
* Finally (1)–(2) give polarized abelian-variety twists, with the indicated mark on their common kernel. They do not construct curves realizing these twists or a geometric implication from a point Kummer on the changed twist to a point of $X$. Formula (54) in `conductor_three.md` §20 is proved there for the original pencil. Any extension of that implication must be supplied separately.

## 5. A single cyclic norm in the geometric obstruction

This is a separate partial calculation for `hecke-point.md` (3). It uses $h=(U-1)/2=\sigma^2$ and the orientation $t=hs$ **of that note**, with a new meaning of $L/k$ as the cyclic cubic twist extension of a field $k$ already containing $\mu_3$. Write functions additively with coefficients in $\mathbf Z_{(3)}$ and write all Milnor symbols modulo three over the geometric function fields. All the operations here act on the degree-zero anti part by actual correspondences on functions, as in that note. The result is a further reduction of (3), not its vanishing.

First write $x=s-s^2,\ N_s=1+s+s^2$ and put
\[
                          K=(U-x)m .
\]
The relations of `hecke-point.md` imply
\[
        xK=0,\qquad U K=-N_s m,\qquad
                       \operatorname{div} K=h^2 N_s P .              \tag{5}
\]
Indeed $2N_t=x(U-x)$ and $(U+x)(U-x)=-N_s$. Since $xK=0$ gives $sK=K$, this gives the first two assertions. Direct multiplication gives $(U-x)(hs-1)=h^2N_s$ for the last assertion. In particular $K$ is $k$-defined. Also $U N_s m=3K$, hence
\[
                       (t-t^2)m=(x+U)m\pmod3
\]
by $2(t-t^2)=-x+U(N_s-1)$.

Over $k(Y)$ fix the nonzero three-torsion label $T$. Restriction of symbols from $k(S)$ to $k(Y)$ costs degree eight. It suffices to give a primitive after this restriction since corestriction back multiplies by eight, a unit. Write $F$ for the full geometric label splitting extension over $L(Y)$, i.e. the further cyclic cubic extension adjoining a partner $B$ with $e(T,B)=\zeta$. It is a field by the geometric $\operatorname{SL}_2$ monodromy. Extend $s$ by leaving the labels fixed. Let $c$ be the automorphism $B\mapsto B-T$ over $L(Y)$, commuting with $s$. Set $y=c-c^2,\ N_c=1+c+c^2$. Use the same symbols $s,c$ on the geometric function fields, choosing the action on constants for $s$ lifting the prescribed generator. All expressions involving $s^3=1$ below are on $L$-defined inputs.

For an anti-function $m$ put $a=m(T), b=m(B)$. These determine all its entries over the fixed label. Direct evaluation gives the matrix
\[
                        U(a,b)=(N_c b,-a+y b).
\]
At $B$ the partners are $-T,B-T,-B-T$, which fixes the sign in the formula. Write $z=K(T)$ and $d=K(B)$. We have
\[
 z=N_c b-xa,\qquad d=-a+(y-x)b,\qquad
                    N_s b=z-y d .
\]
In particular $N_s N_c b=3z$. Put $g=cs$. There is an **exact** common norm
\[
                            N_g b=z,\qquad N_g=1+g+g^2.              \tag{6}
\]
Indeed $2N_g=3-N_c-N_s+N_cN_s+yx$. Applied to $b$ this gives $3b-N_c b+2z+y d+yx b=2z$, using $y a=0$ and $y^2=N_c-3$.

Denote by $\operatorname{Cor}_c$ the norm on symbols from the full label field to the fixed-label field. Pass to $G_L$-invariant geometric symbol classes modulo $(s-1)$ on those invariant classes. Every symbol used here is on $L$-defined functions and every use of the adjoint of $s$ below differs by an explicit $(s-1)$ of such an invariant. Then one has
\[
 \operatorname{res}_{Y/S}[m,tm]
         \equiv 2\bigl(\{a,z\}+\operatorname{Cor}_c\{b,g b\}\bigr).   \tag{7}
\]
For the verification, over the fixed label the pairing of two anti-functions is twice the sum of the symbol of their $T$ entries and the norm of the symbol of their $B$ entries, by splitting the label set into the two singletons and the two triples. Since $N_tm=0$, $2[m,tm]=[m,(t-t^2)m]$. Apply (5) and the projection formula to get
\[
 \operatorname{res}_{Y/S}[m,tm]
   =\{a,xa\}+2\{a,N_c b\}
               +\operatorname{Cor}_c\{b,(x+y)b\}
   =2\{a,z\}+\operatorname{Cor}_c\{b,(x+y)b\}.
\]
One has $g-g^2=(x+y)-y^2x-x^2y\bmod 3$. The two last terms agree on $b$ since $xy(y-x)b=xy(a+d)=0$. Their common contraction is zero modulo $(s-1)$, since
\[
       \operatorname{Cor}_c\{b,y^2 x b\}
       =\{N_cb,x N_c b\}=\{N_c b,N_s a\}
       \equiv\{N_s N_c b,a\}=0 .
\]
Finally $\operatorname{Cor}_c\{b,g^2 b\}\equiv-\operatorname{Cor}_c\{b,g b\}$ by moving $g$ across the pairing. This proves (7).

One can now choose a convenient preimage $b$ in the cyclic norm equation (6). Precisely, the joint change
\[
                 b\longmapsto b+(g-1)r,\qquad
                 a\longmapsto a-s^2 N_c r                            \tag{8}
\]
keeps $z=N_cb-xa$ fixed and leaves (7) unchanged in the indicated quotient. Here $r$ is an $L$-defined function on the full cover. In fact $-xs^2=s-1$. The change of the first symbol inside the parentheses is $-\operatorname{Cor}_c\{r,z\}$ modulo $(s-1)$. In the second symbol the two cross terms sum to
\[
 \operatorname{Cor}_c\{r,(1-2g+g^2)b\}=\operatorname{Cor}_c\{r,z\}
\]
modulo the same subgroup by the adjoint rule. Its quadratic term vanishes by $N_g(g-1)=0$, using alternation and the skew part $g-g^2$ of $g$ on both changed slots. This proves the assertion. Hilbert 90 followed by localization at three allows precisely this replacement by any other preimage under $N_g$ over the same fields, provided $a$ is corrected as in (8).

In particular, a sufficient condition for (3) is that (8) can put both entries in vertical functions, or that $z$ is a cube and the remaining constant-norm part of the second symbol can be removed by (8). For the cube condition over the fixed base field $k(Y)$ itself this last removal is automatic: if $z=3v$ with $v\in k(Y)^\times\otimes\mathbf Z_{(3)}$, use $b'=v$ since $N_g v=3v$, and both terms of (7) then vanish. The condition that $z$ be a cube **over geometric constants** alone is weaker and does not justify the same correction. In general the norm equation and the divisor identity in (5) do not here establish (3).


---

*Original lines 9129–9247*

## 142. Adding an H group at the full depth N

Here is an independent arithmetic operation for $I=X^N,F=H$. Use the earlier prescription of §§138–139, with no change of y allowed at the end of this operation unless explicitly noted. Retain the X-only shallow place. There is one primitive X-orientation under consideration and a rank-one ordinary X line with $Y=H=1$ for that orientation. Work first **after** the earlier first cut, without the depth-N places. Suppose the horizontal oriented line supplies an actual long horizontal cocycle
$$
       \mathbf m=m+t m_1+\cdots+t^{L-1}m_{L-1},
       \qquad 3\le L\le N-1,
       \qquad G_K\text{ acting by }\rho X^x .                  \tag{A211}
$$
The required local comparisons are those of §139.1 through these digits. The letter m here includes a possible normalization by the scalar row. This condition on the available length matters: where the earlier depth is D and the old Frobenius matrix is 1 only modulo $\lambda$, a primitive comparison using division by inertia can cost D digits. Take old Frobenius the identity through $\lambda^2$ at such earlier positions, or otherwise verify the length used. At shallow unit inertia with old linear image trivial modulo $\lambda$, one may use length $N-1$.

The operation inserts further balanced groups of H places with x exponent $\pm N$ (or any balanced unit multiples of N), h unramified and $h(F)=1$, and old matrix the identity through $\lambda^2$ or higher chosen precision. All the coefficients of (A211) will be locally zero there. One may install independent opposite inertia readings on $w,w'$ at these positions. Under the same strict margins and earlier first-space tests one may cut back to the same signed dimensions and preserve the primaries of the fixed surviving rows. In particular the new w and $w'$ need not be the unchanged old classes. The distinction is essential.

### 142.1. A reference with full control of the earlier jets

Choose the H reference of §138.2 with $x=0,h=1$, all the old mobile readings zero. It can be normalized also on the central reading by a Q inertia, zero on (A211) by unramifiedness. Take a pure horizontal inertia $\tau$ with x reading one. On the group with x and old residual action trivial the reading of (A211) is additive.

For an isolated translation $g$ of m on that group with h trivial we have
$$
               \mathbf m([\tau,g])=t\,\mathbf m(g).
$$
The word on the left is trivial on the deck, old residual and old Tate images, the cyclotomic tower and all ordinary untwisted first classes. For the old Tate assertion it suffices that $\tau$ be good inertia. The conjugates by powers of $\tau$ multiply the right side by the corresponding powers of X. Taking the isolated m translations spanning M and using Nakayama therefore gives every value in $tM[t]/t^L$. Use these corrections to make (A211) identically zero on the reference. One may use signed translates of (A211), or take an eigenrepresentative using the parameter involution $X\mapsto X^{-1}$, since the first class has a specified sign. For a single lift with prescribed first sign averaging preserves that coefficient.

Use matched H positions with this reference as in §138.2. In the regular field include x through order at least three, so that the projected regular differences added to $w,w'$ lift also to the two-digit horizontal system. Indeed $x=0$ on the references. The projection is now to $M\otimes k[t]/t^2$ with the horizontal action, using the desired inertia in the constant term. Transport by c with the action $X\mapsto X^{-1}$. The differences are locally coboundaries in this module at earlier positions and have zero Frobenius at the new ones. Thus their first terms lie in the horizontal primary radical of the enlarged problem before the last cut. The addition does not change any primary pairing between the continued rows. This is stronger than merely exhibiting the new first residues. Include the scalar projection of the same differences and add N times that projection to x. Then x modulo N and y stay unchanged and the required local deck data hold. The support on the new H positions preserves (A211), since $X^N=1$ in the indicated truncated system.

### 142.2. A last cut preserving all L digits

Use the regular method of [arithmetic_actuator §29](../crosschecks/arithmetic_actuator.md), with the following changes. In the finite recorded field include the old residual and cyclotomic data, the old matrix to precision $\lambda^2$, the deck, the **new** retained first classes and (A211). Do not also impose splitting on the unmodified old w and $w'$ separately.

The positive-length translations of (A211) on this field are killed by every degree-one residual cocycle through the field: the words in §142.1 are commutators of two letters with trivial residual action, and their conjugates generate that positive-length group. This applies to every subquotient of the signed residual module and its Cartier dual. The resulting inflation bounds in §29.2 there are consequently uniform in L. The remaining recorded field beyond the fixed old data has only the bounded list of untwisted first classes and the abelian and central coordinates. Alternatively the new translation subgroup is generated normally by at most $\dim M$ elements with their x conjugates.

Let $\Gamma$ denote the kernel of this field. Replace the references $\tau,\tau g_j$ in §29.2 there by $\tau^N,\tau^N g_j$ with $g_j\in\Gamma$, for detecting every one of the same unrestricted spaces modulo the kernel of restriction. On these references (A211) is zero since
$$
                      [N]_X=t^{N-1}=0\bmod t^L.
$$
They have x reading N, h and y zero, old matrix one through $\lambda^2$ and untwisted retained readings zero. Use the ordinary raw matrices of (76),(77) there on the unit-weight scalar source A and the same signed residual modules. Add **N times** A to x, leaving h and y unchanged. Since $A(F)=-1$ before normalization, all fresh positions now have normalized deck Frobenius one and inertia $X^{N e_i}$ with $e_i$ a unit. The earlier list is split on A. This is why the old matrix precision at the new places was recorded. The new horizontal inertia displacement has primitive valuation N; dividing an old Frobenius displacement of valuation at least $2N$ by it still gives purity through the prescribed L digits.

The residual equations (77) and their random estimate are unchanged: these use the raw matrices, not the subsequent scalar multiplier N. In the constant case the common value is now zero, since an untwisted class reads zero at $\tau^N$ by additivity on the residual kernel. Hence no new residual correction remains, and the invisible classes are exactly the old admissible classes vanishing on $\Gamma$. The two-sign cut and the preservation of the surviving classes follow as before. The horizontal first character itself does not change in this version.

Here is a check on the invisible group when the earlier first space was already cut out exactly. On the recorded group the only new inertia data at the depth-N H positions, after deleting the positive translation group just discussed, are the new mobile readings and the high horizontal coordinate. The latter part is contributed by a power of the independent horizontal blank. Its N-th power has zero reading on every untwisted residual class. The h and central inertia readings are zero there. The old Tate and cyclotomic data are unramified. The isolated old translation words for each continued mobile may be taken with the other recorded data zero in this quotient. Indeed the positive terms of (A211) can be removed by §142.1. The residual restriction to each such translation module is a scalar on that module: this is the ordinary radial argument on the isolated contacts, since the local classes on the old contacts have not changed. More explicitly, the contact differences with trivial old linear image detect the separate mobile directions in each of the tested root lines. The output of an admissible first class on each such difference is in the same line. The old line-preserver test then gives a scalar, and the opposite-sign component is zero. This uses precisely the isolated differences and line test assumed for the original first cut. No assertion about the full commutant of the old residual group is needed.

Subtract the resulting multiples of the continued mobiles. The difference has zero inertia at all new H places, hence belongs to the earlier first space. Its readings are zero on the same isolated translation words, so the earlier mobile coefficients vanish. This proves the required invisible-group assertion, including when some of the new H inertia arrays are dependent. If a scalar or cyclic row was present earlier, the calculation leaves exactly the earlier nonmobile part, which is checked separately on the new places. In particular recording the old matrix to the second digit does not introduce a hidden new class. If there are no changes to the old mobiles and one imposes **unramified** at the new H places in the comparison, there is no need for §142.2: the old first group is literally unchanged.

### 142.3. What is transferred to a new horizontal line

Suppose the final comparison has
$$
                     \operatorname{rad} C_x=\langle xT_0,m\rangle.
$$
At the new H places require either the pure condition just constructed, or unramified with both (A211) and the scalar lift strict there. If a new actual horizontal line supplies a cocycle to the same length L, then all its coefficients through degree $L-2$ vanish locally at these H places. Indeed the scalar row has the lift $[x]_X T_0$ with $[a]_X=(X^a-1)/(X-1)$, strict at the H places since $x(F)=0$ and $t^{N-1}=0$ at the given precision. The first term of a cocycle with at least two digits belongs to the radical. Subtract the corresponding multiples of this lift and (A211), correct by a coboundary and divide by t. The local requirements divide too. At old split places they are coefficientwise, on pure places Frobenius is zero modulo the fixed old Frobenius difference since $x(F)=0$, and unramified means zero on inertia where inertia acts trivially on the coefficient module. The latter includes the depth-N positions in the truncated system. Iterate to the penultimate digit. The argument does not assert vanishing of the last digit.

With the usual single-line comparison $P=\lambda b/t$, the j-th H inertia digit after lower subtractions reads the leading term of $(X^{N e}-1)t^{-j-1} b$ in the residual local reduction, with $e$ a unit. At the depth-N position the local reduction kills $t^N$ on this line, since $X^N$ acts by the scalar primitive cube root. Thus for $0\le j\le L-2$ the same triangular comparison gives
$$
              r_{H'}(t^i b)=0\qquad (i\ge N-L+1).             \tag{A212}
$$
This implication uses a single-line comparison with the indicated formula for its inertia digits. The jet calculation itself is purely on the old Galois cochains. In particular it does not give a simultaneous choice of section on a glued lattice.

## 143. A two-digit change giving an invertible deep operator

This is for the depth-N H places of §142 **with the horizontal comparison unramified there**. It gives a uniform tuning of the indicial matrix in the single-line variant of the paired question. In particular there is no need for arbitrary control of a raw diagonal or for a large residue field. Write
$$
           R=k[t]/(t^3),\qquad X=1+t,\qquad X^*=X^{-1}.
$$
The H places in this section are distinct from the short places of depth D. At the short places use the specified pure zero Frobenius condition. At the depth-N places the residual horizontal coefficient module is locally trivial, even over R.

Assume the preceding ordinary horizontal first space is generated by $xT_0,m$, and that both generators have horizontal lifts through at least the first three digits which are strict at the depth-N positions. This is the unramified case of §142, with (A211) and the scalar lift. The sign of m does not affect the construction. More generally the argument works for any old first group all of whose elements lift strictly at the new positions to the stated length. All other comparison conditions are self-annihilating for the old duality with the horizontal involution, and divide as in §142.3. For the pure conditions at a good place this follows directly: if the commuting local inertia and Frobenius actions are $A,B$, the condition of zero Frobenius modulo $B-1$ is represented by $(i,0)$ with $i\in M_R^B$ modulo $(A-1)M_R^B$. It is isotropic and has length that of $M_R^{A,B}$, half the local length. The old sensitive places use the coefficientwise conditions. Here and below the old comparison on a ramified coefficient module is the one just specified and not an unrestricted local condition.

### 143.1. Three identical positions

In §142.1 take three equal-reference predecessor positions and their mates, with inertia weights $N(1,1,-2)$ on the first side. Use the regular field containing x modulo three but not h. Retain all the regular differences. They project to the R horizontal module, since its character factors through x modulo three. In particular for every tuple of inertia values of sum zero on each side, separately, there exists a relaxed horizontal class through three digits with precisely those inertias at the depth-N positions and zero Frobenius there. One can either project each side before imposing c, or combine the positive and negative signed projections, since two is a unit. These projections have zero earlier local classes.

The unramified group over R has zero Frobenius at these new positions. To see this, reduce any such class to k, subtract the specified lifts of a generating set, correct by a coboundary and divide by t. Repeat. This argument does not require freeness of the unramified group over R. The same observation applies to its dual. Thus global duality for relaxation gives every inertia tuple: the obstruction is evaluation against the dual unramified group, whose localizations here are zero. At fixed inertia the associated Frobenius tuple is unique by the primal assertion. Consequently the relaxed localization is a graph
$$
                   F=A(t)I,\qquad A(t)=A_0+t A_1+t^2 A_2 .
$$
The graph is self-annihilating for the local duality using the horizontal involution. In particular A kills the kernel of the two sum maps, and its image is in the tuples constant on each of the two sides. Indeed the first assertion follows from the regular differences, and the second by pairing with these differences, including their multiples by all elements of R. The coefficient pairing with horizontal involution is perfect. In the common physical frames there is no nonconstant weight here: the same normalized tame generators are used for the two readings at each place, and the X inertia weight is not part of the local invariant formula.

Write C for the tuples constant separately on the two sides and U for the tuples of sum zero separately. In characteristic three
$$
              \operatorname{im} A_i\subset C\subset U\subset
                       \ker A_j,\qquad A_j A_i=0                \tag{A213}
$$
for all the coefficients, also for any other choice of uniformizer with the same first derivative. This nilpotence is independent of the unknown self-coefficients of the original sources.

### 143.2. A scalar second-order change on each physical coordinate

Use [arithmetic_actuator §50](../crosschecks/arithmetic_actuator.md) with a scalar increment to x multiplied by N. At the fresh positions the old x readings are already multiples of N, so the scalar normalization of that lemma is on the order-three coefficient of N. On the earlier list the increment splits. On the full comparison the increment acts trivially since $X^N=1$; the central coordinate is unchanged because N is divisible by the order of Y.

Explicitly let $u_i$ be the inertia at the distinguished depth-N place i, of weight $Ne_i$. Take $\tau=u_i^{1/e_i}$ with the inverse in the tame three-part. Let $\sigma$ be the earlier good horizontal inertia with x reading one and zero h and central readings. Use
$$
            \theta=[\sigma,u_i],\qquad
            \tau\theta,\quad\tau\theta^{-1},\quad\tau .
$$
All three words have x reading N and trivial h, y, cyclotomic and old Tate images. All are products of inertias, or their conjugates, at good places split on the horizontal comparison. In particular the regular columns of §50 are available with the old protected values unramified at those places. The letter $\sigma$ itself need not split on the comparison. For every relaxed class Z their readings are respectively
$$
           Z(\tau)+t I_i,\quad Z(\tau)-t I_i,\quad Z(\tau).
$$
Indeed $u_i$ acts trivially, and $\sigma$ acts by X. The same words are zero on the strict horizontal lifts even through the full length L of §142.1. If an earlier good inertia has been used to supply $\sigma$, its old action on the Tate module is trivial. The identity on the old Tate module of all three words in fact follows already from that of $u_i$.

Apply the three balanced subtypes of §50 with scalar weights $(e,e,-2e)$ and old references as displayed. Thus the actual fresh inertia weights are N times the scalar weights, and the normalized deck Frobenius is one. The construction uses the zero raw pair-constant matrix and an invertible difference block after normalization. For the unramified comparison every previous solution persists, since its readings on the three references are zero. Conversely the fresh equations determine the correcting residues uniquely from the earlier solution: on the constants they are the weights times the three displayed readings, and the difference component is zero by its invertible block. Removing the corresponding unramified protected columns changes only Frobenius values at the depth-N places, and the change there is zero for zero initial inertia. This also verifies preservation on the relaxed side in both directions.

By (160) there the change of the graph is a common nonzero scalar times
$$
                t^*t\, I_i^\dagger I_i=-t^2 I_i^\dagger I_i,
$$
where $I_i$ here denotes coordinate projection. The common $Z(\tau)$ terms cancel by the three weights. This is the calculation on the distinguished positions. On the mates the effective scalar reverses sign because the raw Frobenius x value reverses and the inertia x value in the common tame frames does not. The change in t by the parameter involution does not affect $t^*t$. Repeat on the three distinguished positions with the same unit scalar, using the original inertia words each time. The earlier fresh positions are protected and the earlier increments split at the original positions. The resulting graph is
$$
             A(t)+a t^2 B,\qquad
             B=\operatorname{diag}(1,1,1,-1,-1,-1)\otimes 1_M,
             \qquad a\in k^\times.                            \tag{A214}
$$
The same statement holds under a common unit change of the orientation convention. In particular B preserves C and U.

### 143.3. Consequence and boundary

For the new graph, the operator
$$
     (A_2+aB)-\rho A_0\ \pm[A_1,A_0]-A_0^3
$$
is invertible for either sign and every scalar $\rho$. In fact the products of original coefficients vanish by (A213) and the remaining perturbation after factoring $aB$ has square zero. This works whether the endpoints are balanced or not on the old first group, since the new positions themselves occur in split pairs. It also works with arbitrary additional linear combinations of the original coefficients in place of $-\rho A_0$. The determinant assertion concerns only the depth-N graph. It does not imply that a nonhorizontal primitive is an unforced solution of this graph through all the old digits. In particular a short position with $I=X^D,F=H$ can introduce an inhomogeneous term when the horizontal order approaches $N-D$.
