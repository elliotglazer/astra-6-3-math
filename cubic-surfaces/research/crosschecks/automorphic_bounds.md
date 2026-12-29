> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 2540–2566*

## 43. Independent audit of the fixed-object alternative

Unlike §§40–42, [family_geometric §72](../antecedents/family_geometric.md) uses two fixed curves with a single varying scalar. Its step 7 has a direct arithmetic explanation with no cyclic lattice threshold. This section gives checks conditional on the geometric inputs of that note, in particular its ordinary local points and norm data, (143), and (144). I have not obtained (144) from the cyclic assumptions of §40.

### 43.1. The three signed changes

Write V and T for the two permutation modules and U for the old symplectic module in that note. For a lower inert Frobenius F let $t_\pm,d_\pm$ denote dimensions of the indicated $\pm1$ eigenspaces on T,U. Frobenius on U has symplectic multiplier minus one, hence $d_+=d_-=:d$. This equality concerns geometric kernels, even in the presence of generalized eigenspaces. Indeed the two primary subspaces are paired perfectly and the two restrictions contragredient up to sign, so the Jordan multiplicities agree. Let $e_\pm$ be the ranks on the two signs in the connecting map $T^{F^2}\to U_{F^2}$.

For $\varphi$ the unramified intersection is the image in $T_{F^2}$ of the dual connecting map from $U^{F^2}$, reversing signs. Its positive dimension is $e_+$. The new tame positive dimension is $t_--e_-$ by the inversion of the tame cubic generator. Thus the plus local dimension changes by $t_--t_++e_+-e_-$. For $\psi$, the positive and negative transverse dimensions are $d-e_+$ and $d-e_-$ respectively. For V the same computation as for T sets both connecting ranks to zero.


These local dimensions have the appropriate global interpretation. On V and T the signed groups are dual under the local cup form, since their coefficient forms are symmetric and the root-of-unity character changes sign. Consequently the local increase in plus dimension gives exactly the global increase in plus-minus difference by the comparison exact sequence. On U the two signs are separately self-dual, since the alternating coefficient form takes values in the cyclotomic module equivariantly. The unramified line in a transverse rank-one quotient is therefore a maximal isotropic line in its own sign. If some old class reads nontrivially on that line, the relaxed localization image is exactly the line by reciprocity, so changing the condition decreases that sign dimension by one.

### 43.2. The required affine choices

For the second permutation take the odd degree r divisible by three and the convention of (144). In the sign-plus removal use $(1,r-1)$, $d=1$. On the even cycle put $b_i=a_i u_-$ for an alternating sign tuple $a_i$ and a vector $u_-$ in the chosen minus line of U, with zero at the fixed label. Choose the indicated semisimple Frobenius on the symplectic module, so $u_-$ survives in $U_{F^2}$. On this cycle $b_i(F^2)=2 b_i(F)$. Contraction with the alternating test gives $2(r-1)u_-\ne0$. Hence the minus connecting rank is one, the plus rank zero, and the T transverse dimensions are both zero.

In the sign-minus removal use $(1,1,r-2)$ and the invariant tuple equal to $1,-1,0$ respectively on the three cycles. It has zero sum and represents a nonzero class. Prescribe opposite $u_+$ values at the second fixed point and any entry of the last cycle, the other values zero. Its contraction with the tuple after squaring F is $-2u_+\ne0$. Thus only the plus connecting rank is one. In both cases the first fixed label has zero translation, so its base difference from p is divisible by three locally as required. The first branch permutation $(1,D_0-1)$ has zero fixed module also after squaring F.


The no-additive-quotient check used to arrange principal ray powers is stable on adjoining the current Selmer fields. Over the kernel of (144), a proper simultaneous image on independent unmarked classes would have a simple quotient detecting an inflation relation. Indeed the target is an external direct sum of simple modules, hence semisimple as a module even though the group order is divisible by three. In (144) itself the only possible map from the translation part to U would yield a permutation invariant in $k^r/k\mathbf 1$ over the residual field k. A transposition fixes an untouched coordinate, so its displacement cannot be a nonzero constant, and there is no such invariant. Maps to V and T are excluded by the central minus in the symplectic group. The remaining first homomorphisms on (144) are just those of the two symmetric factors, namely the marks by the augmentation calculation of §46.5. The new translation groups have zero coinvariants because their simple constituents are nontrivial. There is no abelian quotient of order three from the symmetric or symplectic factors or the quadratic enlargement. Hence the ray compatibility argument of §63.1 is valid under its stated field-image assumptions.

### 43.3. Scope

These checks support the three-group comparison under the proposed geometric hypotheses. In particular it avoids any inference that sufficiency on a sequence of horizontal character projections would imply integral saturation. The geometry has to produce the full image, the signed parities and the bounded arithmetic lift of the pointed abelian cover. The calculations in this section are independent of those last inputs and do not certify them.
