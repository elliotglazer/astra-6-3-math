> **Edited working extract.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).



---

*Original lines 4217–4252*

## 69. Independent citation and three-primary audit for family-proof.md

29 December 2026. I reread the posted TeX for both OpenAI statements on the current public branch and the Alexeev–Schreieder PDF. This checks the cited propositions and the algebraic implications below. It does not certify the proofs of those preprints or the family construction. I did not run Lean or Comparator.

**Input A.** The direct reference is OpenAI, [*Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*, Theorem 1.1, definition and statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L167-L179), family 386, 19 December edition. The source label is `thm:main`. Its localization kernel is taken at all places, and it asserts finiteness of the entire group for every number field and every abelian variety over it. Its [25 December correction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/README.md#correction-december-25-2026) concerns the generator estimate in the proof of Proposition 18.3 and leaves the theorem unchanged. Geometric simplicity and a principal polarization are [reductions within that proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L306-L375). The proof imports arithmetic lattice and Dedekind zeta results. They do not appear as extra hypotheses on the variety or field in the theorem.

The reference already in family-proof.md is accurate. OpenAI, [*The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L158), family 387, 25 December edition, cites the first theorem by name-key `FullSha` at line 158 for precisely this assertion. The two citations provide the same input. The direct reference makes clear that the analytic assertions of the second paper are unnecessary. The public source blob IDs I obtained were `b0c0cd90f6a5ee366cd983c100a212f8a868ac50` and `4f3fe301e3ea1b321aff947c9361c4feff58fe99`, respectively. The [release notice](https://github.com/openai/math/blob/main/README.md#readme) describes varying verification levels. The [formalization guide](https://github.com/openai/math/blob/main/lean/docs/386.md#scope) lists general abelian-variety finiteness. A verification run is outside this audit.

**Input B.** Valery Alexeev and Stefan Schreieder, [*Two proofs of the Cassels–Swinnerton-Dyer conjecture for cubic surfaces*, arXiv:2609.15930v3](https://arxiv.org/abs/2609.15930v3), [Theorem 1.2, p. 2](https://arxiv.org/pdf/2609.15930v3#page=2), applies over an arbitrary field to a nonzero homogeneous cubic in four variables. [Theorem 6.1, p. 13](https://arxiv.org/pdf/2609.15930v3#page=13) gives exactly the closed-point formulation. Cite either, or both. Corollary 1.3 concerns unirationality of smooth surfaces. The smooth characteristic-zero case alone follows from [Theorem 5.1, p. 12](https://arxiv.org/pdf/2609.15930v3#page=12). A cycle with signed integral coefficients of degree prime to three must have at least one support degree prime to three. Alternatively combine it with a degree-three line section by Bézout to obtain a degree-one cycle. Pushing forward the degree-N incidence cycle from k multiplies its degree by \([k:F]\), a unit modulo three under the stated field choices.


### 69.1. Which three-primary groups and which pairing

With the notation of (31), assume the simultaneous scalar has given \(S_U=0\) and \(\dim_{\mathbf F_3} S_C,\dim_{\mathbf F_3} S_T\le1\). Write \(X(P)=\Sha(P/k)[3^\infty]\) for these final twists. The only finiteness required by the argument below is for \(X(J(C)),X(B),X(A)\), with \(A=B^\vee\). One can even take \(J(C)\) and \(J(Y)\) since \(\pi^*J_0\times B\to J(Y)\) is an isogeny by addition (with the first factor identified with its image), and A is isogenous to B. Isogenies give finite kernels on Sha by composition with a quasi-inverse up to multiplication and the usual finite descent for a fixed exponent. The final k remains a number field even after the auxiliary quadratic change. Input A applies directly to all these varieties.

The pairing facts are ordinary Cassels–Tate duality. See Poonen–Stoll, [*The Cassels–Tate pairing on polarized abelian varieties*, introduction](https://arxiv.org/pdf/math/9911267#page=2) and [Corollary 6, p. 1121](https://arxiv.org/pdf/math/9911267#page=13). The first gives nondegeneracy modulo maximal divisible subgroups for the dual pair. Corollary 6 gives antisymmetry for a Galois-invariant Néron–Severi class, including the restricted polarization \(\psi\). On the three-primary part antisymmetry implies alternation since no nonzero three-primary value has order dividing two. The full pairing on a principal polarization can have a two-primary issue, irrelevant here.

By the Kummer sequence \(S_U=0\) gives injectivity of \(\psi:X(B)\to X(A)\). Duality and finiteness give equal cardinalities, hence this map is bijective. Thus
\[
               E(x,y)=\langle x,\psi y\rangle_{\rm CT}
\]
is perfect alternating on \(X(B)\), even though \(\deg\psi\) can be divisible by three. It is invariant under c because \(\psi\) descends, local invariants are natural, and c permutes places. Moreover \(\lambda_B=\varphi\psi\) is skew-adjoint for E by duality and (31). For \(J(C)\) use its principal polarization and the corresponding \(\lambda\), again skew-adjoint since the rotation preserves the polarization.

On either finite three-primary group write \(\lambda\) for this endomorphism and put \(D=c\lambda\). Then
\[
 D^\dagger=-\lambda c=c\lambda=D,\qquad D^2=3,\qquad
                 \#\ker D\le 3.
\]
The last bound follows from the Kummer sequences for C and for \(\varphi\), using bijectivity of \(\psi\) on X in the latter case. Because D is nilpotent and its kernel and cokernel have the same size, the additive group is generated under D by one element x. Indeed lift a generator of the cokernel and substitute \(X=\mathbf Z x+DX\) repeatedly. But then for all \(i,j\ge0\)
\[
 E(D^ix,D^jx)=E(x,D^{i+j}x)=E(D^jx,D^ix)=0,
\]
where the last equality uses antisymmetry and odd primary order. Perfection forces both groups to vanish. In particular the argument never requires a perfect restriction to a first isogeny kernel.

The Selmer marks now give a rational degree-one class on C and the indicated norm-p class on Y. To obtain genuine divisors, the obstruction in \(\operatorname{Br}(k)\) vanishes at each place because the curve has a point there, so it is zero by Brauer–Hasse–Noether. This step uses local solubility on each final twist. Finiteness alone would not trivialize an arbitrary locally soluble torsor.
