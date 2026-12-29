> **Edited working note.** Historical research. See the [provenance](../ORIGINS.tsv), [reading guide](../../RESEARCH.md) and [current proof](../../manuscript/cubic-surfaces.pdf).

# Weaker sufficient conditions on an orbit of Weil–Châtelet classes

Root with conductor_three, 28 December 2026. This is a conditional stopping argument. It needs the high-order norm in §2, not merely the existence of point classes at nonzero twists.

## 1. The point-lattice argument

Let H=F₃^d, R=O[H], O=Z₃[σ], λ=σ²−σ, k=O/λ. Write I for the augmentation ideal of R, J for that of k[H], N for the norm. Take a free O-lattice Λ with H action. Let M=Λ/Λ^H. Assume each nontrivial character has multiplicity one on Λ over Frac O. Suppose
\[
             \iota:J\longrightarrow \Lambda/\lambda\Lambda
\]
is equivariant and w=ι(N) stays nonzero in M/λ. Then w has a lift to Λ invariant modulo 3^{d−1}.

Indeed the composite with M/λ is injective, since each nonzero ideal of k[H] contains N (this ring is the truncated polynomial ring in d variables of cube zero, with socle spanned by N). By rank it is an isomorphism. Dualizing, M* is cyclic by Nakayama, so M*≅R/(N), by the characteristic-zero support or by ranks and primitivity of N. Hence M≅I. Normalize the identification to carry the image of w to N modulo λ. The following lift calculation is also due to conductor_three.

Choose W lifting N−3^d, corrected by an old vector so its reduction is w. For every generator g take X lifting g−1, which satisfies (1+g+g²)X∈Λ^H. Then (g−1)W+3^d X is old, so equals NX after taking the norm and cancelling 3^d. But NX=3^{d−1}(1+g+g²)X, as required.

## 2. A restricted moment version with exceptions

Now drop the multiplicity requirement on all but a subspace U⊂H* of dimension b whose nonzero characters have multiplicity one. Let H₁=U^⊥. A map J^m→Λ/λ with N↦w as above, m≤2(d−b)+1, still gives a lift invariant modulo 3^{b−1}, PROVIDED the map on N_{H₁}J comes from applying N_{H₁} to lifts of its inputs or the lifted vectors are known in Λ^{H₁} modulo λ. In fact N_{H₁}J is the inflated augmentation ideal of k[H/H₁], since N_{H₁} identifies k[H/H₁] with the span of the H₁-coset sums. It lies in J^{2(d−b)+1}. Apply §1 to Λ^{H₁}. This lattice has the same old part and reduction injects in Λ/λ.

For m=1 the proviso holds without extra hypotheses by taking arbitrary lifts of ι(g−1) and applying the norm. Hence one may have E exceptional nonzero characters of arbitrary multiplicity and still lift with b=d−⌈log₃(E+1)⌉. Choose ⌈log₃(E+1)⌉ elements of H independently and uniformly. The probability any exception is trivial on them is ≤E/3^{⌈log₃(E+1)⌉}<1. Extend their span to the desired dimension. Thus E=o(3^d) suffices for unbounded lift depth along a sequence.

In the WC setting take an actual Selmer norm z∈Sel_λ(A/L) with cor z=η modulo old point Kummers. If the WC image of z over L is H-invariant then Jz is in the genuine point space, giving §1 on passage to free parts provided the strict mark condition holds. More generally for an intermediate L₀=L^{H₁} it suffices that the WC image of cor_{L/L₀} z be invariant over L₀. Invariance of the restriction of this class to L does not automatically suffice. Keeping this difference matters when using higher J^m.

## 3. Removing the norm-lift proviso with common eigenpoints

Use level_nine_points §42. On the full lattice suppose every nonzero character has a primitive eigenpoint with common reduction w and multiplicity one. Normalize those points by a functional ℓ₀ with ℓ₀(w)=1 mod λ, chosen to kill old points. Form D of all functional rows on the normalized points at nonzero characters, R' the evaluation image of R. A caveat here is that a functional on Λ need not vanish on old points, so we allow rank(Λ^H) additional generators. For the latter method, the map R→Λ* given by ℓ₀ lands in D as R'. Its mod λ rank is at least dim J^m if ι:J^m→Λ/λ has ι(N)=w. Dualize and restrict to J^m. The resulting map J^m→k[H] carries N to N up to a unit, so is injective. Thus D/R' needs ≤rank Λ−dim J^m generators. This bounds the analogous defects for all restricted evaluation rows. The counting and descent of level_nine_points §42 use only these restricted rows. Thus even m≤(1−ε)d for fixed ε>0 suffices as d→∞ and old rank bounded, by the exponential lower tail of the sum of d uniform ternary digits. Arbitrary multiplicities are allowed with total rank excess o(3^d/√d), keeping the common eigenpoints.
