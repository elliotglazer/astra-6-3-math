import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Motions of order three with prescribed distances. Any table on the vertices
of a simplex is, up to a positive scaling and a constant, the table of distances
from the simplex to its image under an isometry of order three. -/

open Module Set
open scoped Matrix RealInnerProductSpace

namespace Samples.Isometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A positive semidefinite matrix is a matrix of inner products. -/
theorem exists_vectors {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    ∃ (m : ℕ) (v : κ → EuclideanSpace ℝ (Fin m)), ∀ x y, ⟪v x, v y⟫ = M x y := by
  obtain ⟨m, B, hB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hM
  refine ⟨m, fun x => WithLp.toLp 2 fun i => B i x, fun x y => ?_⟩
  rw [hB, Matrix.sum_apply]
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

section
variable [FiniteDimensional ℝ V]

/-- Families with the same inner products are related by a linear isometry. -/
theorem exists_linear {ι : Type*} (a b : ι → V) (h : ∀ i j, ⟪a i, a j⟫ = ⟪b i, b j⟫) :
    ∃ L : V ≃ₗᵢ[ℝ] V, ∀ i, L (a i) = b i := by
  let A := Finsupp.linearCombination ℝ a
  let B := Finsupp.linearCombination ℝ b
  have nrm : ∀ c, ‖B c‖ = ‖A c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hg' : ∀ s, A (g s) = s := fun s => congrArg Subtype.val (LinearMap.congr_fun hg s)
  let L0 : LinearMap.range A →ₗᵢ[ℝ] V := ⟨B ∘ₗ g, fun s => by
    show ‖B (g s)‖ = ‖s‖
    rw [nrm, hg']; rfl⟩
  have hL : ∀ c, L0 ⟨A c, c, rfl⟩ = B c := fun c => by
    show B (g ⟨A c, c, rfl⟩) = B c
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, nrm, map_sub, hg', sub_self, norm_zero]
  refine ⟨L0.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have e := L0.extend_apply ⟨A (Finsupp.single i 1), _, rfl⟩
  rw [hL] at e
  simpa [A, B] using e

/-- A symmetry of the inner products of a family, of order three, is induced by
a linear isometry of order three. It fixes the vectors orthogonal to the family. -/
theorem exists_order_three {ι : Type*} (q : ι → V) (σ : ι → ι) (σ3 : ∀ i, σ (σ (σ i)) = i)
    (h : ∀ i j, ⟪q (σ i), q (σ j)⟫ = ⟪q i, q j⟫) :
    ∃ L : V ≃ₗᵢ[ℝ] V, (∀ i, L (q i) = q (σ i)) ∧ ∀ v, L (L (L v)) = v := by
  let S := Submodule.span ℝ (range q)
  have o : ∀ i (v : Sᗮ), ⟪q i, (v : V)⟫ = 0 := fun i v =>
    v.2 _ (Submodule.subset_span ⟨i, rfl⟩)
  have o' : ∀ i (v : Sᗮ), ⟪(v : V), q i⟫ = 0 := fun i v => by rw [real_inner_comm]; exact o i v
  obtain ⟨L, hL⟩ := exists_linear (Sum.elim q ((↑) : Sᗮ → V)) (Sum.elim (q ∘ σ) (↑)) (by
    rintro (i | v) (j | w)
    · exact (h i j).symm
    · simp [o]
    · simp [o']
    · rfl)
  have l1 : ∀ i, L (q i) = q (σ i) := fun i => hL (.inl i)
  have l2 : ∀ v ∈ Sᗮ, L v = v := fun v hv => hL (.inr ⟨v, hv⟩)
  refine ⟨L, l1, fun v => ?_⟩
  have on : ∀ s ∈ S, L (L (L s)) = s := fun s hs => by
    induction hs using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [l1, l1, l1, σ3]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  obtain ⟨s, hs, t, ht, rfl⟩ := S.exists_add_mem_mem_orthogonal v
  rw [map_add, map_add, map_add, on s hs, l2 t ht, l2 t ht, l2 t ht]

/-- A space embeds isometrically in any space of at least its dimension. -/
theorem exists_embedding {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : finrank ℝ W ≤ finrank ℝ V) : Nonempty (W →ₗᵢ[ℝ] V) := by
  let b := stdOrthonormalBasis ℝ W
  let c := stdOrthonormalBasis ℝ V
  let f : W →ₗ[ℝ] V := b.toBasis.constr ℝ fun i => c (Fin.castLE h i)
  refine ⟨f.isometryOfOrthonormal (v := b.toBasis) (by simp) ?_⟩
  have : f ∘ b.toBasis = c ∘ Fin.castLE h := funext fun i => b.toBasis.constr_basis ℝ _ i
  rw [this]
  exact c.orthonormal.comp _ (Fin.castLE_injective h)

/-- A linearly independent family has a vector with prescribed inner products. -/
theorem exists_inner {ι : Type*} {u : ι → V} (h : LinearIndependent ℝ u) (r : ι → ℝ) :
    ∃ k, ∀ i, ⟪u i, k⟫ = r i := by
  obtain ⟨g, hg⟩ := ((Basis.span h).constr ℝ r).exists_extend
  refine ⟨(InnerProductSpace.toDual ℝ V).symm (LinearMap.toContinuousLinearMap g), fun i => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have e := LinearMap.congr_fun hg (Basis.span h i)
  rw [Basis.constr_basis] at e
  simpa [Basis.span_apply] using e

end

/-- Positive definite matrices stay so under small symmetric changes. -/
theorem posDef_add {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {w : κ → W} (hw : LinearIndependent ℝ w) :
    ∃ η > 0, ∀ H : Matrix κ κ ℝ, H.IsHermitian → (∀ i j, |H i j| ≤ η) →
      (Matrix.of (fun i j => ⟪w i, w j⟫) + H).PosSemidef := by
  classical
  let f : EuclideanSpace ℝ κ →ₗ[ℝ] W :=
    (Fintype.linearCombination ℝ w) ∘ₗ (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap
  have fv : ∀ x, f x = ∑ i, x i • w i := fun x => rfl
  have kf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx => by
    ext i; exact Fintype.linearIndependent_iff.1 hw x hx i
  obtain ⟨K, K0, hK⟩ := f.exists_antilipschitzWith kf
  have K0 : (0:ℝ) < K := K0
  let N : ℝ := Fintype.card κ + 1
  have N0 : 0 < N := by positivity
  refine ⟨1 / (K ^ 2 * N), by positivity, fun H hH small => ?_⟩
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (.add ?_ hH) fun x => ?_
  · exact Matrix.IsHermitian.ext fun i j => by simp [real_inner_comm]
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 x
  have b1 : ‖y‖ ≤ K * ‖f y‖ := by
    simpa using hK.le_mul_dist y 0
  have b2 : ‖y‖ ^ 2 = ∑ i, x i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  have e1 : x ⬝ᵥ (Matrix.of (fun i j => ⟪w i, w j⟫) *ᵥ x) = ‖f y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, fv]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show x i * (⟪w i, w j⟫ * x j) = x i * (x j * ⟪w j, w i⟫)
    rw [real_inner_comm (w j)]; ring
  have e2 : |x ⬝ᵥ (H *ᵥ x)| ≤ 1 / (K ^ 2 * N) * (N * ∑ i, x i ^ 2) := by
    calc |x ⬝ᵥ (H *ᵥ x)| = |∑ i, ∑ j, x i * (H i j * x j)| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, 1 / (K ^ 2 * N) * ((x i ^ 2 + x j ^ 2) / 2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
          rw [abs_mul, abs_mul]
          have : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
            nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
          calc |x i| * (|H i j| * |x j|) = |H i j| * (|x i| * |x j|) := by ring
            _ ≤ _ := mul_le_mul (small i j) this (by positivity) (by positivity)
      _ = 1 / (K ^ 2 * N) * (Fintype.card κ * ∑ i, x i ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp [N]) ?_) (by positivity)
          exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have e3 : 1 / (K ^ 2 * N) * (N * ∑ i, x i ^ 2) ≤ ‖f y‖ ^ 2 := by
    rw [← b2]
    have : ‖y‖ ^ 2 ≤ K ^ 2 * ‖f y‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) b1 2
    calc 1 / (K ^ 2 * N) * (N * ‖y‖ ^ 2) = ‖y‖ ^ 2 / K ^ 2 := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [Matrix.add_mulVec, dotProduct_add, star_trivial, e1]
  have := (abs_le.1 e2).1
  linarith

/-- **Tables are realized by motions.** Let `u` be the vertices of a simplex with
`u o = 0`, in a space of dimension at least `3 n - 1` for `n` vertices. Any
table is, up to scaling and a constant, the table of distances from the simplex
to its image under an isometry of order three. -/
theorem exists_motion [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι] (o : ι)
    (u : ι → V) (u0 : u o = 0) (ind : LinearIndependent ℝ fun x : {x // x ≠ o} => u x)
    (dim : 3 * Fintype.card ι ≤ finrank ℝ V + 1) (A : ι → ι → ℝ) :
    ∃ (T : V ≃ᵢ V) (R ε : ℝ), 0 < ε ∧ (∀ v, T (T (T v)) = v) ∧
      ∀ x y, ‖u x - T (u y)‖ = R + ε * A x y ∧ 0 < R + ε * A x y := by
  -- a vector at which all vertices have the same norm
  obtain ⟨k, hk'⟩ := exists_inner ind fun x => ‖u x‖ ^ 2
  have hk : ∀ x, ⟪u x, k⟫ = ‖u x‖ ^ 2 := fun x => by
    by_cases h : x = o
    · simp [h, u0]
    · exact hk' ⟨x, h⟩
  let c : ℝ := ‖k‖ ^ 2 / 4 + 1
  let z (x : ι) : WithLp 2 (V × ℝ) := WithLp.toLp 2 (u x - (1/2 : ℝ) • k, 1)
  have zz : ∀ x, ⟪z x, z x⟫ = c := fun x => by
    have := hk x
    simp only [z, c, WithLp.prod_inner_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (u x) k, this]
    simp only [norm_smul, mul_pow]; norm_num; ring
  have zd : ∀ x y, ‖z x - z y‖ = ‖u x - u y‖ := fun x y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp [z]
  -- three orthogonal copies
  let w (i : Fin 3 × ι) : PiLp 2 fun _ : Fin 3 => WithLp 2 (V × ℝ) :=
    WithLp.toLp 2 fun t => if t = i.1 then z i.2 else 0
  have ww : ∀ i j, ⟪w i, w j⟫ = if i.1 = j.1 then ⟪z i.2, z j.2⟫ else 0 := fun i j => by
    rw [PiLp.inner_apply, Finset.sum_eq_single i.1]
    · by_cases h : i.1 = j.1 <;> simp [w, h]
    · intro t _ h; simp [w, h]
    · simp
  have wind : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have row : ∀ r, ∑ x, g (r, x) • z x = 0 := fun r => by
      have := congrArg (fun v : PiLp 2 fun _ : Fin 3 => WithLp 2 (V × ℝ) => v r) hg
      simpa [w, Fintype.sum_prod_type, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))] using this
    have s0 : ∀ r, ∑ x, g (r, x) = 0 := fun r => by
      have := congrArg (fun v => (WithLp.ofLp v).2) (row r)
      simpa [z, Prod.snd_sum] using this
    have s1 : ∀ r, ∑ x, g (r, x) • u x = 0 := fun r => by
      have := congrArg (fun v => (WithLp.ofLp v).1) (row r)
      simpa [z, Prod.fst_sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, s0 r] using this
    have pos : ∀ r x, x ≠ o → g (r, x) = 0 := fun r x hx => by
      refine Fintype.linearIndependent_iff.1 ind (fun x => g (r, x)) ?_ ⟨x, hx⟩
      have h := s1 r
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), u0, smul_zero, add_zero] at h
      rw [← h]
      exact (Finset.sum_subtype (Finset.univ.erase o) (by simp) fun x => g (r, x) • u x).symm
    rintro ⟨r, x⟩
    by_cases h : x = o
    · subst h
      have := s0 r
      rwa [Finset.sum_eq_single x (fun y _ hy => pos r y hy) (by simp)] at this
    · exact pos r x h
  obtain ⟨η, η0, hη⟩ := posDef_add wind
  have c0 : 0 < c := by positivity
  let R := √(2 * c)
  have R0 : 0 < R := by positivity
  have R2 : R ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  let a : ℝ := 1 + ∑ x, ∑ y, |A x y|
  have hA : ∀ x y, |A x y| ≤ a := fun x y => by
    have h1 := Finset.single_le_sum (f := fun y => |A x y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)
    have h2 := Finset.single_le_sum (f := fun x => ∑ y, |A x y|)
      (fun x _ => Finset.sum_nonneg fun y _ => abs_nonneg _) (Finset.mem_univ x)
    simp only [a]; linarith
  have a0 : 0 < a := by positivity
  let e := min (R / 2) (η / (2 * R))
  have e0 : 0 < e := lt_min (by positivity) (by positivity)
  have e3 : e ≤ R / 2 := min_le_left _ _
  have e1 : e ≤ R := by linarith
  have e2 : 2 * R * e ≤ η := by
    have : e ≤ η / (2 * R) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let ε := e / a
  have ε0 : 0 < ε := by positivity
  have εA : ∀ x y, |ε * A x y| ≤ e := fun x y => by
    rw [abs_mul, abs_of_pos ε0]
    calc ε * |A x y| ≤ ε * a := mul_le_mul_of_nonneg_left (hA x y) ε0.le
      _ = e := by simp only [ε]; field_simp
  let δ (x y : ι) : ℝ := R * (ε * A x y) + (ε * A x y) ^ 2 / 2
  have hδ : ∀ x y, |δ x y| ≤ η := fun x y => by
    have h := εA x y
    have h2 : (ε * A x y) ^ 2 ≤ e * e := by
      rw [← sq_abs, sq]; exact mul_le_mul h h (abs_nonneg _) e0.le
    have h3 : |R * (ε * A x y)| ≤ R * e := by
      rw [abs_mul, abs_of_pos R0]; exact mul_le_mul_of_nonneg_left h R0.le
    have h4 : e * e ≤ R * e := mul_le_mul_of_nonneg_right e1 e0.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (ε * A x y) ^ 2 / 2)]
    nlinarith [mul_pos R0 e0]
  -- change the products between different copies
  let H : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ := fun i j =>
    if i.1 = j.1 then 0 else if j.1 = i.1 + 1 then -δ i.2 j.2 else -δ j.2 i.2
  have three : ∀ r s : Fin 3, r ≠ s → (s = r + 1 ↔ ¬r = s + 1) := by decide
  obtain ⟨m, W, hW⟩ := exists_vectors (hη H (Matrix.IsHermitian.ext fun i j => by
      simp only [H, star_trivial]
      by_cases h : i.1 = j.1
      · simp [h]
      · have := three _ _ h
        by_cases k : j.1 = i.1 + 1
        · have n := this.1 k; simp only [h, Ne.symm h, n, ite_false]; rw [ite_eq_left k]
        · have n := not_not.1 fun h => k (this.2 h); simp only [h, Ne.symm h, k, ite_false]; rw [ite_eq_left n])
    (fun i j => by
      simp only [H]; split_ifs
      · simpa using η0.le
      · rw [abs_neg]; exact hδ _ _
      · rw [abs_neg]; exact hδ _ _))
  have hW : ∀ i j, ⟪W i, W j⟫ = (if i.1 = j.1 then ⟪z i.2, z j.2⟫ else 0) + H i j := fun i j => by
    rw [hW, ← ww]; rfl
  let σ (i : Fin 3 × ι) : Fin 3 × ι := (i.1 + 1, i.2)
  have σ3 : ∀ i, σ (σ (σ i)) = i := fun ⟨r, x⟩ => by
    have : ∀ r : Fin 3, r + 1 + 1 + 1 = r := by decide
    simp [σ, this]
  have hσ : ∀ i j, ⟪W (σ i), W (σ j)⟫ = ⟪W i, W j⟫ := fun i j => by
    rw [hW, hW]; simp [σ, H]
  have diag : ∀ i, ⟪W i, W i⟫ = c := fun i => by
    rw [hW, ite_eq_left rfl, zz]; simp [H]
  have same : ∀ r x y, ‖W (r, x) - W (r, y)‖ = ‖u x - u y‖ := fun r x y => by
    rw [← zd, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sub_sq_real, @norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq, hW, H]; simp
  have cross : ∀ x y, ‖W (0, x) - W (1, y)‖ = R + ε * A x y := fun x y => by
    have p : 0 ≤ R + ε * A x y := by have := (abs_le.1 (εA x y)).1; linarith
    rw [← sq_eq_sq₀ (norm_nonneg _) p, @norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, diag, diag, hW]
    simp only [H, δ]; simp; linear_combination -R2
  -- centre the configuration, which saves one dimension
  have card : (Fintype.card (Fin 3 × ι) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Fin 3 × ι) := Fintype.card_pos_iff.2 ⟨(0, o)⟩
    positivity
  let g := (Fintype.card (Fin 3 × ι) : ℝ)⁻¹ • ∑ i, W i
  let σe : (Fin 3 × ι) ≃ (Fin 3 × ι) := ⟨σ, σ ∘ σ, σ3, σ3⟩
  have gW : ∀ i, ⟪W (σ i), g⟫ = ⟪W i, g⟫ := fun i => by
    simp only [g, real_inner_smul_right, inner_sum]
    rw [← Equiv.sum_comp σe]
    congr 1; exact Finset.sum_congr rfl fun j _ => hσ i j
  let S := vectorSpan ℝ (range W)
  have mem : ∀ i, W i - g ∈ S := fun i => by
    have : W i - g = (Fintype.card (Fin 3 × ι) : ℝ)⁻¹ • ∑ j, (W i - W j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ card, one_smul]
    rw [this]
    exact S.smul_mem _ (S.sum_mem fun j _ => vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨j, rfl⟩)
  have rank : finrank ℝ S ≤ finrank ℝ V := by
    have h1 : Fintype.card (Fin 3 × ι) = (3 * Fintype.card ι - 1) + 1 := by
      have := Fintype.card_pos_iff.2 ⟨o⟩
      simp; omega
    have := finrank_vectorSpan_range_le ℝ W h1
    show finrank ℝ (vectorSpan ℝ (range W)) ≤ _
    omega
  obtain ⟨φ⟩ := exists_embedding rank
  let q (i : Fin 3 × ι) : V := φ ⟨W i - g, mem i⟩
  have qd : ∀ i j, ‖q i - q j‖ = ‖W i - W j‖ := fun i j => by
    simp only [q, ← map_sub, φ.norm_map]
    show ‖(W i - g) - (W j - g)‖ = _
    rw [sub_sub_sub_cancel_right]
  obtain ⟨L, hL, L3⟩ := exists_order_three q σ σ3 fun i j => by
    simp only [q, φ.inner_map_map]
    show ⟪W (σ i) - g, W (σ j) - g⟫ = ⟪W i - g, W j - g⟫
    have gW' : ∀ i, ⟪g, W (σ i)⟫ = ⟪g, W i⟫ := fun i => by
      rw [real_inner_comm, gW, real_inner_comm]
    simp only [inner_sub_left, inner_sub_right, hσ, gW, gW']
  -- move the first copy to the given simplex
  obtain ⟨J0, hJ⟩ := exists_linear (fun x => q (0, x) - q (0, o)) u fun x y => by
    have n : ∀ x y, ‖q (0, x) - q (0, y)‖ = ‖u x - u y‖ := fun x y => (qd _ _).trans (same _ _ _)
    have n0 : ∀ x, ‖q (0, x) - q (0, o)‖ = ‖u x‖ := fun x => by rw [n, u0, sub_zero]
    have h1 := @norm_sub_sq_real _ _ _ (q (0, x) - q (0, o)) (q (0, y) - q (0, o))
    have h2 := @norm_sub_sq_real _ _ _ (u x) (u y)
    rw [sub_sub_sub_cancel_right, n, n0, n0] at h1
    linarith
  let J : V ≃ᵢ V := (IsometryEquiv.subRight (q (0, o))).trans J0.toIsometryEquiv
  have hJ' : ∀ x, J (q (0, x)) = u x := hJ
  refine ⟨J.symm.trans (L.toIsometryEquiv.trans J), R, ε, ε0, fun v => ?_, fun x y => ?_⟩
  · show J (L (J.symm (J (L (J.symm (J (L (J.symm v)))))))) = v
    rw [J.symm_apply_apply, J.symm_apply_apply, L3, J.apply_symm_apply]
  · refine ⟨?_, by have := (abs_le.1 (εA x y)).1; linarith⟩
    show ‖u x - J (L (J.symm (u y)))‖ = _
    rw [← hJ' x, ← hJ' y, J.symm_apply_apply, hL, ← dist_eq_norm, J.dist_eq, dist_eq_norm, qd]
    exact cross x y

end Samples.Isometry
