import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Isometry
import MotionExistence

/-! The rule with one motion in Euclidean space: a simplex in dimension `3 N + 2`,
shortest broken paths under isometries of order three, and an orthogonal
projection in clause (b). It implies the rule with squares. -/

open Classical Module
open scoped RealInnerProductSpace

namespace Samples.Motions

/-- Isometries of order three. -/
def OrderThree {V : Type*} [PseudoEMetricSpace V] (T : V ≃ᵢ V) : Prop :=
  (∃ v, T v ≠ v) ∧ ∀ v, T (T (T v)) = v

theorem bit_cast (p : Prop) [Decidable p] : ((bit p : ℤ) : ℝ) = if p then 1 else 0 := by
  by_cases h : p
  · rw [bit_true h, ite_eq_left h]; simp
  · rw [bit_false h, ite_eq_right h]; simp

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}

/-- The vertices of the simplex: `u 0 = 0`, and the rows give the Gram matrix of
the others. -/
structure IsSimplex (C : Choice d) (u : ℕ → V) : Prop where
  zero : u 0 = 0
  inner : ∀ x y, x ≤ 2 * C.n d → y ≤ 2 * C.n d → ⟪u x, u y⟫ = (C.gram x y : ℝ)

/-- An affine relation among the points `v t` for `t ∈ Y`. -/
def AffineRelation (v : ℕ → V) (Y : Finset ℕ) (μ : ℕ → ℝ) : Prop :=
  ∑ t ∈ Y, μ t = 0 ∧ ∑ t ∈ Y, μ t • v t = 0

/-- The affine relations are the multiples of one with three positive and three
negative entries. For distinct vertices of a polytope this says that it is an
iterated pyramid over the cyclic four-polytope with six vertices. -/
def SixPoints (v : ℕ → V) (Y : Finset ℕ) : Prop :=
  ∃ ν, AffineRelation v Y ν ∧ (Y.filter fun t => 0 < ν t).card = 3 ∧
    (Y.filter fun t => ν t < 0).card = 3 ∧
    ∀ μ, AffineRelation v Y μ → ∃ c, ∀ t ∈ Y, μ t = c * ν t

end

variable {d : ℕ} (C : Choice d)

/-- The space of the simplex, of dimension `3 N + 2` for `N = 2 n_d`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin (3 * (2 * C.n d) + 2))

/-- Points attached to pairs of labels at each sample. -/
abbrev Points (m : ℕ → ℕ) : Type := ∀ i, ℕ → ℕ → EuclideanSpace ℝ (Fin (m i))

variable {C} in
/-- A table is visible if it is an affine function of the points. -/
def Visible {m} (p : Points m) (i : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin (m i)) →ᵃ[ℝ] ℝ, ∀ x y, C.D0 i x → C.D0 i y → A x y = f (p i x y)

/-- The positive labels in sample `j` where `A · a` is greatest. -/
def Face (j : ℕ) (A : ℕ → ℕ → ℝ) (a x : ℕ) : Prop :=
  C.D j x ∧ ∀ z, C.D j z → A z a ≤ A x a

/-- The labels of sample `i + 2 + s` up to the greatest label of sample `i`. -/
def Below (i s : ℕ) : Set ℕ := {k | C.D (i+2+s) k ∧ ∃ c, C.D i c ∧ k ≤ c}

/-- **The rule with one motion.** Shortest broken paths from `u x` to `T² (u y)`
through a point `T (u z)`, for isometries `T` of order three, are visible at one
sample if the distances from `u x` to `T (u y)` are visible at the next. The
remaining clauses are the face tests, with the projection in `six`. -/
structure Passes (s : ℕ) (u : ℕ → Space C) {m} (p : Points m) : Prop where
  lt : ∀ {i}, i ≤ d → Visible (C := C) p i fun x y => if x < y then 1 else 0
  gt : ∀ {i}, i ≤ d → Visible (C := C) p i fun x y => if y < x then 1 else 0
  gram : ∀ {i}, i ≤ d → Visible (C := C) p i fun x y => ⟪u x, u y⟫
  path : ∀ {i}, i < d → ∀ T : Space C ≃ᵢ Space C, OrderThree T →
    Visible (C := C) p (i+1) (fun x y => ‖u x - T (u y)‖) → ∀ S : ℕ → ℕ → ℝ,
    (∀ x y, C.D0 i x → C.D0 i y → IsLeast {l | ∃ z, C.D0 (i+1) z ∧
      l = ‖u x - T (u z)‖ + ‖T (u z) - T (T (u y))‖} (S x y)) → Visible (C := C) p i S
  first : ∀ {i A a}, i + 2 ≤ d → C.D i a → Visible (C := C) p (i+2) A →
    (∃ x, Face C (i+2) A a x) →
    ∃ m, C.D (i+1) m ∧ Face C (i+2) A a m ∧ ∀ x, Face C (i+2) A a x → m ≤ x
  row : ∀ {i A a}, i + 2 ≤ d → C.D i a → Visible (C := C) p (i+2) A →
    (∀ x, Face C (i+2) A a x → ∃ c, C.D i c ∧ x ≤ c) →
    ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧
      ∀ x, C.D (i+2) x → (C.E t x ↔ Face C (i+2) A a x)
  empty : ∀ {i}, i + 2 ≤ d →
    ∃ t, C.D (i+1) t ∧ (∀ c, C.D i c → c < t) ∧ ∀ x, C.D (i+2) x → ¬C.E t x
  six : ∀ {i A a}, i + 2 ≤ d → C.D i a → Visible (C := C) p (i+2) A →
    (∀ x, Face C (i+2) A a x → ∀ c, C.D i c → c < x) →
    ∀ Y : Finset ℕ, (∀ t, t ∈ Y ↔ C.D (i+1) t ∧ Face C (i+2) A a t) →
      SixPoints (fun t => (Submodule.span ℝ (u '' Below C i s)).starProjection (u t)) Y →
      ∀ x, Face C (i+2) A a x → ∃ g, C.D (i+1) g ∧ x ≤ g

variable {C}

namespace Visible
variable {m : ℕ → ℕ} {p : Points m} {i : ℕ} {A B : ℕ → ℕ → ℝ}

theorem ext (e : ∀ x y, C.D0 i x → C.D0 i y → A x y = B x y) (h : Visible (C := C) p i A) :
    Visible (C := C) p i B :=
  let ⟨f, hf⟩ := h; ⟨f, fun x y hx hy => (e x y hx hy).symm.trans (hf x y hx hy)⟩
theorem const (c : ℝ) : Visible (C := C) p i fun _ _ => c := ⟨AffineMap.const ℝ _ c, fun _ _ _ _ => rfl⟩
theorem add (h : Visible (C := C) p i A) (k : Visible (C := C) p i B) :
    Visible (C := C) p i fun x y => A x y + B x y :=
  let ⟨f, hf⟩ := h; let ⟨g, hg⟩ := k
  ⟨f + g, fun x y hx hy => by dsimp only; rw [hf x y hx hy, hg x y hx hy]; rfl⟩
theorem smul (c : ℝ) (h : Visible (C := C) p i A) : Visible (C := C) p i fun x y => c * A x y :=
  let ⟨f, hf⟩ := h; ⟨c • f, fun x y hx hy => by dsimp only; rw [hf x y hx hy]; rfl⟩
end Visible

theorem D0_le {i x} (h : C.D0 i x) : x ≤ 2 * C.n d := by
  rcases h with h | h
  · omega
  · exact C.D_le h

/-- The vertices other than the origin are linearly independent. -/
theorem IsSimplex.independent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ℕ → V} (hu : IsSimplex C u) {ι : Type*} [Fintype ι] {l : ι → ℕ}
    (inj : Function.Injective l) (hl : ∀ i, 1 ≤ l i ∧ l i ≤ 2 * C.n d) :
    LinearIndependent ℝ fun i => u (l i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |g i|) ⟨i, Finset.mem_univ i⟩
  suffices g k = 0 by
    have h := hk i (Finset.mem_univ i)
    rw [this, abs_zero] at h; exact abs_nonpos_iff.1 h
  have npos : (0:ℝ) < C.n d := by
    have := C.pos; have := C.n_mono (Nat.zero_le d) le_rfl; exact_mod_cast (by omega : 0 < C.n d)
  have e : ∑ j, g j * (C.gram (l k) (l j) : ℝ) = 0 := by
    have := congrArg (fun v => ⟪u (l k), v⟫) hg
    simpa only [inner_sum, real_inner_smul_right, hu.inner _ _ (hl k).2 (hl _).2, inner_zero_right] using this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at e
  have dg : (C.gram (l k) (l k) : ℝ) = 4 * C.n d := by
    have := (hl k).1
    unfold Choice.gram
    rw [ite_eq_right (by omega), ite_eq_left rfl]; push_cast; ring
  have card : (Finset.univ.erase k).card ≤ 2 * C.n d := by
    have : Finset.univ.image l ⊆ Finset.Icc 1 (2 * C.n d) := fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx; exact Finset.mem_Icc.2 (hl i)
    have := Finset.card_le_card this
    rw [Finset.card_image_of_injective _ inj, Nat.card_Icc] at this
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by omega)
  have b : |∑ j ∈ Finset.univ.erase k, g j * (C.gram (l k) (l j) : ℝ)| ≤ 2 * C.n d * |g k| := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase k, |g k| := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j hj => by
            have ne : l k ≠ l j := fun h => Finset.ne_of_mem_erase hj (inj h).symm
            have h1 := (hl k).1; have h2 := (hl j).1
            unfold Choice.gram
            rw [ite_eq_right (by omega), ite_eq_right ne, bit_cast, abs_mul]
            split
            · simpa using hk j (Finset.mem_univ j)
            · simp)
      _ = (Finset.univ.erase k).card * |g k| := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (abs_nonneg _)
  rw [dg] at e
  have : |g k| * (4 * C.n d) ≤ 2 * C.n d * |g k| := by
    rw [← eq_neg_iff_add_eq_zero] at e
    have := congrArg abs e
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * C.n d)] at this
    rw [this]; exact b
  have : |g k| ≤ 0 := by nlinarith [abs_nonneg (g k)]
  exact abs_nonpos_iff.1 this

/-- **Motions and squares.** For a simplex in dimension `3 N + 2` the condition on
broken paths, for isometries of order three, says that the visible tables are
closed under squares. -/
theorem path_iff {u : ℕ → Space C} (hu : IsSimplex C u) {m} {p : Points m} {i} :
    (∀ T : Space C ≃ᵢ Space C, OrderThree T →
      Visible (C := C) p (i+1) (fun x y => ‖u x - T (u y)‖) → ∀ S : ℕ → ℕ → ℝ,
      (∀ x y, C.D0 i x → C.D0 i y → IsLeast {l | ∃ z, C.D0 (i+1) z ∧
        l = ‖u x - T (u z)‖ + ‖T (u z) - T (T (u y))‖} (S x y)) → Visible (C := C) p i S) ↔
    ∀ A S : ℕ → ℕ → ℝ, Visible (C := C) p (i+1) A →
      (∀ x y, C.D0 i x → C.D0 i y → IsLeast {l | ∃ z, C.D0 (i+1) z ∧ l = A x z + A z y} (S x y)) →
      Visible (C := C) p i S := by
  have shift : ∀ (T : Space C ≃ᵢ Space C) z y, ‖T (u z) - T (T (u y))‖ = ‖u z - T (u y)‖ :=
    fun T z y => by rw [← dist_eq_norm, T.dist_eq, dist_eq_norm]
  constructor
  · intro h A S hA hS
    let ι := {x : Fin (2 * C.n d + 1) // C.D0 (i+1) x}
    let o : ι := ⟨0, .inl rfl⟩
    have dim : 3 * Fintype.card ι ≤ finrank ℝ (Space C) + 1 := by
      have := Fintype.card_subtype_le fun x : Fin (2 * C.n d + 1) => C.D0 (i+1) x
      rw [Fintype.card_fin] at this
      rw [finrank_euclideanSpace_fin]
      show 3 * Fintype.card {x : Fin (2 * C.n d + 1) // C.D0 (i+1) x} ≤ _
      omega
    obtain ⟨T, R, ε, ε0, T3, e⟩ := Isometry.exists_motion o (fun x : ι => u x.1) hu.zero
      (hu.independent (l := fun x : {x : ι // x ≠ o} => (x.1.1 : ℕ))
        (fun x y h => Subtype.ext (Subtype.ext (Fin.ext h))) fun x => ⟨Nat.one_le_iff_ne_zero.2 fun h =>
          x.2 (Subtype.ext (Fin.ext h)), Nat.lt_succ_iff.1 x.1.1.2⟩) dim fun x y => A x.1 y.1
    have e : ∀ x y, C.D0 (i+1) x → C.D0 (i+1) y → ‖u x - T (u y)‖ = R + ε * A x y ∧
        0 < R + ε * A x y := fun x y hx hy =>
      e ⟨⟨x, Nat.lt_succ_iff.2 (D0_le hx)⟩, hx⟩ ⟨⟨y, Nat.lt_succ_iff.2 (D0_le hy)⟩, hy⟩
    have move : OrderThree T := ⟨⟨u 0, fun h => by
      have := e 0 0 (.inl rfl) (.inl rfl)
      rw [h, sub_self, norm_zero] at this; linarith [this.1, this.2]⟩, T3⟩
    have e := fun x y hx hy => (e x y hx hy).1
    have k := h T move (.ext (fun x y hx hy => (e x y hx hy).symm) ((Visible.const R).add (hA.smul ε)))
      (fun x y => 2 * R + ε * S x y) fun x y hx hy => by
        have hx' := Choice.Sq.D0_mono hx
        have hy' := Choice.Sq.D0_mono hy
        obtain ⟨⟨z, hz, ez⟩, l⟩ := hS x y hx hy
        refine ⟨⟨z, hz, ?_⟩, ?_⟩
        · rw [shift, e x z hx' hz, e z y hz hy', ez]; ring
        · rintro _ ⟨w, hw, rfl⟩
          rw [shift, e x w hx' hw, e w y hw hy']
          have := mul_le_mul_of_nonneg_left (l ⟨w, hw, rfl⟩) ε0.le
          linarith
    refine .ext (fun x y _ _ => ?_) ((k.add (.const (-(2*R)))).smul ε⁻¹)
    field_simp; ring
  · intro h T _ hA S hS
    exact h _ S hA (by simpa only [shift] using hS)

/-! Rational and real relations. -/

/-- Real relations among the vectors `(1, 1_{P(t) ∩ K})`. -/
def Rel (E : ℕ → ℕ → Prop) (K : Set ℕ) (Y : Finset ℕ) (μ : ℕ → ℝ) : Prop :=
  ∑ t ∈ Y, μ t = 0 ∧ ∀ k ∈ K, ∑ t ∈ Y, μ t * (bit (E t k) : ℝ) = 0

theorem sum_list {Y : List ℕ} (nd : Y.Nodup) (f : ℕ → ℤ) : Cycle.sum Y f = ∑ t ∈ Y.toFinset, f t :=
  (List.sum_toFinset f nd).symm

theorem Rel.comb {E K Y μ ν} (h : Rel E K Y μ) (k : Rel E K Y ν) (c : ℝ) :
    Rel E K Y fun t => μ t - c * ν t :=
  ⟨by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.1, k.1]; simp, fun x hx => by
    simp only [sub_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.2 x hx, k.2 x hx]; simp⟩

theorem rel_cast {E} {K Y : List ℕ} (nd : Y.Nodup) {μ : ℕ → ℤ} :
    Cycle.Relation E K Y μ ↔ Rel E {k | k ∈ K} Y.toFinset fun t => μ t := by
  unfold Cycle.Relation Rel
  rw [sum_list nd]
  simp only [sum_list nd]
  exact and_congr (by exact_mod_cast Iff.rfl) (forall₂_congr fun k _ => by exact_mod_cast Iff.rfl)

/-- A real relation gives an integral one, with at least the same zeros. -/
theorem Rel.integral {E} {K Y : List ℕ} (nd : Y.Nodup) {ν : ℕ → ℝ} (h : Rel E {k | k ∈ K} Y.toFinset ν)
    {a} (ha : a ∈ Y) (n : ν a ≠ 0) :
    ∃ μ : ℕ → ℤ, Cycle.Relation E K Y μ ∧ μ a ≠ 0 ∧ ∀ t ∈ Y, ν t = 0 → μ t = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℚ ℝ, φ (ν a) ≠ 0 := by
    by_contra k; push Not at k; exact n ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 k)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (Y.toFinset.image fun t => φ (ν t))
  have hb : ∀ t ∈ Y, ∃ z : ℤ, (z : ℚ) = (b : ℤ) * φ (ν t) := fun t ht => by
    obtain ⟨z, hz⟩ := hb _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 ht))
    exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
  have b0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.2
  let μ t : ℤ := if h : t ∈ Y then (hb t h).choose else 0
  have hμ : ∀ t ∈ Y.toFinset, (μ t : ℚ) = (b : ℤ) * φ (ν t) := fun t ht => by
    have ht := List.mem_toFinset.1 ht
    simp only [μ, dite_eq_left ht]; exact (hb t ht).choose_spec
  refine ⟨μ, ⟨?_, fun k hk => ?_⟩, fun e => ?_, fun t ht e => ?_⟩
  · rw [sum_list nd]
    have : ((∑ t ∈ Y.toFinset, μ t : ℤ) : ℚ) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl hμ, ← Finset.mul_sum, ← map_sum, h.1, map_zero, mul_zero]
    exact_mod_cast this
  · rw [sum_list nd]
    have : ((∑ t ∈ Y.toFinset, μ t * bit (E t k) : ℤ) : ℚ) = 0 := by
      push_cast
      have e : ∀ t ∈ Y.toFinset, (μ t : ℚ) * (bit (E t k) : ℤ) = (b : ℤ) * φ (ν t * (bit (E t k) : ℤ)) :=
        fun t ht => by
          rw [hμ t ht]
          rcases bit_cases (E t k) with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← map_sum, h.2 k hk, map_zero, mul_zero]
    exact_mod_cast this
  · have := hμ a (List.mem_toFinset.2 ha)
    rw [e, Int.cast_zero] at this
    exact mul_ne_zero b0 hφ this.symm
  · have := hμ t (List.mem_toFinset.2 ht)
    rw [e, map_zero, mul_zero] at this
    exact_mod_cast this

theorem count {Y : List ℕ} (nd : Y.Nodup) (P : ℕ → Prop) [DecidablePred P] :
    Cycle.sum Y (fun t => bit (P t)) = 3 ↔ (Y.toFinset.filter P).card = 3 := by
  rw [sum_list nd, Finset.card_filter]
  have : ∑ t ∈ Y.toFinset, bit (P t) = ((∑ t ∈ Y.toFinset, if P t then 1 else 0 : ℕ) : ℤ) := by
    push_cast
    exact Finset.sum_congr rfl fun t _ => by
      rcases bit_cases (P t) with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [h]
  rw [this]; omega

/-- The real form of the hypothesis of clause (b). -/
def RealSix (E : ℕ → ℕ → Prop) (K : Set ℕ) (Y : Finset ℕ) : Prop :=
  ∃ ν, Rel E K Y ν ∧ (Y.filter fun t => 0 < ν t).card = 3 ∧ (Y.filter fun t => ν t < 0).card = 3 ∧
    ∀ μ, Rel E K Y μ → ∃ c, ∀ t ∈ Y, μ t = c * ν t

/-- Clause (b) may be tested with integral or with real relations. -/
theorem six_iff {E} {K Y : List ℕ} (nd : Y.Nodup) :
    Cycle.SixVertex E K Y ↔ RealSix E {k | k ∈ K} Y.toFinset := by
  constructor
  · rintro ⟨v, rv, p, n, u⟩
    have rv' := (rel_cast nd).1 rv
    have p := (count nd fun t => 0 < v t).1 p
    have n := (count nd fun t => v t < 0).1 n
    refine ⟨fun t => v t, rv', ?_, ?_, fun μ hμ => ?_⟩
    · exact (congrArg _ (Finset.filter_congr fun t _ => Int.cast_pos)).trans p
    · exact (congrArg _ (Finset.filter_congr fun t _ => Int.cast_lt_zero)).trans n
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [p]; norm_num :
      0 < (Y.toFinset.filter fun t => 0 < v t).card)
    obtain ⟨ha, va⟩ := Finset.mem_filter.1 ha
    have ha := List.mem_toFinset.1 ha
    have va' : (v a : ℝ) ≠ 0 := by exact_mod_cast va.ne'
    have rel := hμ.comb rv' (μ a / v a)
    refine ⟨μ a / v a, fun t ht => ?_⟩
    by_contra k
    obtain ⟨z, rz, zt, z0⟩ := rel.integral nd (List.mem_toFinset.1 ht) (sub_ne_zero.2 k)
    obtain ⟨c, hc⟩ := u z rz
    have := z0 a ha (by field_simp; ring)
    rw [hc a ha] at this
    have c0 : c = 0 := (mul_eq_zero.1 this).resolve_right va.ne'
    exact zt (by rw [hc t (List.mem_toFinset.1 ht), c0, zero_mul])
  · rintro ⟨ν, rν, p, n, u⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < (Y.toFinset.filter fun t => 0 < ν t).card)
    obtain ⟨ha, νa⟩ := Finset.mem_filter.1 ha
    have ha := List.mem_toFinset.1 ha
    -- an integral relation whose entry at `a` is least positive
    have ex : ∃ q : ℕ, ∃ v : ℕ → ℤ, Cycle.Relation E K Y v ∧ v a = (q+1 : ℕ) := by
      obtain ⟨z, rz, za, _⟩ := rν.integral nd ha νa.ne'
      have scale : ∀ c : ℤ, Cycle.Relation E K Y fun t => c * z t := fun c =>
        ⟨by rw [Cycle.sum_mul, rz.1, mul_zero], fun k hk => by
          simp only [mul_assoc]; rw [Cycle.sum_mul, rz.2 k hk, mul_zero]⟩
      rcases lt_or_gt_of_ne za with h | h
      · exact ⟨(-z a - 1).toNat, _, scale (-1), by push_cast; omega⟩
      · exact ⟨(z a - 1).toNat, z, rz, by push_cast; omega⟩
    obtain ⟨v, rv, va⟩ := Nat.find_spec ex
    have least := fun q (h : q < Nat.find ex) => Nat.find_min ex h
    set q := Nat.find ex
    have rv' := (rel_cast nd).1 rv
    obtain ⟨c, hc⟩ := u _ rv'
    have hc : ∀ t ∈ Y, (v t : ℝ) = c * ν t := fun t ht => hc t (List.mem_toFinset.2 ht)
    have c0 : 0 < c := by
      have h := hc a ha
      have : (0:ℝ) < v a := by exact_mod_cast (by omega : 0 < v a)
      rw [h] at this; exact (pos_iff_pos_of_mul_pos this).2 νa
    refine ⟨v, rv, (count nd _).2 ?_, (count nd _).2 ?_, fun μ hμ => ⟨μ a / v a, fun t ht => ?_⟩⟩
    · refine (congrArg _ (Finset.filter_congr fun t ht => ?_)).trans p
      have := hc t (List.mem_toFinset.1 ht)
      rw [← Int.cast_pos (R := ℝ), this]; exact mul_pos_iff_of_pos_left c0
    · refine (congrArg _ (Finset.filter_congr fun t ht => ?_)).trans n
      have := hc t (List.mem_toFinset.1 ht)
      rw [← Int.cast_lt_zero (R := ℝ), this]; exact ⟨fun h => by_contra fun k => not_le.2 h (mul_nonneg c0.le (not_lt.1 k)),
        mul_neg_of_pos_of_neg c0⟩
    · have rel : Cycle.Relation E K Y fun t => μ t - μ a / v a * v t := by
        refine (rel_cast nd).2 ?_
        have := ((rel_cast nd).1 hμ).comb rv' ((μ a / v a : ℤ) : ℝ)
        simpa using this
      have e : μ a - μ a / v a * v a = μ a % v a := by
        have := Int.emod_add_mul_ediv (μ a) (v a); linarith [mul_comm (v a) (μ a / v a)]
      have r0 : μ a % v a = 0 := by
        by_contra k
        have h1 := Int.emod_nonneg (μ a) (by omega : v a ≠ 0)
        have h2 := Int.emod_lt_of_pos (μ a) (by omega : 0 < v a)
        exact least (μ a % v a - 1).toNat (by omega) ⟨_, rel, by rw [e]; push_cast; omega⟩
      obtain ⟨b, hb⟩ := u _ ((rel_cast nd).1 rel)
      have ba := hb a (List.mem_toFinset.2 ha)
      rw [e, r0, Int.cast_zero] at ba
      have b0 : b = 0 := (mul_eq_zero.1 ba.symm).resolve_right νa.ne'
      have := hb t (List.mem_toFinset.2 ht)
      rw [b0, zero_mul] at this
      have : μ t - μ a / v a * v t = 0 := by exact_mod_cast this
      linarith

/-- **The projection.** Affine relations among the projected vertices are the
relations among truncated rows. -/
theorem affine_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : ℕ → V} (hu : IsSimplex C u) {K : Set ℕ} {Y : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k) (hY : ∀ t ∈ Y, t ≤ 2 * C.n d) (lt : ∀ t ∈ Y, ∀ k ∈ K, k < t) (μ : ℕ → ℝ) :
    AffineRelation (fun t => (Submodule.span ℝ (u '' K)).starProjection (u t)) Y μ ↔ Rel C.E K Y μ := by
  refine and_congr_right fun h0 => ?_
  rw [show ∑ t ∈ Y, μ t • (Submodule.span ℝ (u '' K)).starProjection (u t) =
      (Submodule.span ℝ (u '' K)).starProjection (∑ t ∈ Y, μ t • u t) by simp [map_sum],
    Submodule.starProjection_apply_eq_zero_iff]
  have key : ∀ k ∈ K, ⟪u k, ∑ t ∈ Y, μ t • u t⟫ = -∑ t ∈ Y, μ t * (bit (C.E t k) : ℝ) := fun k hk => by
    have : ∀ t ∈ Y, ⟪u k, μ t • u t⟫ = μ t - μ t * (bit (C.E t k) : ℝ) := fun t ht => by
      have l := lt t ht k hk
      have := hK k hk
      have := hY t ht
      have no : ¬C.E k t := fun h => by have := (C.E_lt h).2; omega
      rw [real_inner_smul_right, hu.inner _ _ (by omega) this]
      unfold Choice.gram
      rw [ite_eq_right (by omega), ite_eq_right (by omega), bit_cast, bit_cast]
      by_cases e : C.E t k <;> simp [e, no]
    rw [inner_sum, Finset.sum_congr rfl this, Finset.sum_sub_distrib, h0, zero_sub]
  constructor
  · intro h k hk
    have := h (u k) (Submodule.subset_span ⟨k, hk, rfl⟩)
    rw [key k hk] at this; exact neg_eq_zero.1 this
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨k, hk, rfl⟩ := hx; rw [key k hk, h k hk, neg_zero]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]

theorem sixPoints_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : ℕ → V} (hu : IsSimplex C u) {K : Set ℕ} {Y : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k) (hY : ∀ t ∈ Y, t ≤ 2 * C.n d) (lt : ∀ t ∈ Y, ∀ k ∈ K, k < t) :
    SixPoints (fun t => (Submodule.span ℝ (u '' K)).starProjection (u t)) Y ↔ RealSix C.E K Y := by
  unfold SixPoints RealSix
  simp only [affine_iff hu hK hY lt]

theorem face_cast {j : ℕ} {A : ℕ → ℕ → ℤ} {a : ℕ} :
    Face C j (fun x y => (A x y : ℝ)) a = C.tables.Face j A a :=
  funext fun _ => propext (and_congr_right fun _ => forall₂_congr fun _ _ => Int.cast_le)

/-- Every table of the rule with squares is visible. -/
theorem Passes.visible {s} {u : ℕ → Space C} (hu : IsSimplex C u) {m} {p : Points m}
    (h : Passes C s u p) {i A} (hA : C.Sq i A) : Visible (C := C) p i fun x y => (A x y : ℝ) := by
  induction hA with
  | ext e _ ih => exact ih.ext fun x y hx hy => by rw [e x y hx hy]
  | const c _ => exact .const _
  | lt hi => exact (h.lt hi).ext fun x y _ _ => (bit_cast _).symm
  | gt hi => exact (h.gt hi).ext fun x y _ _ => (bit_cast _).symm
  | gram hi => exact (h.gram hi).ext fun x y hx hy => hu.inner x y (D0_le hx) (D0_le hy)
  | add _ _ a b => exact (a.add b).ext fun _ _ _ _ => by push_cast; rfl
  | smul c _ a => exact (a.smul c).ext fun _ _ _ _ => by push_cast; rfl
  | @div i A c c0 _ a =>
    refine (a.smul (c:ℝ)⁻¹).ext fun x y _ _ => ?_
    have : (c:ℝ) ≠ 0 := by exact_mod_cast c0
    push_cast; field_simp
  | sq hi _ sp a =>
    refine (path_iff hu).1 (h.path hi) _ _ a fun x y hx hy => ?_
    obtain ⟨⟨z, hz, e⟩, l⟩ := sp x y hx hy
    refine ⟨⟨z, hz, by rw [e]; push_cast; rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact_mod_cast l w hw

theorem below_pos {i s} : ∀ k ∈ Below C i s, 1 ≤ k := fun _ h => C.D_pos h.1

/-- **The Euclidean rule implies the rule with squares.** -/
theorem Passes.oneMotion {s} {u : ℕ → Space C} (hu : IsSimplex C u) {m} {p : Points m}
    (h : Passes C s u p) : C.OneMotion s := by
  refine ⟨fun hi ha hA => ?_, fun hi ha hA => ?_, h.empty, fun {i A a} hi ha hA ab K Y nd hK hY six => ?_⟩
  · have := h.first hi ha (h.visible hu hA); rwa [face_cast] at this
  · have := h.row hi ha (h.visible hu hA); rwa [face_cast] at this
  · have k := h.six hi ha (h.visible hu hA)
    rw [face_cast] at k
    have e : {k | k ∈ K} = Below C i s := Set.ext hK
    refine k ab Y.toFinset (fun t => List.mem_toFinset.trans (hY t)) ((sixPoints_iff hu below_pos
      (fun t ht => ?_) fun t ht k ⟨_, c, hc, l⟩ => ?_).2 (e ▸ (six_iff nd).1 six))
    · exact C.D_le ((hY t).1 (List.mem_toFinset.1 ht)).1
    · exact l.trans_lt (ab t ((hY t).1 (List.mem_toFinset.1 ht)).2 c hc)

/-- For every `m` there is a list of length at least `m` satisfying the rule, for
some simplex with the prescribed Gram matrix and some points. -/
def Unbounded (s : ℕ) : Prop := ∀ m, ∃ d, m ≤ d ∧ ∃ (C : Choice d) (u : ℕ → Space C) (k : ℕ → ℕ)
  (p : Points k), IsSimplex C u ∧ Passes C s u p

theorem Unbounded.motion {s : ℕ} (h : Unbounded s) : UnboundedMotion s := fun m =>
  let ⟨d, hd, C, _, _, _, hu, hp⟩ := h m
  ⟨d, hd, C, hp.oneMotion hu⟩

/-- For any delay the Euclidean rule gives ZFC without Power Set. -/
theorem zfcMinus_of_lists {s : ℕ} (h : Unbounded s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFCminus mem := zfcMinus_of_motion_lists h.motion

/-- **One more sample gives ZFC**, for shortest paths under one motion. -/
theorem zfc_of_lists {s : ℕ} (hs : 1 ≤ s) (h : Unbounded s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFC mem := zfc_of_motion_lists hs h.motion

end Samples.Motions
