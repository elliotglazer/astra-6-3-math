import EdgeArithmetic
import EdgeExistence
import ArithmeticStandard
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! In the standard model the projection test of `Projection` is the Euclidean
one, and the selection scheme for diameter edges holds. -/

open Classical Module

set_option linter.unusedSectionVars false

namespace Samples.Edge
open Existence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

/-- The points `u 1, ..., u N` have the two squared distances given by the rows. -/
def Points (C : IList ℕ d) (u : ℕ → V) : Prop := ∀ x y, 1 ≤ x → x < y → y ≤ 2 * C.n d →
  ‖u x - u y‖ ^ 2 = if C.E y x then 1 else 1 - 1 / (4 * C.n d : ℝ)

section
variable {C : IList ℕ d} {u : ℕ → V}

/-- Squared distances in terms of the Gram matrix. -/
theorem Points.dist (h : Points C u) {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ 2 * C.n d) (hy : 1 ≤ y ∧ y ≤ 2 * C.n d) :
    ‖u x - u y‖ ^ 2 = 1 - (C.gram x y : ℝ) / (4 * C.n d) := by
  have npos : (C.n d : ℝ) ≠ 0 := by
    have : 0 < C.n d := by omega
    exact_mod_cast this.ne'
  have lt : ∀ {x y}, 1 ≤ x → x < y → y ≤ 2 * C.n d → ‖u x - u y‖ ^ 2 = 1 - (C.gram x y : ℝ) / (4 * C.n d) := fun {x y} a b c => by
    rw [h x y a b c, IList.gram_lt b]
    by_cases e : C.E y x <;> simp [e]
  rcases lt_trichotomy x y with l | rfl | l
  · exact lt hx.1 l hy.2
  · rw [IList.gram_diag, sub_self, norm_zero]
    push_cast; field_simp; norm_num
  · rw [norm_sub_rev, IList.gram_symm]; exact lt hy.1 l hx.2

/-- Orthogonality of a combination of vertices to an edge. -/
theorem Points.inner_edge (h : Points C u) (Y : Finset ℕ) (hY : ∀ t ∈ Y, 1 ≤ t ∧ t ≤ 2 * C.n d) {μ : ℕ → ℝ} (m0 : ∑ t ∈ Y, μ t = 0)
    {k k' : ℕ} (hk : 1 ≤ k ∧ k ≤ 2 * C.n d) (hk' : 1 ≤ k' ∧ k' ≤ 2 * C.n d) :
    inner ℝ (u k - u k') (∑ t ∈ Y, μ t • u t) = 1 / (8 * C.n d) * ∑ t ∈ Y, μ t * ((C.gram k t : ℝ) - C.gram k' t) := by
  have npos : (C.n d : ℝ) ≠ 0 := by
    have : 0 < C.n d := by omega
    exact_mod_cast this.ne'
  have term : ∀ t ∈ Y, inner ℝ (u k - u k') (μ t • u t) =
      μ t * ((‖u k‖^2 - ‖u k'‖^2) / 2) + 1 / (8 * C.n d) * (μ t * ((C.gram k t : ℝ) - C.gram k' t)) := fun t ht => by
    rw [real_inner_smul_right, inner_diff, h.dist hk (hY t ht), h.dist hk' (hY t ht)]
    field_simp; ring
  rw [inner_sum, Finset.sum_congr rfl term, Finset.sum_add_distrib, ← Finset.sum_mul, m0, zero_mul, zero_add, Finset.mul_sum]

/-- **The projection test in the standard model is the Euclidean one**, for a
simplex with the two lengths. A real relation among integer vectors exists only
if there is one with integer entries. -/
theorem preserves_iff_preserved (h : Points C u) (ind : AffineIndependent ℝ fun x : Fin (2 * C.n d + 1) => u x)
    {K Y : ℕ → Prop} (hK : ∀ k, K k → 1 ≤ k ∧ k ≤ 2 * C.n d) (hY : ∀ t, Y t → 1 ≤ t ∧ t ≤ 2 * C.n d) :
    Preserves u {k | K k} {t | Y t} ↔ Preserved (2 * C.n d + 1) C.gram K Y := by
  let b := 2 * C.n d + 1
  let Z : Finset ℕ := (Finset.range b).filter Y
  have mZ : ∀ t, t ∈ Z ↔ Y t := fun t => by
    simp only [Z, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun k => ⟨Nat.lt_succ_of_le (hY t k).2, k⟩⟩
  have eZ : {t | Y t} = (Z : Set ℕ) := Set.ext fun t => (mZ t).symm
  have npos : ∀ {k}, K k → (0:ℝ) < C.n d := fun hk => by
    have := hK _ hk; exact_mod_cast (by omega : 0 < C.n d)
  -- the real test, in terms of coefficients
  have real : Preserves u {k | K k} {t | Y t} ↔ ∀ μ : ℕ → ℝ, ∑ t ∈ Z, μ t = 0 →
      (∀ k k', K k → K k' → ∑ t ∈ Z, μ t * ((C.gram k t : ℝ) - C.gram k' t) = 0) → ∀ t ∈ Z, μ t = 0 := by
    rw [preserves_iff, eZ]
    constructor
    · intro p μ m0 col t ht
      have w := p (∑ t ∈ Z, μ t • u t) (by
        obtain ⟨t1, ht1⟩ : Z.Nonempty := ⟨t, ht⟩
        have : ∑ t ∈ Z, μ t • u t = ∑ t ∈ Z, μ t • (u t - u t1) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, m0, zero_smul, sub_zero]
        rw [this]
        exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (mem_dir ht ht1)) (by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.span_induction (p := fun v _ => inner ℝ v (∑ t ∈ Z, μ t • u t) = 0) ?_
          (inner_zero_left _) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
          (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hv
        rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨k', hk', rfl⟩, rfl⟩
        have := h.inner_edge Z (fun t ht => hY t ((mZ t).1 ht)) m0 (hK k hk) (hK k' hk')
        rw [col k k' hk hk', mul_zero] at this
        exact this)
      -- the vertices are affinely independent
      have a := affineIndependent_iff.1 ind (Finset.univ.filter fun x : Fin b => Y x) (fun x => μ x) (by
        rw [← m0, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun x => if Y x then μ x else 0) b]) (by
        rw [← w, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun x => if Y x then μ x • u x else 0) b])
      have yt := (mZ t).1 ht
      exact a ⟨t, Nat.lt_succ_of_le (hY t yt).2⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, yt⟩)
    · intro p w hw o
      obtain ⟨μ, m0, rfl⟩ := dir_comb Z hw
      have := p μ m0 fun k k' hk hk' => by
        have i := h.inner_edge Z (fun t ht => hY t ((mZ t).1 ht)) m0 (hK k hk) (hK k' hk')
        rw [Submodule.inner_right_of_mem_orthogonal (mem_dir (u := u) (Y := {k | K k}) hk hk') o] at i
        exact (mul_eq_zero.1 i.symm).resolve_left (by have := npos hk; positivity)
      exact Finset.sum_eq_zero fun t ht => by rw [this t ht, zero_smul]
  -- integer vectors carrying both conditions
  let ι := Option {p : Fin b × Fin b // K p.1 ∧ K p.2}
  let vec : Z → ι → ℤ := fun t i => i.elim 1 fun p => (C.gram p.1.1 t : ℤ) - C.gram p.1.2 t
  have pair : ∀ {k k'} (hk : K k) (hk' : K k'), ∃ i : ι, ∀ t, vec t i = (C.gram k t : ℤ) - C.gram k' t := fun {k k'} hk hk' =>
    ⟨some ⟨(⟨k, Nat.lt_succ_of_le (hK k hk).2⟩, ⟨k', Nat.lt_succ_of_le (hK k' hk').2⟩), hk, hk'⟩, fun _ => rfl⟩
  have r1 : Preserves u {k | K k} {t | Y t} ↔ LinearIndependent ℝ fun t => algebraMap ℤ ℝ ∘ vec t := by
    rw [real, Fintype.linearIndependent_iff]
    have ev : ∀ (g : Z → ℝ) (i : ι), (∑ t, g t • (algebraMap ℤ ℝ ∘ vec t)) i = ∑ t, g t * (vec t i : ℝ) := fun g i => by
      rw [Finset.sum_apply]; rfl
    constructor
    · intro p g hg t
      let μ (x : ℕ) : ℝ := if q : x ∈ Z then g ⟨x, q⟩ else 0
      have hμ : ∀ t : Z, μ t = g t := fun t => dite_eq_left t.2
      have sum : ∀ f : ℕ → ℝ, ∑ t ∈ Z, μ t * f t = ∑ t : Z, g t * f t := fun f => by
        rw [← Finset.sum_coe_sort Z fun t => μ t * f t]
        exact Finset.sum_congr rfl fun t _ => by rw [hμ]
      rw [← hμ]
      refine p μ ?_ (fun k k' hk hk' => ?_) t t.2
      · have := congrFun hg none
        rw [ev] at this
        have s := sum fun _ => 1
        simp only [mul_one] at s
        rw [s]; simpa [vec] using this
      · obtain ⟨i, hi⟩ := pair hk hk'
        have := congrFun hg i
        rw [ev] at this
        rw [sum fun t => (C.gram k t : ℝ) - C.gram k' t]
        simpa [hi] using this
    · intro p μ m0 col t ht
      refine p (fun t => μ t) (funext fun i => ?_) ⟨t, ht⟩
      rw [ev]
      rcases i with _ | ⟨⟨k, k'⟩, hk, hk'⟩
      · have : ∑ t : Z, μ t = 0 := (Finset.sum_coe_sort Z μ).trans m0
        simpa [vec] using this
      · have := (Finset.sum_coe_sort Z fun t => μ t * ((C.gram k t : ℝ) - C.gram k' t)).trans (col k k' hk hk')
        simpa [vec] using this
  rw [r1, linearIndependent_algebraMap_comp_iff, Fintype.linearIndependent_iff]
  -- integer relations are pairs of functions with natural values
  have fin : ∀ f : ℕ → ℕ, ∀ v, IsSum b (fun t => if Y t then f t else 0) v ↔ v = ∑ t ∈ Z, f t := fun f v => by
    have s := isSum_range (b := b) (g := fun t => if Y t then f t else 0) fun x hx => ite_eq_right fun y => by
      have := (hY x y).2; omega
    rw [← Finset.sum_filter] at s
    exact ⟨fun h => h.unique s fun _ _ => rfl, fun h => h ▸ s⟩
  have two : ∀ f g : ℕ → ℕ, (∃ v, IsSum b (fun t => if Y t then f t else 0) v ∧ IsSum b (fun t => if Y t then g t else 0) v) ↔
      ∑ t ∈ Z, ((f t : ℤ) - g t) = 0 := fun f g => by
    simp only [fin, Finset.sum_sub_distrib, sub_eq_zero]
    constructor
    · rintro ⟨v, a, c⟩; exact_mod_cast a.symm.trans c
    · exact fun h => ⟨_, rfl, by exact_mod_cast h⟩
  have flat : ∀ p q : ℕ → ℕ, (∀ i, ∑ t : Z, ((p t : ℤ) - q t) * vec t i = 0) ↔
      (∑ t ∈ Z, ((p t : ℤ) - q t) = 0 ∧ ∀ k k', K k → K k' →
        ∑ t ∈ Z, (((p t * C.gram k t + q t * C.gram k' t : ℕ) : ℤ) - (q t * C.gram k t + p t * C.gram k' t : ℕ)) = 0) := fun p q => by
    have c : ∀ k k', ∑ t ∈ Z, (((p t * C.gram k t + q t * C.gram k' t : ℕ) : ℤ) - (q t * C.gram k t + p t * C.gram k' t : ℕ)) =
        ∑ t : Z, ((p t : ℤ) - q t) * ((C.gram k t : ℤ) - C.gram k' t) := fun k k' => by
      rw [← Finset.sum_coe_sort Z]
      exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    constructor
    · intro z
      refine ⟨?_, fun k k' hk hk' => ?_⟩
      · rw [← Finset.sum_coe_sort Z]; simpa [vec] using z none
      · obtain ⟨i, hi⟩ := pair hk hk'
        rw [c]; simpa [hi] using z i
    · rintro ⟨z, z'⟩ (_ | ⟨⟨k, k'⟩, hk, hk'⟩)
      · rw [← Finset.sum_coe_sort Z] at z; simpa [vec] using z
      · have := z' k k' hk hk'
        rw [c] at this; simpa [vec] using this
  have ev : ∀ (g : Z → ℤ), ∑ t, g t • vec t = 0 ↔ ∀ i, ∑ t, g t * vec t i = 0 := fun g => by
    rw [funext_iff]; exact forall_congr' fun i => by rw [Finset.sum_apply]; rfl
  constructor
  · intro li p q f t ht
    have := li (fun t => (p t : ℤ) - q t) ((ev _).2 ((flat p q).2 ⟨(two _ _).1 f.total, fun k k' hk hk' => (two _ _).1 (f.column k k' hk hk')⟩))
      ⟨t, (mZ t).2 ht⟩
    dsimp only at this; omega
  · intro pr g hg t
    let p (x : ℕ) : ℕ := if q : x ∈ Z then (g ⟨x, q⟩).toNat else 0
    let q (x : ℕ) : ℕ := if q : x ∈ Z then (-g ⟨x, q⟩).toNat else 0
    have e : ∀ t : Z, (p t : ℤ) - q t = g t := fun t => by
      have a : p t = (g t).toNat := dite_eq_left t.2
      have c : q t = (-g t).toNat := dite_eq_left t.2
      rw [a, c]; omega
    have out : ∀ x, b ≤ x → x ∉ Z := fun x hx k => by
      have := (hY x ((mZ x).1 k)).2; omega
    obtain ⟨z, z'⟩ := (flat p q).1 fun i => by
      have := (ev g).1 hg i
      rw [← this]; exact Finset.sum_congr rfl fun t _ => by rw [e]
    have := pr p q ⟨df_finite b fun x hx => dite_eq_right (out x hx), df_finite b fun x hx => dite_eq_right (out x hx),
      (two _ _).2 z, fun k k' hk hk' => (two _ _).2 (z' k k' hk hk')⟩ t ((mZ t).1 t.2)
    rw [← e, this, sub_self]
end

/-- The lists built from ordinals satisfy the rule stated inside the standard
model. -/
theorem ilist_edge {d : ℕ} (s : Seq d) {r : ℕ} (hr : 1 ≤ r) {K : ℕ → ℕ → ℕ → Prop}
    (hK : ∀ i b k, K i b k → 1 ≤ k ∧ k ≤ b) : s.ilist.EdgeTests r K := by
  obtain ⟨_, u, hu, ind⟩ := exists_realizes s.choice
  let W (i : ℕ) (A : ℕ → ℕ → ℤ) := ∃ B, s.ilist.Tab i B ∧ A = fun x y => (B x y : ℤ)
  have hW : s.Inv W := by
    rintro i _ ⟨B, hB, rfl⟩ hi x y x' y' hx hy hx' hy' t
    exact congrArg Nat.cast (s.tab_typ hB hi x y x' y' hx hy hx' hy' t)
  intro i A b l hi hb hA pres
  have face : ∀ x, s.ilist.LFace (i+2) A b l x ↔ LiftedFace s.choice (i+2) (fun x y => (A x y : ℤ)) b l x := fun x => by
    refine and_congr_right fun _ => forall₂_congr fun z _ => ?_
    rw [sub_le_sub_iff]
    beta_reduce
    norm_cast
  have hb' : b ≤ 2 * s.ilist.n d := s.ilist.D_le hb
  obtain ⟨v, y, hv, hy, e, f⟩ := seq_passes s hW hu hr (K := fun i b => {k | K i b k}) (fun i b k hk => hK i b k hk)
    (l := (l:ℝ)) hi hb ⟨A, hA, rfl⟩ (Nat.cast_nonneg l) (by
      have := (preserves_iff_preserved (C := s.ilist) (u := u) hu ind (K := K i b)
        (Y := fun x => s.ilist.D (i+r) x ∧ s.ilist.LFace (i+2) A b l x)
        (fun k hk => ⟨(hK i b k hk).1, (hK i b k hk).2.trans hb'⟩)
        fun t ht => ⟨s.ilist.D_pos ht.1, s.ilist.D_le ht.1⟩).2 pres
      simp only [face] at this
      exact this)
  exact ⟨v, y, ⟨hv, hy⟩, e, fun x hx => (f x hx).trans (face x).symm⟩

/-- **The selection scheme for diameter edges holds in the standard model.** -/
theorem edgePasses_selection : SelectionOf ℕ fun C => C.EdgePasses := fun d X _ _ unb =>
  let ⟨s, h⟩ := exists_seq (A := X) (fun m => let ⟨x, hx, l⟩ := unb m; ⟨x, l.le, hx⟩) d
  ⟨s.ilist, ilist_edge s (by omega) fun _ _ _ h => h, fun i _ => h i⟩

end Samples.Edge
