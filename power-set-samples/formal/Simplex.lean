import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Compactness

/-! The diameter-edge condition in Euclidean space, with the two prescribed
lengths. It implies the combinatorial conditions used for `EdgeChain`. -/

open Classical Module

namespace Samples.Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The span of differences of the points with labels in `Y`. -/
noncomputable abbrev Dir (u : ℕ → V) (Y : Set ℕ) : Submodule ℝ V := vectorSpan ℝ (u '' Y)

/-- Orthogonal projection onto the affine span of the points in `K` preserves
the dimension of the hull of the points in `Y`. The linear part suffices. -/
def Preserves (u : ℕ → V) (K Y : Set ℕ) : Prop :=
  finrank ℝ ((Dir u Y).map (Dir u K).starProjection.toLinearMap) = finrank ℝ (Dir u Y)

theorem preserves_iff (u : ℕ → V) (K Y : Set ℕ) :
    Preserves u K Y ↔ ∀ w ∈ Dir u Y, w ∈ (Dir u K)ᗮ → w = 0 := by
  let f := (Dir u K).starProjection.toLinearMap.domRestrict (Dir u Y)
  have r : LinearMap.range f = (Dir u Y).map (Dir u K).starProjection.toLinearMap := by
    ext x; simp [f, Submodule.mem_map]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [r] at h
  have k : Preserves u K Y ↔ LinearMap.ker f = ⊥ := by
    rw [← Submodule.finrank_eq_zero]; unfold Preserves; omega
  rw [k, LinearMap.ker_eq_bot']
  constructor
  · intro h w hw hp
    have := h ⟨w, hw⟩ ((Submodule.starProjection_apply_eq_zero_iff _).2 hp)
    exact congrArg Subtype.val this
  · rintro h ⟨w, hw⟩ e
    exact Subtype.ext (h w hw ((Submodule.starProjection_apply_eq_zero_iff _).1 e))

omit [FiniteDimensional ℝ V] in
theorem mem_dir {u : ℕ → V} {Y : Set ℕ} {x y} (hx : x ∈ Y) (hy : y ∈ Y) : u x - u y ∈ Dir u Y :=
  vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem u hx) (Set.mem_image_of_mem u hy)

omit [FiniteDimensional ℝ V] in
/-- Differences of points are combinations with coefficients of sum zero. -/
theorem dir_comb {u : ℕ → V} (Y : Finset ℕ) {w : V} (h : w ∈ Dir u (Y : Set ℕ)) :
    ∃ μ : ℕ → ℝ, ∑ t ∈ Y, μ t = 0 ∧ w = ∑ t ∈ Y, μ t • u t := by
  refine Submodule.span_induction (p := fun w _ => ∃ μ : ℕ → ℝ, ∑ t ∈ Y, μ t = 0 ∧
    w = ∑ t ∈ Y, μ t • u t) ?_ ⟨fun _ => 0, by simp, by simp⟩ ?_ ?_ h
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    have hk : k ∈ Y := hk
    have hl : l ∈ Y := hl
    refine ⟨fun t => (if t = k then 1 else 0) - if t = l then 1 else 0, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, hk, hl]
    · simp [sub_smul, Finset.sum_sub_distrib, ite_smul, hk, hl]
  · rintro _ _ _ _ ⟨μ, a, rfl⟩ ⟨ν, b, rfl⟩
    exact ⟨fun t => μ t + ν t, by rw [Finset.sum_add_distrib, a, b, add_zero],
      by simp [add_smul, Finset.sum_add_distrib]⟩
  · rintro c _ _ ⟨μ, a, rfl⟩
    exact ⟨fun t => c * μ t, by rw [← Finset.mul_sum, a, mul_zero],
      by simp [Finset.smul_sum, mul_smul]⟩

/-- Distinct nested rows have only the zero relation, over the reals. -/
theorem independent {E : ℕ → ℕ → Prop} (Y : Finset ℕ) {L : ℕ → Prop} {μ : ℕ → ℝ}
    (s0 : ∑ t ∈ Y, μ t = 0) (sk : ∀ k, L k → ∑ t ∈ Y, (if E t k then μ t else 0) = 0)
    (nest : ∀ t ∈ Y, ∀ t' ∈ Y, t ≠ t' → (∃ k, L k ∧ ¬(E t k ↔ E t' k)) ∧
      ((∀ k, L k → E t k → E t' k) ∨ ∀ k, L k → E t' k → E t k)) :
    ∀ t ∈ Y, μ t = 0 := by
  by_contra bad
  push Not at bad
  obtain ⟨t, ht, n⟩ := bad
  let R (a b : ℕ) : Prop := ∀ k, L k → E a k → E b k
  have tr : ∀ a b c, R a b → R b c → R a c := fun a b c h k x hx e => k x hx (h x hx e)
  have tot : ∀ a ∈ Y, ∀ b ∈ Y, R a b ∨ R b a := by
    intro a ha b hb
    by_cases e : a = b
    · subst e; exact .inl fun _ _ h => h
    · exact (nest a ha b hb e).2
  let Z := Y.filter fun a => μ a ≠ 0
  have hZ : ∀ a, a ∈ Z ↔ a ∈ Y ∧ μ a ≠ 0 := fun a => Finset.mem_filter
  have max : ∀ W : Finset ℕ, W ⊆ Y → W.Nonempty → ∃ m ∈ W, ∀ a ∈ W, R a m := by
    intro W hW ne
    obtain ⟨m, hm, h⟩ := Cycle.exists_max tr W.toList (by simpa using ne.ne_empty)
      fun a ha b hb => tot a (hW (Finset.mem_toList.1 ha)) b (hW (Finset.mem_toList.1 hb))
    exact ⟨m, Finset.mem_toList.1 hm, fun a ha => h a (Finset.mem_toList.2 ha)⟩
  obtain ⟨m, hm, mm⟩ := max Z (Finset.filter_subset _ _) ⟨t, (hZ t).2 ⟨ht, n⟩⟩
  obtain ⟨my, m0⟩ := (hZ m).1 hm
  by_cases w : (Z.erase m).Nonempty
  · obtain ⟨m', hm', mm'⟩ := max (Z.erase m)
      ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) w
    obtain ⟨ne', hz'⟩ := Finset.mem_erase.1 hm'
    obtain ⟨⟨k, lk, d⟩, _⟩ := nest m my m' ((hZ m').1 hz').1 ne'.symm
    have em' : ¬E m' k := fun e => d ⟨fun _ => e, fun _ => mm m' hz' k lk e⟩
    have em : E m k := by by_contra e; exact d ⟨fun h => absurd h e, fun h => absurd h em'⟩
    have := sk k lk
    rw [Finset.sum_eq_single m (fun a ha n => ?_) (fun h => absurd my h), ite_eq_left em] at this
    · exact m0 this
    · by_cases e : E a k
      · by_cases z : μ a = 0
        · simp [z]
        · exact absurd (mm' a (Finset.mem_erase.2 ⟨n, (hZ a).2 ⟨ha, z⟩⟩) k lk e) em'
      · exact ite_eq_right e
  · rw [Finset.sum_eq_single m (fun a ha n => ?_) (fun h => absurd my h)] at s0
    · exact m0 s0
    · by_contra z; exact w ⟨a, Finset.mem_erase.2 ⟨n, (hZ a).2 ⟨ha, z⟩⟩⟩

variable {d : ℕ}

/-- Points `u 1, ..., u N` with squared distance `1` for incident labels and
`1 - 1/(2N)` for the others, where `N = 2 * n d`. They are the vertices of a
simplex, whose diameter edges are the incident pairs. -/
def Realizes (C : Choice d) (u : ℕ → V) : Prop := ∀ x y, 1 ≤ x → x < y → y ≤ 2 * C.n d →
  ‖u x - u y‖ ^ 2 = if C.E y x then 1 else 1 - 1 / (4 * C.n d : ℝ)

/-- The labels of the face maximizing `A(x, b) - l * x` on sample `j`. -/
def LiftedFace (C : Choice d) (j : ℕ) (A : ℕ → ℕ → ℤ) (b : ℕ) (l : ℝ) (x : ℕ) : Prop :=
  C.D j x ∧ ∀ z, C.D j z → (A z b : ℝ) - l * z ≤ A x b - l * x

/-- The diameter-edge condition for tables in the class `W`. Dimension is tested
on the part of the face in sample `i+r`, and `K i b` lists the vertices spanning
the target. -/
def PassesFor (W : ℕ → (ℕ → ℕ → ℤ) → Prop) (C : Choice d) (u : ℕ → V) (r : ℕ) (K : ℕ → ℕ → Set ℕ) : Prop :=
  ∀ {i A b} {l : ℝ}, i + 2 ≤ d → C.D i b → W (i+2) A → 0 ≤ l →
    Preserves u (K i b) {x | C.D (i+r) x ∧ LiftedFace C (i+2) A b l x} →
    ∃ v y, C.D (i+1) v ∧ C.D (i+1) y ∧ C.E v y ∧
      ∀ x, C.D (i+2) x → (C.E v x ↔ LiftedFace C (i+2) A b l x)

/-- **The diameter-edge condition.** -/
abbrev Passes (C : Choice d) (u : ℕ → V) (r : ℕ) (K : ℕ → ℕ → Set ℕ) : Prop := PassesFor C.Vis C u r K

/-- All labels through `b`. -/
def full (_ b : ℕ) : Set ℕ := {k | 1 ≤ k ∧ k ≤ b}
/-- The labels through `b` in the sample `m` stages after the tested part. -/
def sampled (C : Choice d) (r m : ℕ) (i b : ℕ) : Set ℕ := {k | C.D (i+r+m) k ∧ k ≤ b}

omit [FiniteDimensional ℝ V] in
theorem inner_diff (a b t : V) :
    inner ℝ (a - b) t = (‖a‖^2 - ‖b‖^2 + ‖b - t‖^2 - ‖a - t‖^2) / 2 := by
  rw [@norm_sub_sq_real V _ _ b t, @norm_sub_sq_real V _ _ a t, inner_sub_left]; ring

theorem face_iff (C : Choice d) {j A b} (x : ℕ) :
    LiftedFace C j A b 0 x ↔ C.tables.Face j A b x := by
  refine and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ => ?_
  simp

section
variable {C : Choice d} {u : ℕ → V} {r : ℕ} {K : ℕ → ℕ → Set ℕ}

theorem Passes.first (h : Passes C u r K) {i A b} (hi : i + 2 ≤ d) (hb : C.D i b)
    (hA : C.Vis (i+2) A) : ∃ m, C.D (i+1) m ∧ C.tables.Face (i+2) A b m ∧
      ∀ x, C.tables.Face (i+2) A b x → m ≤ x := by
  obtain ⟨m, hm, l⟩ := Choice.exists_least (P := C.tables.Face (i+2) A b) (fun x => (x : ℤ)) _
    (fun _ h => C.D_le h.1) (C.exists_face _ _ _)
  let c : ℝ := 1 / (2 * C.n d + 1)
  have p : (0:ℝ) < 2 * C.n d + 1 := by positivity
  have c0 : 0 < c := by positivity
  have small : ∀ z, C.D (i+2) z → c * z < 1 := fun z hz => by
    have : (z : ℝ) ≤ 2 * C.n d := by exact_mod_cast C.D_le hz
    rw [show c * z = z / (2 * C.n d + 1) by simp only [c]; ring, div_lt_one p]; linarith
  have only : ∀ x, LiftedFace C (i+2) A b c x ↔ x = m := by
    have best : ∀ z, C.D (i+2) z → z ≠ m → (A z b : ℝ) - c * z < A m b - c * m := by
      intro z hz n
      by_cases e : A z b = A m b
      · have fz : C.tables.Face (i+2) A b z := ⟨hz, fun w hw => e ▸ hm.2 w hw⟩
        have : m < z := by have := l z fz; omega
        have : (m:ℝ) < z := by exact_mod_cast this
        rw [e]; nlinarith
      · have : A z b + 1 ≤ A m b := by have := hm.2 z hz; omega
        have : (A z b : ℝ) + 1 ≤ A m b := by exact_mod_cast this
        have := small m hm.1
        have : 0 ≤ c * z := by positivity
        linarith
    intro x
    constructor
    · intro hx
      by_contra n
      exact absurd (hx.2 m hm.1) (not_le.2 (best x hx.1 n))
    · rintro rfl
      refine ⟨hm.1, fun z hz => ?_⟩
      by_cases n : z = x
      · rw [n]
      · exact (best z hz n).le
  obtain ⟨v, y, _, hy, e, r⟩ := h (l := c) hi hb hA c0.le ((preserves_iff _ _ _).2 fun w hw _ => by
    have : (u '' {x | C.D (i+r) x ∧ LiftedFace C (i+2) A b c x}).Subsingleton := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [(only x).1 hx.2, (only y).1 hy.2]
    rw [Dir, vectorSpan_of_subsingleton ℝ this] at hw
    exact hw)
  have := (only y).1 ((r y (C.D_mono hy)).1 e)
  exact ⟨m, this ▸ hy, hm, fun x hx => by have := l x hx; omega⟩

/-- The condition gives first occurrence and rows for faces within the anchor. -/
theorem Passes.basic {s} (h : Passes C u r K)
    (hK : ∀ i b, sampled C r (1+s) i b ⊆ K i b) : C.Basic where
  first hi hb hA _ := h.first hi hb hA
  row {i A b} hi hb hA _ low := by
    obtain ⟨v, _, hv, _, _, e⟩ := h (l := 0) hi hb hA le_rfl ((preserves_iff _ _ _).2 fun w hw o => by
      refine inner_self_eq_zero (𝕜 := ℝ).1 (Submodule.inner_right_of_mem_orthogonal ?_ o)
      refine vectorSpan_mono ℝ (Set.image_mono ?_) hw
      rintro x ⟨hx, fx⟩
      exact hK i b ⟨C.tables.mono_le (by omega) hx, low x ((face_iff C x).1 fx)⟩)
    exact ⟨v, hv, fun x hx => (e x hx).trans (face_iff C x)⟩

/-- **The triangular minor.** Nested distinct rows preserve dimension. -/
theorem Passes.cert {s} (hu : Realizes C u) (h : Passes C u r K)
    (hK : ∀ i b, sampled C r (1+s) i b ⊆ K i b) : C.EdgeCert r s := by
  intro i A b hi hb hA _ ⟨hY, h0, lb, nest⟩
  obtain ⟨v, _, hv, _, _, e⟩ := h (l := 0) hi hb hA le_rfl <| by
    rw [preserves_iff]
    intro w hw o
    let Y : Finset ℕ := (Finset.range (2 * C.n d + 1)).filter fun x =>
      C.D (i+r) x ∧ LiftedFace C (i+2) A b 0 x
    have mY : ∀ x, x ∈ Y ↔ C.D (i+r) x ∧ LiftedFace C (i+2) A b 0 x := fun x => by
      simp only [Y, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by have := C.D_le h.1; omega, h⟩⟩
    have eY : (Y : Set ℕ) = {x | C.D (i+r) x ∧ LiftedFace C (i+2) A b 0 x} := Set.ext mY
    rw [← eY] at hw
    obtain ⟨μ, m0, rfl⟩ := dir_comb Y hw
    have tY : ∀ t ∈ Y, C.D (i+r) t ∧ C.tables.Face (i+2) A b t := fun t ht =>
      ⟨((mY t).1 ht).1, (face_iff C t).1 ((mY t).1 ht).2⟩
    have npos : (0:ℝ) < C.n d := by
      have := C.pos; have := C.n_mono (Nat.zero_le d) le_rfl; exact_mod_cast (by omega : 0 < C.n d)
    have dist : ∀ t ∈ Y, ∀ k, 1 ≤ k → k ≤ b →
        ‖u k - u t‖^2 = if C.E t k then 1 else 1 - 1 / (4 * C.n d : ℝ) := fun t ht k k1 kb => by
      have := (C.E_lt (hY t (tY t ht))).2
      exact hu k t k1 (by omega) (C.D_le (tY t ht).1)
    have bK : b ∈ K i b := hK i b ⟨C.tables.mono_le (by omega) hb, le_rfl⟩
    have zero := independent (E := C.E) Y (L := fun k => C.D (i+r+1+s) k ∧ ¬h0 < k) m0 (by
      rintro k ⟨hk, lk⟩
      have kb : k ≤ b := by omega
      have kK : k ∈ K i b := hK i b ⟨by rw [← Nat.add_assoc]; exact hk, kb⟩
      have z := Submodule.inner_right_of_mem_orthogonal (mem_dir (u := u) kK bK) o
      rw [inner_sum] at z
      let δ : ℝ := 1 / (4 * C.n d)
      have δ0 : δ ≠ 0 := by positivity
      have term : ∀ t ∈ Y, inner ℝ (u k - u b) (μ t • u t) =
          μ t * ((‖u k‖^2 - ‖u b‖^2 + δ) / 2) - δ / 2 * (if C.E t k then μ t else 0) := by
        intro t ht
        rw [real_inner_smul_right, inner_diff, dist t ht k (C.D_pos hk) kb,
          dist t ht b (C.D_pos hb) le_rfl, ite_eq_left (hY t (tY t ht))]
        split <;> simp only [δ] <;> ring
      rw [Finset.sum_congr rfl term, Finset.sum_sub_distrib, ← Finset.sum_mul, m0, ← Finset.mul_sum,
        zero_mul, zero_sub, neg_eq_zero] at z
      exact (mul_eq_zero.1 z).resolve_left (by positivity)) (fun t ht t' ht' n => by
        obtain ⟨⟨k, hk, lk, d⟩, o⟩ := nest t t' (tY t ht) (tY t' ht') n
        exact ⟨⟨k, ⟨hk, lk⟩, d⟩, o.imp (fun o k hk => o k hk.1 hk.2) (fun o k hk => o k hk.1 hk.2)⟩)
    exact Finset.sum_eq_zero fun t ht => by rw [zero t ht, zero_smul]
  exact ⟨v, hv, fun x hx => (C.E_lt ((e x hx.1).2 ((face_iff C x).2 hx))).2⟩
end

/-- Lists of unbounded length satisfying the condition, with the target `K`. -/
def Unbounded (r : ℕ) (K : ∀ {d}, Choice d → ℕ → ℕ → Set ℕ) : Prop :=
  ∀ m, ∃ d, m ≤ d ∧ ∃ (C : Choice d) (n : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin n)),
    Realizes C u ∧ Passes C u r (K C)

theorem exists_chain {r s : ℕ} {K : ∀ {d}, Choice d → ℕ → ℕ → Set ℕ} (h : Unbounded r K)
    (hK : ∀ {d} (C : Choice d) i b, sampled C r (1+s) i b ⊆ K C i b) :
    ∃ U : Type, Nonempty (EdgeChain U r s) := by
  choose d long C n u hu hp using h
  let L : Lists := ⟨d, long, C⟩
  exact ⟨_, ⟨L.edgeChain ultra (fun k => Passes.basic (hp k) (hK (C k))) fun k => Passes.cert (hu k) (hp k) (hK (C k))⟩⟩

/-- Projection through the next sample gives ZFC without Power Set. -/
theorem zfcMinus_of_lists {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : Unbounded r fun C => sampled C r m) : ∃ (M : Type) (mem : M → M → Prop), ZFCminus mem := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨U, ⟨C⟩⟩ := exists_chain h fun _ _ _ => subset_rfl
  exact ⟨_, _, (C.toSetChain hr).zfcMinus⟩

/-- **Projection through the second sample after the tested one gives ZFC.** -/
theorem zfc_of_lists {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (h : Unbounded r fun C => sampled C r m) : ∃ (M : Type) (mem : M → M → Prop), ZFC mem := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  obtain ⟨U, ⟨C⟩⟩ := exists_chain h fun _ _ _ => subset_rfl
  exact ⟨_, _, (C.toSetChain hr).zfc (by omega)⟩

/-- **The full projection gives ZFC**, testing dimension on the whole face. -/
theorem zfc_of_full (h : Unbounded 2 fun _ => full) :
    ∃ (M : Type) (mem : M → M → Prop), ZFC mem := by
  obtain ⟨U, ⟨C⟩⟩ := exists_chain (s := 1) h fun C _ _ _ hk => ⟨C.D_pos hk.1, hk.2⟩
  exact ⟨_, _, (C.toSetChain (by omega)).zfc le_rfl⟩

end Samples.Edge
