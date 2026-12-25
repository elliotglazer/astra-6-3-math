import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Existence
import Simplex

/-! Lists satisfying the diameter-edge condition exist at every length, with
real simplices having the two prescribed lengths. -/

open Classical Module Set
open scoped Matrix

namespace Samples.Edge

/-- Every choice of rows is realized by a simplex with the two lengths. The
point numbered zero is an extra vertex. -/
theorem exists_realizes {d : ℕ} (C : Choice d) :
    ∃ (m : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin m)), Realizes C u ∧
      AffineIndependent ℝ fun x : Fin (2 * C.n d + 1) => u x := by
  let N := 2 * C.n d + 1
  have npos : (0:ℝ) < C.n d := by
    have := C.pos; have := C.n_mono (Nat.zero_le d) le_rfl; exact_mod_cast (by omega : 0 < C.n d)
  let g (x y : ℕ) : ℝ := if C.E y x ∨ C.E x y then 0 else 1 / (8 * C.n d)
  let M : Matrix (Fin N) (Fin N) ℝ := fun x y => if x = y then 1 / 2 else g x y
  have g0 : ∀ x y, ‖g x y‖ ≤ 1 / (8 * C.n d) := fun x y => by
    simp only [g]; split
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y => ?_
    show star (M y x) = M x y
    simp only [M, g, star_trivial, eq_comm (a := y) (b := x), or_comm (a := C.E x y)]
  have pos : M.PosDef := by
    rw [hM.posDef_iff_eigenvalues_pos]
    intro i
    have ev : Module.End.HasEigenvalue (Matrix.toLin' M) (hM.eigenvalues i) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := (hM.eigenvectorBasis i).ofLp) ⟨?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact hM.mulVec_eigenvectorBasis i
      · intro h
        exact hM.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball ev
    have sum : ∑ j ∈ Finset.univ.erase k, ‖M k j‖ ≤ 1 / 4 := by
      calc ∑ j ∈ Finset.univ.erase k, ‖M k j‖
          ≤ ∑ j ∈ Finset.univ.erase k, 1 / (8 * C.n d : ℝ) := Finset.sum_le_sum fun j hj => by
            have : M k j = g k j := ite_eq_right (Finset.ne_of_mem_erase hj).symm
            rw [this]; exact g0 _ _
        _ = 1 / 4 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin]
            simp only [N, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast; field_simp; norm_num
    rw [Metric.mem_closedBall, Real.dist_eq] at hk
    have : M k k = 1 / 2 := ite_eq_left rfl
    rw [this] at hk
    have := abs_le.1 (hk.trans sum)
    linarith
  obtain ⟨m, B, hB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 pos.posSemidef
  let v (x : Fin N) : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => B i x
  have hv : ∀ x y, inner ℝ (v x) (v y) = M x y := fun x y => by
    rw [hB, Matrix.sum_apply]
    simp only [v, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.vecMulVec_apply, mul_comm]
  have ind : LinearIndependent ℝ v := by
    refine Matrix.linearIndependent_of_posDef_gram (𝕜 := ℝ) ?_
    have : Matrix.gram ℝ v = M := Matrix.ext hv
    rw [this]; exact pos
  refine ⟨m, fun x => if h : x < N then v ⟨x, h⟩ else 0, fun x y hx l hy => ?_, ?_⟩
  swap
  · have : (fun x : Fin (2 * C.n d + 1) => if h : (x:ℕ) < N then v ⟨x, h⟩ else 0) = v :=
      funext fun x => dite_eq_left x.2
    rw [this]; exact ind.affineIndependent
  have hx' : x < N := by omega
  have hy' : y < N := by omega
  dsimp only
  rw [dite_eq_left hx', dite_eq_left hy', @norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, hv, hv, hv]
  have e1 : M ⟨x, hx'⟩ ⟨x, hx'⟩ = 1 / 2 := ite_eq_left rfl
  have e2 : M ⟨y, hy'⟩ ⟨y, hy'⟩ = 1 / 2 := ite_eq_left rfl
  have e3 : M ⟨x, hx'⟩ ⟨y, hy'⟩ = g x y := ite_eq_right fun h => by
    have := congrArg Fin.val h; dsimp only at this; omega
  have no : ¬C.E x y := fun h => by have := (C.E_lt h).2; omega
  rw [e1, e2, e3]
  simp only [g, no, or_false]
  split
  · norm_num
  · field_simp; ring

open Samples.Existence in
/-- The lists built from ordinals satisfy the condition for either tested
sample and for any target within `[1, b]`. -/
theorem seq_passes {d : ℕ} (s : Seq d) {W} (hW : s.Inv W) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : ℕ → V} (hu : Realizes s.choice u) {r : ℕ} (hr : 1 ≤ r)
    {K : ℕ → ℕ → Set ℕ} (hK : ∀ i b, K i b ⊆ full i b) : PassesFor W s.choice u r K := by
  intro i A b l hi hb hA hl pres
  have up : ∀ {i j x}, i ≤ j → s.choice.D i x → s.choice.D j x := fun h => s.choice.tables.mono_le h
  have mem : ∀ {i x}, i ≤ d → s.choice.D i x → s.φ x ∈ (s.S i).D := fun h k => ((s.D_iff h _).1 k).2
  have hb2 := up (j := i+2) (by omega) hb
  have ne : ∃ x, LiftedFace s.choice (i+2) A b l x := by
    have key : ∀ N : ℕ, ∃ m, s.choice.D (i+2) m ∧ ∀ z, s.choice.D (i+2) z → z ≤ N →
        (A z b : ℝ) - l * z ≤ A m b - l * m := by
      intro N
      induction N with
      | zero => exact ⟨1, s.choice.one_mem _, fun z hz h => by have := s.choice.D_pos hz; omega⟩
      | succ N ih =>
        obtain ⟨m, hm, h⟩ := ih
        by_cases k : s.choice.D (i+2) (N+1) ∧ (A m b : ℝ) - l * m < A (N+1) b - l * (N+1 : ℕ)
        · refine ⟨N+1, k.1, fun z hz e => ?_⟩
          rcases Nat.lt_or_eq_of_le e with e | e
          · exact (h z hz (by omega)).trans k.2.le
          · rw [e]
        · refine ⟨m, hm, fun z hz e => ?_⟩
          rcases Nat.lt_or_eq_of_le e with e | e
          · exact h z hz (by omega)
          · subst e; by_contra n; exact k ⟨hz, not_le.1 n⟩
    obtain ⟨m, hm, h⟩ := key (2 * s.choice.n d)
    exact ⟨m, hm, fun z hz => h z hz (s.choice.D_le hz)⟩
  -- a row equal to the face gives the edge
  have done : ∀ t ∈ (s.S (i+1)).D, (∀ x, s.choice.D (i+2) x →
      (E t (s.φ x) ↔ LiftedFace s.choice (i+2) A b l x)) →
      (∃ y, s.choice.D (i+1) y ∧ LiftedFace s.choice (i+2) A b l y) →
      ∃ v y, s.choice.D (i+1) v ∧ s.choice.D (i+1) y ∧ s.choice.E v y ∧
        ∀ x, s.choice.D (i+2) x → (s.choice.E v x ↔ LiftedFace s.choice (i+2) A b l x) := by
    rintro t ht r ⟨y, hy, fy⟩
    obtain ⟨v, dv, rfl⟩ := s.label (by omega) ht
    exact ⟨v, y, dv, hy, (s.E_iff (by omega) (by omega) dv hy).2 ((r y fy.1).2 fy),
      fun x hx => (s.E_iff (by omega) hi dv hx).trans (r x hx)⟩
  rcases hl.eq_or_lt with rfl | hl
  · -- no tilt: the face is a union of types
    obtain ⟨Θ, f⟩ := s.face hW hi hA hb2
    have f : ∀ x, LiftedFace s.choice (i+2) A b 0 x ↔ s.choice.D (i+2) x ∧ s.φ x ∈ X Θ (s.φ b) :=
      fun x => (face_iff _ x).trans (f x)
    have low : ∃ y, s.choice.D (i+1) y ∧ LiftedFace s.choice (i+2) A b 0 y := by
      obtain ⟨x, hx⟩ := ne
      obtain ⟨m, hm, mm, _⟩ := (s.good i).first _ (mem (by omega) hb) Θ ⟨_, ((f x).1 hx).2⟩
      obtain ⟨m, dm, rfl⟩ := s.label (by omega) hm
      exact ⟨m, dm, (f m).2 ⟨up (by omega) dm, mm⟩⟩
    rcases (s.good i).twins _ (mem (by omega) hb) _ (mem (by omega) hb) Θ with
      ⟨g, _, h⟩ | ⟨p, hp, q, hq, mp, mq, n, e, lp, lq⟩
    · obtain ⟨t, ht, r⟩ := (s.good i).bdd _ (mem (by omega) hb) Θ ⟨g, h⟩
      exact done t ht (fun x hx => (r _).trans ((f x).trans (and_iff_right hx)).symm) low
    · -- two labels with equal projections
      exfalso
      obtain ⟨p, dp, rfl⟩ := s.label (by omega) hp
      obtain ⟨q, dq, rfl⟩ := s.label (by omega) hq
      have bp := (s.lt_iff (by omega) (by omega) hb dp).1 lp
      have bq := (s.lt_iff (by omega) (by omega) hb dq).1 lq
      have hp2 : s.choice.D (i+2) p := up (by omega) dp
      have hq2 : s.choice.D (i+2) q := up (by omega) dq
      have dist : ∀ k, 1 ≤ k → k ≤ b → ‖u k - u p‖^2 = ‖u k - u q‖^2 := by
        intro k k1 kb
        rw [hu k p k1 (by omega) (s.choice.D_le dp), hu k q k1 (by omega) (s.choice.D_le dq)]
        have b1 := s.choice.D_le hb
        have hk : (1 ≤ k ∧ k ≤ 2 * s.N) := ⟨k1, kb.trans b1⟩
        have leb : s.φ k ≤ s.φ b := by
          by_contra h
          have := (s.φ_iff (s.choice.D_pos hb) b1 hk.1 hk.2).1 (not_le.1 h); omega
        have ek : ∀ t, b < t → t ≤ 2 * s.N → (s.choice.E t k ↔ E (s.φ t) (s.φ k)) := fun t h h' =>
          ⟨fun h => h.2, fun e => ⟨⟨k1, by omega, h'⟩, e⟩⟩
        simp only [ek p bp (s.choice.D_le dp), ek q bq (s.choice.D_le dq), e _ leb]
      have zero := (preserves_iff _ _ _).1 pres (u p - u q)
        (mem_dir ⟨up (by omega) dp, (f p).2 ⟨hp2, mp⟩⟩ ⟨up (by omega) dq, (f q).2 ⟨hq2, mq⟩⟩) (by
          rw [Submodule.mem_orthogonal]
          intro v hv
          refine Submodule.span_induction (p := fun v _ => inner ℝ v (u p - u q) = 0) ?_
            (inner_zero_left _) (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
            (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hv
          rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨k', hk', rfl⟩, rfl⟩
          have a := hK i b hk
          have a' := hK i b hk'
          dsimp only
          rw [vsub_eq_sub, inner_sub_right, inner_diff, inner_diff, dist k a.1 a.2,
            dist k' a'.1 a'.2, sub_self])
      have npos : (1:ℝ) ≤ s.choice.n d := by
        have := s.choice.pos; have := s.choice.n_mono (Nat.zero_le d) le_rfl
        exact_mod_cast (by omega : 1 ≤ s.choice.n d)
      have far : ∀ x y, 1 ≤ x → x < y → y ≤ 2 * s.choice.n d → u x - u y ≠ 0 := by
        intro x y h1 h2 h3 z
        have := hu x y h1 h2 h3
        rw [z, norm_zero] at this
        split at this
        · norm_num at this
        · have : 1 / (4 * s.choice.n d : ℝ) ≤ 1 / 4 := by
            apply one_div_le_one_div_of_le <;> linarith
          linarith
      rcases lt_trichotomy p q with h | h | h
      · exact far p q (s.choice.D_pos dp) h (s.choice.D_le dq) zero
      · exact n (congrArg _ h)
      · exact far q p (s.choice.D_pos dq) h (s.choice.D_le dp) (by rw [← neg_sub, zero, neg_zero])
  · -- positive tilt: the face consists of first members of types
    have fst : ∀ x, LiftedFace s.choice (i+2) A b l x → s.φ x ∈ firsts (d-(i+2)) (s.φ b) := by
      intro x hx
      obtain ⟨m, hm, mm, h⟩ := (s.good i).first _ (mem (by omega) hb)
        {typ (d-(i+2)) (s.φ x) (s.φ b)} ⟨_, rfl⟩
      obtain ⟨m, dm, rfl⟩ := s.label (by omega) hm
      have dm2 : s.choice.D (i+2) m := up (by omega) dm
      have e := hW hA hi m b x b dm2 hb2 hx.1 hb2 mm
      have le := hx.2 m dm2
      rw [e] at le
      have : (x:ℝ) ≤ m := by nlinarith
      have : x ≤ m := by exact_mod_cast this
      have : s.φ x ≤ s.φ m := (s.le_iff hi hi hx.1 dm2).2 this
      exact fun y hy => this.trans (h y hy)
    obtain ⟨t, ht, r⟩ := (s.good i).sub _ (mem (by omega) hb)
      {τ | ∃ y, LiftedFace s.choice (i+2) A b l y ∧ τ = typ (d-(i+2)) (s.φ y) (s.φ b)}
    refine done t ht (fun x hx => (r _).trans ⟨?_, fun h => ⟨⟨x, h, rfl⟩, fst x h⟩⟩) ?_
    · rintro ⟨⟨y, hy, e⟩, h⟩
      have := le_antisymm (h _ e.symm) (fst y hy _ e)
      exact s.inj hi hi hx hy.1 this ▸ hy
    · obtain ⟨x, hx⟩ := ne
      obtain ⟨m, hm, mm, h⟩ := (s.good i).first _ (mem (by omega) hb)
        {typ (d-(i+2)) (s.φ x) (s.φ b)} ⟨_, rfl⟩
      obtain ⟨m, dm, rfl⟩ := s.label (by omega) hm
      have : s.φ x = s.φ m := le_antisymm (fst x hx _ mm) (h _ rfl)
      exact ⟨m, dm, s.inj hi (by omega) hx.1 dm this ▸ hx⟩

open Samples.Existence in
/-- **Lists satisfying the diameter-edge condition exist** at every length, with
sizes in any unbounded set. One simplex serves both tested samples and all
targets within `[1, b]`. -/
theorem exists_list {A : ℕ → Prop} (hA : ∀ m, ∃ n ≥ m, A n) (d : ℕ) :
    ∃ (C : Choice d) (n : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ i ≤ d, A (C.n i) ∧ {x | C.Up i x}.ncard = C.n i) ∧ Realizes C u ∧
      (AffineIndependent ℝ fun x : Fin (2 * C.n d + 1) => u x) ∧
      ∀ r, 1 ≤ r → ∀ K : ℕ → ℕ → Set ℕ, (∀ i b, K i b ⊆ full i b) → Passes C u r K := by
  obtain ⟨s, h⟩ := exists_seq hA d
  obtain ⟨_, u, hu, ind⟩ := exists_realizes s.choice
  exact ⟨s.choice, _, u, fun i hi => ⟨h i, s.card hi⟩, hu, ind, fun r hr K hK => seq_passes s s.vis_typ hu hr hK⟩

theorem unbounded {r : ℕ} (hr : 1 ≤ r) {K : ∀ {d}, Choice d → ℕ → ℕ → Set ℕ}
    (hK : ∀ {d} (C : Choice d) i b, K C i b ⊆ full i b) : Unbounded r K := fun m =>
  let ⟨C, n, u, _, hu, _, h⟩ := exists_list (A := fun _ => True) (fun m => ⟨m, le_rfl, trivial⟩) m
  ⟨m, le_rfl, C, n, u, hu, h r hr (K C) (hK C)⟩

theorem unbounded_full : Unbounded 2 fun _ => full := unbounded (by omega) fun _ _ _ => subset_rfl
theorem unbounded_sampled {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : Unbounded r fun C => sampled C r m :=
  unbounded hr fun C _ _ _ hk => ⟨C.D_pos hk.1, hk.2⟩

end Samples.Edge
