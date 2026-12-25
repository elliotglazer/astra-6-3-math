import Motions

/-! Lists satisfying the Euclidean rule with one motion exist at every length. The
points attached to pairs are unit vectors, one for each type of pair. -/

open Classical Module
open scoped RealInnerProductSpace Matrix

namespace Samples.Motions
open Samples.Existence

/-- Matrices with a dominant constant diagonal are positive semidefinite. -/
theorem posSemidef_dominant {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} (hM : M.IsHermitian) {a b : ℝ}
    (diag : ∀ i, M i i = a) (off : ∀ i j, i ≠ j → |M i j| ≤ b) (b0 : 0 ≤ b)
    (h : Fintype.card κ * b ≤ a) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x => ?_
  rw [star_trivial]
  have term : ∀ i j, (if i = j then a * x i ^ 2 else 0) - b * ((x i ^ 2 + x j ^ 2) / 2) ≤
      x i * (M i j * x j) := fun i j => by
    by_cases e : i = j
    · subst e; rw [ite_eq_left rfl, diag]; nlinarith [mul_nonneg b0 (sq_nonneg (x i))]
    · rw [ite_eq_right e]
      have h1 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      have h2 : |x i * (M i j * x j)| ≤ b * ((x i ^ 2 + x j ^ 2) / 2) := by
        calc _ = |M i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ _ := mul_le_mul (off i j e) h1 (by positivity) b0
      linarith [(abs_le.1 h2).1]
  have sum : ∑ i, ∑ j, ((if i = j then a * x i ^ 2 else 0) - b * ((x i ^ 2 + x j ^ 2) / 2)) =
      (a - Fintype.card κ * b) * ∑ i, x i ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  calc (0:ℝ) ≤ (a - Fintype.card κ * b) * ∑ i, x i ^ 2 :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    _ ≤ ∑ i, ∑ j, x i * (M i j * x j) := by
        rw [← sum]; exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j
    _ = _ := by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Every choice of rows is realized by a simplex in the given dimension. -/
theorem exists_simplex {d : ℕ} (C : Choice d) : ∃ u : ℕ → Space C, IsSimplex C u := by
  let N := 2 * C.n d
  let M : Matrix (Fin N) (Fin N) ℝ := fun x y => (C.gram (x+1) (y+1) : ℝ)
  have sym : ∀ x y, C.gram x y = C.gram y x := fun x y => by
    unfold Choice.gram
    simp only [eq_comm (a := x) (b := y), or_comm (a := x = 0), or_comm (a := C.E y x)]
  have hM : M.PosSemidef := by
    refine posSemidef_dominant (a := 4 * C.n d) (b := 1) (Matrix.IsHermitian.ext fun x y => ?_)
      (fun x => ?_) (fun x y h => ?_) zero_le_one ?_
    · show star (M y x) = M x y
      simp only [M, star_trivial, sym]
    · simp only [M]; unfold Choice.gram
      rw [ite_eq_right (by omega), ite_eq_left rfl]; push_cast; ring
    · simp only [M]; unfold Choice.gram
      rw [ite_eq_right (by omega), ite_eq_right (fun e => h (Fin.ext (by omega))), bit_cast]
      split <;> simp
    · rw [Fintype.card_fin]; simp only [N]; push_cast
      have : (0:ℝ) ≤ C.n d := Nat.cast_nonneg _
      linarith
  obtain ⟨m, v, hv⟩ := Isometry.exists_vectors hM
  let S := Submodule.span ℝ (Set.range v)
  have rank : finrank ℝ S ≤ finrank ℝ (Space C) := by
    have : finrank ℝ S ≤ Fintype.card (Fin N) := finrank_range_le_card v
    rw [Fintype.card_fin] at this
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨φ⟩ := Isometry.exists_embedding rank
  let w (x : Fin N) : Space C := φ ⟨v x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hw : ∀ x y, ⟪w x, w y⟫ = M x y := fun x y => by
    simp only [w, φ.inner_map_map]; exact hv x y
  refine ⟨fun x => if h : 1 ≤ x ∧ x ≤ N then w ⟨x-1, by omega⟩ else 0, by simp, fun x y hx hy => ?_⟩
  by_cases x0 : x = 0
  · subst x0; simp [Choice.gram]
  by_cases y0 : y = 0
  · subst y0; simp [Choice.gram]
  rw [dite_eq_left ⟨by omega, hx⟩, dite_eq_left ⟨by omega, hy⟩, hw]
  simp only [M]
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]

variable {d : ℕ} (s : Seq d)

/-- The type of a pair of labels, recording the positions of the origin. -/
noncomputable def key (i x y : ℕ) : Prop × Prop × T (d-i) :=
  (x = 0, y = 0, if x = 0 then typ (d-i) (s.φ y) (s.φ y) else if y = 0 then typ (d-i) (s.φ x) (s.φ x)
    else typ (d-i) (s.φ x) (s.φ y))

/-- One pair of labels for each type. -/
noncomputable def rep (i : ℕ) (k : Prop × Prop × T (d-i)) :
    Fin (2 * s.choice.n d + 1) × Fin (2 * s.choice.n d + 1) :=
  if h : ∃ q : Fin (2 * s.choice.n d + 1) × Fin (2 * s.choice.n d + 1), key s i q.1 q.2 = k
  then h.choose else (0, 0)

/-- The coordinate used for a pair. -/
noncomputable def slot (i x y : ℕ) :
    Fin ((2 * s.choice.n d + 1) * (2 * s.choice.n d + 1)) := finProdFinEquiv (rep s i (key s i x y))

/-- Pairs of one type are sent to one unit vector. -/
noncomputable def points : Points fun _ => (2 * s.choice.n d + 1) * (2 * s.choice.n d + 1) :=
  fun i x y => EuclideanSpace.single (slot s i x y) 1

theorem slot_eq {i x y x' y'} (hx : s.choice.D0 i x) (hy : s.choice.D0 i y) (hx' : s.choice.D0 i x')
    (hy' : s.choice.D0 i y') : slot s i x y = slot s i x' y' ↔ key s i x y = key s i x' y' := by
  have r : ∀ {x y}, s.choice.D0 i x → s.choice.D0 i y →
      key s i (rep s i (key s i x y)).1 (rep s i (key s i x y)).2 = key s i x y := fun {x y} hx hy => by
    have h : ∃ q : Fin (2 * s.choice.n d + 1) × Fin (2 * s.choice.n d + 1),
        key s i q.1 q.2 = key s i x y :=
      ⟨(⟨x, Nat.lt_succ_iff.2 (D0_le hx)⟩, ⟨y, Nat.lt_succ_iff.2 (D0_le hy)⟩), rfl⟩
    unfold rep; rw [dite_eq_left h]; exact h.choose_spec
  constructor
  · intro h
    have h := finProdFinEquiv.injective h
    rw [← r hx hy, h, r hx' hy']
  · intro h; unfold slot; rw [h]

/-- Typed tables are the functions of the key. -/
theorem typed_iff {i} {A : ℕ → ℕ → ℝ} : s.Typed i A ↔ ∀ x y x' y', s.choice.D0 i x → s.choice.D0 i y →
    s.choice.D0 i x' → s.choice.D0 i y' → key s i x y = key s i x' y' → A x y = A x' y' := by
  have p : ∀ {x}, s.choice.D i x → x ≠ 0 := fun h => by have := s.choice.D_pos h; omega
  constructor
  · rintro ⟨h, k⟩ x y x' y' hx hy hx' hy' e
    have e1 := (Prod.ext_iff.1 e).1
    have e2 := (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1
    have e3 := (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2
    simp only [key] at e1 e2 e3
    rcases hx with rfl | hx <;> rcases hx' with rfl | hx'
    · rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
      · rfl
      · exact (p hy' (e2.mp rfl)).elim
      · exact (p hy (e2.mpr rfl)).elim
      · simp only [ite_true] at e3; exact (k y y' hy hy' e3).2
    · exact (p hx' (e1.mp rfl)).elim
    · exact (p hx (e1.mpr rfl)).elim
    · rw [ite_eq_right (p hx), ite_eq_right (p hx')] at e3
      rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
      · simp only [ite_true] at e3; exact (k x x' hx hx' e3).1
      · exact (p hy' (e2.mp rfl)).elim
      · exact (p hy (e2.mpr rfl)).elim
      · rw [ite_eq_right (p hy), ite_eq_right (p hy')] at e3
        exact h x y x' y' hx hy hx' hy' e3
  · intro h
    refine ⟨fun x y x' y' hx hy hx' hy' t => h x y x' y' (.inr hx) (.inr hy) (.inr hx') (.inr hy') ?_,
      fun x x' hx hx' t => ⟨h x 0 x' 0 (.inr hx) (.inl rfl) (.inr hx') (.inl rfl) ?_,
        h 0 x 0 x' (.inl rfl) (.inr hx) (.inl rfl) (.inr hx') ?_⟩⟩
    · simp [key, p hx, p hy, p hx', p hy', t]
    · simp [key, p hx, p hx', t]
    · simp [key, p hx, p hx', t]

/-- The visible tables are the typed ones. -/
theorem visible_iff {i} {A : ℕ → ℕ → ℝ} :
    Visible (C := s.choice) (points s) i A ↔ s.Typed i A := by
  rw [typed_iff]
  constructor
  · rintro ⟨f, hf⟩ x y x' y' hx hy hx' hy' e
    rw [hf x y hx hy, hf x' y' hx' hy']
    show f (EuclideanSpace.single (slot s i x y) 1) = f (EuclideanSpace.single (slot s i x' y') 1)
    rw [(slot_eq s hx hy hx' hy').2 e]
  · intro h
    let good j (q : ℕ × ℕ) : Prop := s.choice.D0 i q.1 ∧ s.choice.D0 i q.2 ∧ slot s i q.1 q.2 = j
    let w : EuclideanSpace ℝ (Fin ((2 * s.choice.n d + 1) * (2 * s.choice.n d + 1))) :=
      WithLp.toLp 2 fun j => if k : ∃ q, good j q then A k.choose.1 k.choose.2 else 0
    refine ⟨(innerSL ℝ w).toLinearMap.toAffineMap, fun x y hx hy => ?_⟩
    show A x y = ⟪w, EuclideanSpace.single (slot s i x y) 1⟫
    have k : ∃ q, good (slot s i x y) q := ⟨(x, y), hx, hy, rfl⟩
    have e : w (slot s i x y) = A k.choose.1 k.choose.2 := dite_eq_left k
    rw [EuclideanSpace.inner_single_right, e]
    obtain ⟨h1, h2, h3⟩ := k.choose_spec
    simpa using h x y _ _ hx hy h1 h2 ((slot_eq s hx hy h1 h2).1 h3.symm)

/-- A real table on labels has the order of an integral one that is a function of it. -/
theorem exists_rank {d : ℕ} (C : Choice d) (A : ℕ → ℕ → ℝ) : ∃ f : ℝ → ℤ, ∀ x y z w,
    x ≤ 2 * C.n d → y ≤ 2 * C.n d → z ≤ 2 * C.n d → w ≤ 2 * C.n d →
    (f (A x y) ≤ f (A z w) ↔ A x y ≤ A z w) := by
  let I := Finset.range (2 * C.n d + 1)
  let P := (I ×ˢ I).image fun q => A q.1 q.2
  have mem : ∀ {x y}, x ≤ 2 * C.n d → y ≤ 2 * C.n d → A x y ∈ P := fun {x y} hx hy =>
    Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩, rfl⟩
  refine ⟨fun r => ((P.filter (· < r)).card : ℤ), fun x y z w hx hy hz hw => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra n
    have n := not_le.1 n
    dsimp only at h
    have : (P.filter (· < A z w)).card < (P.filter (· < A x y)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨A z w, ?_, ?_⟩)
      · exact fun r hr => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2.trans n⟩
      · exact Finset.mem_filter.2 ⟨mem hz hw, n⟩
      · exact fun h => lt_irrefl _ (Finset.mem_filter.1 h).2
    omega
  · have : (P.filter (· < A x y)).card ≤ (P.filter (· < A z w)).card :=
      Finset.card_le_card fun r hr => Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hr).1, (Finset.mem_filter.1 hr).2.trans_le h⟩
    dsimp only; omega

/-- **The lists built from ordinals satisfy the Euclidean rule** for any simplex
with the prescribed Gram matrix and for any delay. -/
theorem seq_passes {u : ℕ → Space s.choice} (hu : IsSimplex s.choice u) (k : ℕ) :
    Passes s.choice k u (points s) := by
  -- integral tables depending on types on positive labels
  let W (i : ℕ) (A : ℕ → ℕ → ℤ) : Prop := i ≤ d → ∀ x y x' y',
    s.choice.D i x → s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
      typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → A x y = A x' y'
  have t : s.choice.Tests W k := s.tests (fun h => h) k
  have real : ∀ {i A}, s.choice.Sq i A → Visible (C := s.choice) (points s) i fun x y => (A x y : ℝ) :=
    fun h => by
      have := s.sq_typ h
      exact (visible_iff s).2 ⟨fun x y x' y' hx hy hx' hy' e => congrArg _ (this.1 x y x' y' hx hy hx' hy' e),
        fun x x' hx hx' e => ⟨congrArg _ (this.2 x x' hx hx' e).1, congrArg _ (this.2 x x' hx hx' e).2⟩⟩
  -- a visible table has the faces of an integral one
  have rank : ∀ {i A a}, s.choice.D i a → Visible (C := s.choice) (points s) (i+2) A →
      ∃ Z, W (i+2) Z ∧ Face s.choice (i+2) A a = s.choice.tables.Face (i+2) Z a := by
    intro i A a ha hA
    obtain ⟨f, hf⟩ := exists_rank s.choice A
    refine ⟨fun x y => f (A x y), fun _ x y x' y' hx hy hx' hy' e => ?_, funext fun x => propext ?_⟩
    · dsimp only; rw [((visible_iff s).1 hA).1 x y x' y' hx hy hx' hy' e]
    · exact and_congr_right fun hx => forall₂_congr fun z hz =>
        (hf z a x a (s.choice.D_le hz) (s.choice.D_le ha) (s.choice.D_le hx) (s.choice.D_le ha)).symm
  refine ⟨fun h => (real (.lt h)).ext fun x y _ _ => bit_cast _,
    fun h => (real (.gt h)).ext fun x y _ _ => bit_cast _,
    fun h => (real (.gram h)).ext fun x y hx hy => (hu.inner x y (D0_le hx) (D0_le hy)).symm,
    fun hi => (path_iff hu).2 fun A S hA hS => ?_, fun hi ha hA => ?_, fun hi ha hA => ?_, t.empty,
    fun {i A a} hi ha hA ab Y hY six => ?_⟩
  · refine (visible_iff s).2 (((visible_iff s).1 hA).sq hi fun x y hx hy => ?_)
    exact ⟨(hS x y hx hy).1, fun z hz => (hS x y hx hy).2 ⟨z, hz, rfl⟩⟩
  · obtain ⟨Z, hZ, e⟩ := rank ha hA; rw [e]; exact t.first hi ha hZ
  · obtain ⟨Z, hZ, e⟩ := rank ha hA; rw [e]; exact t.row hi ha hZ
  · obtain ⟨Z, hZ, e⟩ := rank ha hA
    rw [e] at ab hY ⊢
    let K := (List.range (2 * s.choice.n d + 1)).filter fun x => decide (x ∈ Below s.choice i k)
    have hK : ∀ x, x ∈ K ↔ x ∈ Below s.choice i k := fun x => by
      simp only [K, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact and_iff_right_of_imp fun h => Nat.lt_succ_iff.2 (s.choice.D_le h.1)
    refine t.six hi ha hZ ab K Y.toList Y.nodup_toList hK (fun t => Finset.mem_toList.trans (hY t))
      ((six_iff Y.nodup_toList).2 ?_)
    rw [Finset.toList_toFinset, show {x | x ∈ K} = Below s.choice i k from Set.ext hK]
    exact (sixPoints_iff hu below_pos (fun t ht => s.choice.D_le ((hY t).1 ht).1)
      fun t ht x ⟨_, c, hc, l⟩ => l.trans_lt (ab t ((hY t).1 ht).2 c hc)).1 six

/-- **Lists satisfying the Euclidean rule exist** at every length, with sizes in
any unbounded set. One simplex and one choice of points serve all delays. -/
theorem exists_list {A : ℕ → Prop} (hA : ∀ m, ∃ n ≥ m, A n) (d : ℕ) :
    ∃ (C : Choice d) (u : ℕ → Space C) (m : ℕ → ℕ) (p : Points m), IsSimplex C u ∧
      (∀ k, Passes C k u p) ∧ ∀ i ≤ d, A (C.n i) ∧ {x | C.Up i x}.ncard = C.n i :=
  let ⟨s, h⟩ := exists_seq hA d
  let ⟨u, hu⟩ := exists_simplex s.choice
  ⟨s.choice, u, _, points s, hu, seq_passes s hu, fun i hi => ⟨h i, s.card hi⟩⟩

theorem unbounded (k : ℕ) : Unbounded k := fun m =>
  let ⟨C, u, n, p, hu, h, _⟩ := exists_list (A := fun _ => True) (fun m => ⟨m, le_rfl, trivial⟩) m
  ⟨m, le_rfl, C, u, n, p, hu, h k⟩

end Samples.Motions
