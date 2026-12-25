import Existence
import OneMotion

/-! Lists passing the tests of the rule with one motion exist at every length,
and lists of unbounded length give models of set theory. The lists are those of
`Existence`, since tables with the origin also depend only on types. -/

namespace Samples.Existence
open Classical Ordinals

theorem typ_flip : ∀ {r x y x' y'}, typ r x y = typ r x' y' → typ r y x = typ r y' x'
  | 0, _, _, _, _, h => by
    have h1 := Prod.ext_iff.1 h
    have h2 := Prod.ext_iff.1 h1.2
    have h3 := Prod.ext_iff.1 h2.2
    exact Prod.ext h2.1 (Prod.ext h1.1 (Prod.ext h3.2 h3.1))
  | r+1, x, y, x', y', h => by
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    have half : ∀ {x y x' y' : O}, {p | ∃ z, p = (typ r x z, typ r z y)} = {p | ∃ z, p = (typ r x' z, typ r z y')} →
        {p | ∃ z, p = (typ r y z, typ r z x)} ⊆ {p | ∃ z, p = (typ r y' z, typ r z x')} := by
      rintro x y x' y' e _ ⟨z, rfl⟩
      have : (typ r x z, typ r z y) ∈ {p | ∃ z, p = (typ r x' z, typ r z y')} := e ▸ ⟨z, rfl⟩
      obtain ⟨w, e⟩ := this
      have e := Prod.mk.inj e
      exact ⟨w, Prod.ext (typ_flip e.2) (typ_flip e.1)⟩
    exact Prod.ext (typ_flip h1) (Set.Subset.antisymm (half h2) (half h2.symm))

/-- The type of a pair determines that of its first member. -/
theorem typ_diag : ∀ {r x y x' y'}, typ r x y = typ r x' y' → typ r x x = typ r x' x'
  | 0, x, y, x', y', h => by
    have e : ∀ x : O, typ 0 x x = (False, False, False, False) := fun x => by
      have : ¬E x x := fun h => lt_irrefl _ (long.E_lt h)
      have l : ¬x < x := lt_irrefl x
      exact Prod.ext (eq_false l) (Prod.ext (eq_false l) (Prod.ext (eq_false this) (eq_false this)))
    rw [e, e]
  | r+1, x, y, x', y', h => by
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    have half : ∀ {x y x' y' : O}, {p | ∃ z, p = (typ r x z, typ r z y)} = {p | ∃ z, p = (typ r x' z, typ r z y')} →
        {p | ∃ z, p = (typ r x z, typ r z x)} ⊆ {p | ∃ z, p = (typ r x' z, typ r z x')} := by
      rintro x y x' y' e _ ⟨z, rfl⟩
      have : (typ r x z, typ r z y) ∈ {p | ∃ z, p = (typ r x' z, typ r z y')} := e ▸ ⟨z, rfl⟩
      obtain ⟨w, e⟩ := this
      have e := Prod.mk.inj e
      exact ⟨w, Prod.ext e.1 (typ_flip e.1)⟩
    exact Prod.ext (typ_diag h1) (Set.Subset.antisymm (half h2) (half h2.symm))

namespace Seq
variable {d : ℕ} (s : Seq d)

/-- Tables depending only on types, including the row and column of the origin. -/
def Typed {α : Type*} (i : ℕ) (A : ℕ → ℕ → α) : Prop :=
  (∀ x y x' y', s.choice.D i x → s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
      typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → A x y = A x' y') ∧
    ∀ x x', s.choice.D i x → s.choice.D i x' → typ (d-i) (s.φ x) (s.φ x) = typ (d-i) (s.φ x') (s.φ x') →
      A x 0 = A x' 0 ∧ A 0 x = A 0 x'

/-- Squares of typed tables are typed at the previous sample. -/
theorem Typed.sq {s : Seq d} {α : Type*} [Add α] [PartialOrder α] {i} {A S : ℕ → ℕ → α} (hi : i < d)
    (h : s.Typed (i+1) A) (sp : ∀ x y, s.choice.D0 i x → s.choice.D0 i y →
      (∃ z, s.choice.D0 (i+1) z ∧ S x y = A x z + A z y) ∧
        ∀ z, s.choice.D0 (i+1) z → S x y ≤ A x z + A z y) : s.Typed i S := by
  have e : d - i = (d-(i+1)) + 1 := by omega
  have m : ∀ {x}, s.choice.D i x → s.choice.D (i+1) x := s.choice.D_mono
  -- a turn for one pair is copied to a pair of the same type
  have turn : ∀ {x y x' y' z'}, s.choice.D i x → s.choice.D i y → s.choice.D (i+1) z' →
      typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → ∃ z, s.choice.D (i+1) z ∧
        typ (d-(i+1)) (s.φ x) (s.φ z) = typ (d-(i+1)) (s.φ x') (s.φ z') ∧
        typ (d-(i+1)) (s.φ z) (s.φ y) = typ (d-(i+1)) (s.φ z') (s.φ y') := by
    intro x y x' y' z' hx hy _ t
    rw [e] at t
    have : (typ (d-(i+1)) (s.φ x') (s.φ z'), typ (d-(i+1)) (s.φ z') (s.φ y')) ∈
        (typ (d-(i+1)+1) (s.φ x) (s.φ y)).2 := by rw [t]; exact ⟨_, rfl⟩
    obtain ⟨w, ew⟩ := this
    obtain ⟨z, hz, z1, z2⟩ := (s.good i).wit _ ((s.D_iff hi.le x).1 hx).2 _
      ((s.D_iff hi.le y).1 hy).2 w
    obtain ⟨z, dz, rfl⟩ := s.label hi hz
    exact ⟨z, dz, z1.trans (Prod.ext_iff.1 ew).1.symm, z2.trans (Prod.ext_iff.1 ew).2.symm⟩
  have low : ∀ {x y x' y'}, typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') →
      typ (d-(i+1)) (s.φ x) (s.φ x) = typ (d-(i+1)) (s.φ x') (s.φ x') := fun t => by
    rw [e] at t; exact typ_diag (Prod.ext_iff.1 t).1
  have half : ∀ x y x' y', s.choice.D i x → s.choice.D i y → s.choice.D i x' → s.choice.D i y' →
      typ (d-i) (s.φ x) (s.φ y) = typ (d-i) (s.φ x') (s.φ y') → S x y ≤ S x' y' := by
    intro x y x' y' hx hy hx' hy' t
    obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' (.inr hx') (.inr hy')
    rcases hz' with rfl | hz'
    · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).1, ← (h.2 y y' (m hy) (m hy') (low (typ_flip t))).2]
      exact (sp x y (.inr hx) (.inr hy)).2 0 (.inl rfl)
    · obtain ⟨z, dz, z1, z2⟩ := turn hx hy hz' t
      rw [ez, ← h.1 x z x' z' (m hx) dz (m hx') hz' z1, ← h.1 z y z' y' dz (m hy) hz' (m hy') z2]
      exact (sp x y (.inr hx) (.inr hy)).2 z (.inr dz)
  have side : ∀ x x', s.choice.D i x → s.choice.D i x' →
      typ (d-i) (s.φ x) (s.φ x) = typ (d-i) (s.φ x') (s.φ x') → S x 0 ≤ S x' 0 ∧ S 0 x ≤ S 0 x' := by
    intro x x' hx hx' t
    constructor
    · obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' 0 (.inr hx') (.inl rfl)
      rcases hz' with rfl | hz'
      · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).1]
        exact (sp x 0 (.inr hx) (.inl rfl)).2 0 (.inl rfl)
      · obtain ⟨z, dz, z1, z2⟩ := turn hx hx hz' t
        rw [ez, ← h.1 x z x' z' (m hx) dz (m hx') hz' z1, ← (h.2 z z' dz hz' (typ_diag z2)).1]
        exact (sp x 0 (.inr hx) (.inl rfl)).2 z (.inr dz)
    · obtain ⟨⟨z', hz', ez⟩, _⟩ := sp 0 x' (.inl rfl) (.inr hx')
      rcases hz' with rfl | hz'
      · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).2]
        exact (sp 0 x (.inl rfl) (.inr hx)).2 0 (.inl rfl)
      · obtain ⟨z, dz, z1, z2⟩ := turn hx hx hz' t
        rw [ez, ← h.1 z x z' x' dz (m hx) hz' (m hx') z2, ← (h.2 z z' dz hz' (typ_diag z2)).2]
        exact (sp 0 x (.inl rfl) (.inr hx)).2 z (.inr dz)
  exact ⟨fun x y x' y' hx hy hx' hy' t => le_antisymm (half x y x' y' hx hy hx' hy' t)
    (half x' y' x y hx' hy' hx hy t.symm), fun x x' hx hx' t =>
      ⟨le_antisymm (side x x' hx hx' t).1 (side x' x hx' hx t.symm).1,
        le_antisymm (side x x' hx hx' t).2 (side x' x hx' hx t.symm).2⟩⟩

/-- Squares depend only on types, including the row and column of the origin. -/
theorem sq_typ {i A} (h : s.choice.Sq i A) :
    s.Typed i A := by
  induction h with
  | ext e _ ih =>
    refine ⟨fun x y x' y' hx hy hx' hy' t => ?_, fun x x' hx hx' t => ?_⟩
    · rw [← e x y (.inr hx) (.inr hy), ← e x' y' (.inr hx') (.inr hy')]
      exact ih.1 x y x' y' hx hy hx' hy' t
    · rw [← e x 0 (.inr hx) (.inl rfl), ← e x' 0 (.inr hx') (.inl rfl), ← e 0 x (.inl rfl) (.inr hx),
        ← e 0 x' (.inl rfl) (.inr hx')]
      exact ih.2 x x' hx hx' t
  | const c _ => exact ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | lt h =>
    refine ⟨s.vis_typ (.lt h) h, fun x x' hx hx' _ => ?_⟩
    have := s.choice.D_pos hx; have := s.choice.D_pos hx'
    dsimp only
    rw [bit_false (by omega : ¬x < 0), bit_false (by omega : ¬x' < 0), bit_true (by omega : 0 < x),
      bit_true (by omega : 0 < x')]
    exact ⟨rfl, rfl⟩
  | gt h =>
    refine ⟨s.vis_typ (.gt h) h, fun x x' hx hx' _ => ?_⟩
    have := s.choice.D_pos hx; have := s.choice.D_pos hx'
    dsimp only
    rw [bit_false (by omega : ¬x < 0), bit_false (by omega : ¬x' < 0), bit_true (by omega : 0 < x),
      bit_true (by omega : 0 < x')]
    exact ⟨rfl, rfl⟩
  | gram h =>
    refine ⟨fun x y x' y' hx hy hx' hy' t => ?_, fun x x' _ _ _ => by simp [Choice.gram]⟩
    have := s.choice.D_pos hx; have := s.choice.D_pos hx'
    have := s.choice.D_pos hy; have := s.choice.D_pos hy'
    unfold Choice.gram
    rw [ite_eq_right (by omega : ¬(x = 0 ∨ y = 0)), ite_eq_right (by omega : ¬(x' = 0 ∨ y' = 0))]
    exact s.vis_typ (.matrix h) h x y x' y' hx hy hx' hy' t
  | add _ _ h k =>
    refine ⟨fun x y x' y' hx hy hx' hy' t => ?_, fun x x' hx hx' t => ?_⟩
    · dsimp only
      rw [h.1 x y x' y' hx hy hx' hy' t, k.1 x y x' y' hx hy hx' hy' t]
    · have a := h.2 x x' hx hx' t
      have b := k.2 x x' hx hx' t
      dsimp only; rw [a.1, a.2, b.1, b.2]; exact ⟨rfl, rfl⟩
  | smul c _ h =>
    refine ⟨fun x y x' y' hx hy hx' hy' t => ?_, fun x x' hx hx' t => ?_⟩
    · dsimp only; rw [h.1 x y x' y' hx hy hx' hy' t]
    · have a := h.2 x x' hx hx' t
      dsimp only; rw [a.1, a.2]; exact ⟨rfl, rfl⟩
  | div c0 _ h =>
    exact ⟨fun x y x' y' hx hy hx' hy' t => mul_left_cancel₀ c0 (h.1 x y x' y' hx hy hx' hy' t),
      fun x x' hx hx' t => ⟨mul_left_cancel₀ c0 (h.2 x x' hx hx' t).1,
        mul_left_cancel₀ c0 (h.2 x x' hx hx' t).2⟩⟩
  | sq hi _ sp h => exact h.sq hi sp

theorem oneMotion (k : ℕ) : s.choice.OneMotion k := s.tests (fun h _ => (s.sq_typ h).1) k

end Seq

/-- **Lists for the rule with one motion exist** at every length, for every
delay, with sizes in any unbounded set. The same lists pass the six-vertex rule. -/
theorem exists_motion_list {A : ℕ → Prop} (hA : ∀ m, ∃ n ≥ m, A n) (d : ℕ) :
    ∃ C : Choice d, (∀ s, C.OneMotion s ∧ C.Passes s) ∧
      ∀ i ≤ d, A (C.n i) ∧ {x | C.Up i x}.ncard = C.n i :=
  let ⟨s, h⟩ := exists_seq hA d
  ⟨s.choice, fun k => ⟨s.oneMotion k, s.passes k⟩, fun i hi => ⟨h i, s.card hi⟩⟩

end Existence

/-- Lists passing the tests of the rule with one motion, at unbounded lengths. -/
def UnboundedMotion (s : ℕ) : Prop := ∀ m, ∃ d, m ≤ d ∧ ∃ C : Choice d, C.OneMotion s

theorem unbounded_motion (s : ℕ) : UnboundedMotion s := fun m =>
  let ⟨C, h, _⟩ := Existence.exists_motion_list (A := fun _ => True) (fun m => ⟨m, le_rfl, trivial⟩) m
  ⟨m, le_rfl, C, (h s).1⟩

theorem exists_motionChain {s : ℕ} (h : UnboundedMotion s) :
    ∃ U : Type, Nonempty (MotionChain U s) := by
  choose d long C hC using h
  let L : Lists := ⟨d, long, C⟩
  exact ⟨_, ⟨L.motionChain ultra hC⟩⟩

/-- For any delay the rule with one motion gives ZFC without Power Set. -/
theorem zfcMinus_of_motion_lists {s : ℕ} (h : UnboundedMotion s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFCminus mem :=
  let ⟨_, ⟨C⟩⟩ := exists_motionChain h
  ⟨_, _, C.toSetChain.zfcMinus⟩

/-- **One more sample gives ZFC also with one motion.** -/
theorem zfc_of_motion_lists {s : ℕ} (hs : 1 ≤ s) (h : UnboundedMotion s) :
    ∃ (M : Type) (mem : M → M → Prop), ZFC mem :=
  let ⟨_, ⟨C⟩⟩ := exists_motionChain h
  ⟨_, _, C.toSetChain.zfc hs⟩

end Samples
