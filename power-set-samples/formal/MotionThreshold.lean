import MotionArithmetic
import MotionExistence
import ArithmeticStandard
import EdgeThreshold

/-! **The schemes for one motion prove exactly the arithmetic of ZFC**, or of ZFC
without Power Set if there is no delay. The lists are those of the six-vertex
rule. Tables with the origin depend only on types too. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

section
variable {O : Type v} [LinearOrder O] {E : O → O → Prop}

theorem typ_flip : ∀ {r x y x' y'}, typ E r x y = typ E r x' y' → typ E r y x = typ E r y' x'
  | 0, _, _, _, _, h => by
    have h1 := Prod.ext_iff.1 h
    have h2 := Prod.ext_iff.1 h1.2
    have h3 := Prod.ext_iff.1 h2.2
    exact Prod.ext h2.1 (Prod.ext h1.1 (Prod.ext h3.2 h3.1))
  | r+1, x, y, x', y', h => by
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    have half : ∀ {x y x' y' : O}, (typ E (r+1) x y).2 = (typ E (r+1) x' y').2 →
        (typ E (r+1) y x).2 ⊆ (typ E (r+1) y' x').2 := by
      rintro x y x' y' e _ ⟨z, _, rfl⟩
      have : (typ E r x z, typ E r z y) ∈ (typ E (r+1) x' y').2 := e ▸ ⟨z, trivial, rfl⟩
      obtain ⟨w, _, e⟩ := this
      have e := Prod.mk.inj e
      exact ⟨w, trivial, Prod.ext (typ_flip e.2) (typ_flip e.1)⟩
    exact Prod.ext (typ_flip h1) (Set.Subset.antisymm (half h2) (half h2.symm))

/-- The type of a pair determines that of its first member. -/
theorem typ_diag (irr : ∀ x, ¬E x x) : ∀ {r x y x' y'}, typ E r x y = typ E r x' y' → typ E r x x = typ E r x' x'
  | 0, x, y, x', y', h => by
    have e : ∀ x : O, typ E 0 x x = (False, False, False, False) := fun x =>
      Prod.ext (eq_false (lt_irrefl x)) (Prod.ext (eq_false (lt_irrefl x)) (Prod.ext (eq_false (irr x)) (eq_false (irr x))))
    rw [e, e]
  | r+1, x, y, x', y', h => by
    have h1 := (Prod.ext_iff.1 h).1
    have h2 := (Prod.ext_iff.1 h).2
    have half : ∀ {x y x' y' : O}, (typ E (r+1) x y).2 = (typ E (r+1) x' y').2 →
        (typ E (r+1) x x).2 ⊆ (typ E (r+1) x' x').2 := by
      rintro x y x' y' e _ ⟨z, _, rfl⟩
      have : (typ E r x z, typ E r z y) ∈ (typ E (r+1) x' y').2 := e ▸ ⟨z, trivial, rfl⟩
      obtain ⟨w, _, e⟩ := this
      have e := Prod.mk.inj e
      exact ⟨w, trivial, Prod.ext e.1 (typ_flip e.1)⟩
    exact Prod.ext (typ_diag irr h1) (Set.Subset.antisymm (half h2) (half h2.symm))
end

namespace Shadow
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] [Peano N] {d : ℕ} {C : IList N d} {m : ℕ} {O : Type v} [LinearOrder O] (s : Shadow C m O)
include s

/-- Tables depending only on types, including the row and column of the origin. A
label and the origin always count as a pair with a member in the sample before. -/
def Typed (i : ℕ) (A : N → N → N) : Prop :=
  (∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' →
    C.D (i-1) x ∨ C.D (i-1) y → C.D (i-1) x' ∨ C.D (i-1) y' →
    typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → A x y = A x' y') ∧
  ∀ x x', C.D i x → C.D i x' → typ s.E (d-i) (s.φ x) (s.φ x) = typ s.E (d-i) (s.φ x') (s.φ x') →
    A x 0 = A x' 0 ∧ A 0 x = A 0 x'

/-- Squares of such tables are of this kind at the previous sample. -/
theorem typed_sq {i : ℕ} {A S : N → N → N} (hi : i < d) (h : s.Typed (i+1) A)
    (sp : ∀ x y, C.D0 i x → C.D0 i y → (∃ z, C.D0 (i+1) z ∧ S x y = A x z + A z y) ∧
      ∀ z, C.D0 (i+1) z → S x y ≤ A x z + A z y) : s.Typed i S := by
  have e : d - i = (d-(i+1)) + 1 := by omega
  have m : ∀ {x}, C.D i x → C.D (i+1) x := C.D_mono
  -- a turn for one pair is copied to a pair of the same type
  have turn : ∀ {x y x' y' z'}, C.D i x → C.D i y → C.D (i-1) x ∨ C.D (i-1) y →
      typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → ∃ z, C.D (i+1) z ∧
        typ s.E (d-(i+1)) (s.φ x) (s.φ z) = typ s.E (d-(i+1)) (s.φ x') (s.φ z') ∧
        typ s.E (d-(i+1)) (s.φ z) (s.φ y) = typ s.E (d-(i+1)) (s.φ z') (s.φ y') := by
    intro x y x' y' z' hx hy o t
    rw [e] at t
    have : (typ s.E (d-(i+1)) (s.φ x') (s.φ z'), typ s.E (d-(i+1)) (s.φ z') (s.φ y')) ∈
        (typ s.E (d-(i+1)+1) (s.φ x) (s.φ y)).2 := by rw [t]; exact ⟨_, trivial, rfl⟩
    obtain ⟨w, _, ew⟩ := this
    obtain ⟨z, hz, z1, z2⟩ := (s.base hi).wit _ _ (s.mem hi.le hx) (s.mem hi.le hy)
      (o.imp (s.mem (by omega)) (s.mem (by omega))) w
    obtain ⟨z, dz, rfl⟩ := s.label hi hz
    exact ⟨z, dz, (ty_down (by omega) z1).trans (Prod.ext_iff.1 ew).1.symm, (ty_down (by omega) z2).trans (Prod.ext_iff.1 ew).2.symm⟩
  -- for a label and the origin the first label serves as the other member
  have turn1 : ∀ {x x' z'}, C.D i x → typ s.E (d-i) (s.φ x) (s.φ x) = typ s.E (d-i) (s.φ x') (s.φ x') →
      ∃ z, C.D (i+1) z ∧ typ s.E (d-(i+1)) (s.φ x) (s.φ z) = typ s.E (d-(i+1)) (s.φ x') (s.φ z') := by
    intro x x' z' hx t
    rw [e] at t
    have : (typ s.E (d-(i+1)) (s.φ x') (s.φ z'), typ s.E (d-(i+1)) (s.φ z') (s.φ x')) ∈
        (typ s.E (d-(i+1)+1) (s.φ x) (s.φ x)).2 := by rw [t]; exact ⟨_, trivial, rfl⟩
    obtain ⟨w, _, ew⟩ := this
    obtain ⟨z, hz, z1, _⟩ := (s.base hi).wit _ _ (s.mem hi.le hx) (s.mem hi.le (C.one_mem i))
      (.inr (s.mem (by omega) (C.one_mem (i-1)))) w
    obtain ⟨z, dz, rfl⟩ := s.label hi hz
    exact ⟨z, dz, (ty_down (by omega) z1).trans (Prod.ext_iff.1 ew).1.symm⟩
  have low : ∀ {x y x' y'}, typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') →
      typ s.E (d-(i+1)) (s.φ x) (s.φ x) = typ s.E (d-(i+1)) (s.φ x') (s.φ x') := fun t =>
    typ_diag s.irr (ty_down (by omega) t)
  have half : ∀ x y x' y', C.D i x → C.D i y → C.D i x' → C.D i y' → C.D (i-1) x ∨ C.D (i-1) y →
      typ s.E (d-i) (s.φ x) (s.φ y) = typ s.E (d-i) (s.φ x') (s.φ y') → S x y ≤ S x' y' := by
    intro x y x' y' hx hy hx' hy' o t
    obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' y' (.inr hx') (.inr hy')
    rcases hz' with rfl | hz'
    · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).1, ← (h.2 y y' (m hy) (m hy') (low (typ_flip t))).2]
      exact (sp x y (.inr hx) (.inr hy)).2 0 (.inl rfl)
    · obtain ⟨z, dz, z1, z2⟩ := turn (z' := z') hx hy o t
      rw [ez, ← h.1 x z x' z' (m hx) dz (m hx') hz' (.inl hx) (.inl hx') z1,
        ← h.1 z y z' y' dz (m hy) hz' (m hy') (.inr hy) (.inr hy') z2]
      exact (sp x y (.inr hx) (.inr hy)).2 z (.inr dz)
  have side : ∀ x x', C.D i x → C.D i x' → typ s.E (d-i) (s.φ x) (s.φ x) = typ s.E (d-i) (s.φ x') (s.φ x') →
      S x 0 ≤ S x' 0 ∧ S 0 x ≤ S 0 x' := by
    intro x x' hx hx' t
    constructor
    · obtain ⟨⟨z', hz', ez⟩, _⟩ := sp x' 0 (.inr hx') (.inl rfl)
      rcases hz' with rfl | hz'
      · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).1]
        exact (sp x 0 (.inr hx) (.inl rfl)).2 0 (.inl rfl)
      · obtain ⟨z, dz, z1⟩ := turn1 (z' := z') hx t
        rw [ez, ← h.1 x z x' z' (m hx) dz (m hx') hz' (.inl hx) (.inl hx') z1,
          ← (h.2 z z' dz hz' (typ_diag s.irr (typ_flip z1))).1]
        exact (sp x 0 (.inr hx) (.inl rfl)).2 z (.inr dz)
    · obtain ⟨⟨z', hz', ez⟩, _⟩ := sp 0 x' (.inl rfl) (.inr hx')
      rcases hz' with rfl | hz'
      · rw [ez, ← (h.2 x x' (m hx) (m hx') (low t)).2]
        exact (sp 0 x (.inl rfl) (.inr hx)).2 0 (.inl rfl)
      · obtain ⟨z, dz, z1⟩ := turn1 (z' := z') hx t
        rw [ez, ← h.1 z x z' x' dz (m hx) hz' (m hx') (.inr hx) (.inr hx') (typ_flip z1),
          ← (h.2 z z' dz hz' (typ_diag s.irr (typ_flip z1))).2]
        exact (sp 0 x (.inl rfl) (.inr hx)).2 z (.inr dz)
  exact ⟨fun x y x' y' hx hy hx' hy' o o' t => le_antisymm (half x y x' y' hx hy hx' hy' o t)
    (half x' y' x y hx' hy' hx hy o' t.symm), fun x x' hx hx' t =>
      ⟨le_antisymm (side x x' hx hx' t).1 (side x' x hx' hx t.symm).1,
        le_antisymm (side x x' hx hx' t).2 (side x' x hx' hx t.symm).2⟩⟩

theorem sq_typ {i A} (h : C.Sq i A) : i ≤ d → s.Typed i A := by
  have p0 : ∀ {i x}, C.D i x → 0 < x := fun h => pos_of_ne_zero (Peano.one_le.1 (C.D_pos h))
  induction h with
  | ext e _ ih =>
    intro hi
    refine ⟨fun x y x' y' hx hy hx' hy' o o' t => ?_, fun x x' hx hx' t => ?_⟩
    · rw [← e x y (.inr hx) (.inr hy), ← e x' y' (.inr hx') (.inr hy')]
      exact (ih hi).1 x y x' y' hx hy hx' hy' o o' t
    · rw [← e x 0 (.inr hx) (.inl rfl), ← e x' 0 (.inr hx') (.inl rfl), ← e 0 x (.inl rfl) (.inr hx),
        ← e 0 x' (.inl rfl) (.inr hx')]
      exact (ih hi).2 x x' hx hx' t
  | const c _ => exact fun _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | lt h =>
    exact fun hi => ⟨s.tab_typ (.lt h) hi, fun x x' hx hx' _ => by simp [ibit, p0 hx, p0 hx']⟩
  | gt h =>
    exact fun hi => ⟨s.tab_typ (.gt h) hi, fun x x' hx hx' _ => by simp [ibit, p0 hx, p0 hx']⟩
  | gram h =>
    refine fun hi => ⟨fun x y x' y' hx hy hx' hy' o o' t => ?_, fun x x' _ _ _ => by simp [IList.gram0]⟩
    simp only [IList.gram0, (p0 hx).ne', (p0 hy).ne', (p0 hx').ne', (p0 hy').ne', or_self, ite_false]
    exact s.tab_typ (.gram h) hi x y x' y' hx hy hx' hy' o o' t
  | add _ _ h k =>
    intro hi
    refine ⟨fun x y x' y' hx hy hx' hy' o o' t => ?_, fun x x' hx hx' t => ?_⟩
    · dsimp only
      rw [(h hi).1 x y x' y' hx hy hx' hy' o o' t, (k hi).1 x y x' y' hx hy hx' hy' o o' t]
    · have a := (h hi).2 x x' hx hx' t
      have b := (k hi).2 x x' hx hx' t
      dsimp only; rw [a.1, a.2, b.1, b.2]; exact ⟨rfl, rfl⟩
  | sub _ _ e h k =>
    intro hi
    refine ⟨fun x y x' y' hx hy hx' hy' o o' t => ?_, fun x x' hx hx' t => ⟨?_, ?_⟩⟩
    · have a := (h hi).1 x y x' y' hx hy hx' hy' o o' t
      rw [e x y (.inr hx) (.inr hy), e x' y' (.inr hx') (.inr hy'), (k hi).1 x y x' y' hx hy hx' hy' o o' t] at a
      exact add_left_cancel a
    · have a := ((h hi).2 x x' hx hx' t).1
      rw [e x 0 (.inr hx) (.inl rfl), e x' 0 (.inr hx') (.inl rfl), ((k hi).2 x x' hx hx' t).1] at a
      exact add_left_cancel a
    · have a := ((h hi).2 x x' hx hx' t).2
      rw [e 0 x (.inl rfl) (.inr hx), e 0 x' (.inl rfl) (.inr hx'), ((k hi).2 x x' hx hx' t).2] at a
      exact add_left_cancel a
  | mul c _ h =>
    intro hi
    refine ⟨fun x y x' y' hx hy hx' hy' o o' t => ?_, fun x x' hx hx' t => ?_⟩
    · dsimp only; rw [(h hi).1 x y x' y' hx hy hx' hy' o o' t]
    · have a := (h hi).2 x x' hx hx' t
      dsimp only; rw [a.1, a.2]; exact ⟨rfl, rfl⟩
  | div c0 _ h =>
    exact fun hi => ⟨fun x y x' y' hx hy hx' hy' o o' t => mul_left_cancel₀ c0 ((h hi).1 x y x' y' hx hy hx' hy' o o' t),
      fun x x' hx hx' t => ⟨mul_left_cancel₀ c0 ((h hi).2 x x' hx hx' t).1, mul_left_cancel₀ c0 ((h hi).2 x x' hx hx' t).2⟩⟩
  | sum b _ _ _ e h =>
    exact fun hi => ⟨fun x y x' y' hx hy hx' hy' o o' t => (e x y (.inr hx) (.inr hy)).unique (e x' y' (.inr hx') (.inr hy'))
      fun k hk => (h k hk hi).1 x y x' y' hx hy hx' hy' o o' t, fun x x' hx hx' t =>
      ⟨(e x 0 (.inr hx) (.inl rfl)).unique (e x' 0 (.inr hx') (.inl rfl)) fun k hk => ((h k hk hi).2 x x' hx hx' t).1,
        (e 0 x (.inl rfl) (.inr hx)).unique (e 0 x' (.inl rfl) (.inr hx')) fun k hk => ((h k hk hi).2 x x' hx hx' t).2⟩⟩
  | sq hi _ sp h => exact fun _ => s.typed_sq hi (h hi) sp

/-- **Such lists pass the rule with one motion.** -/
theorem oneMotion : C.OneMotion m := s.tests fun h hi => (s.sq_typ h hi).1
end Shadow

/-! ### The comparison -/
universe u

/-- **The eventual scheme for one motion holds at the natural numbers of every
model of ZF**, for every delay. -/
theorem motion_eventual (M : Type u) [Uni M] [Uni.Power M] (m : ℕ) : EventualOf (Om M) fun C => C.OneMotion m :=
  (eventual_shadow M m).mono fun _ ⟨s⟩ => s.oneMotion

/-- Without Power Set this holds for the rule without delay. -/
theorem motion_eventual_minus (M : Type u) [Uni M] : EventualOf (Om M) fun C => C.OneMotion 0 :=
  (eventual_shadow_minus M).mono fun _ ⟨s⟩ => s.oneMotion

/-- **The rule with one motion and positive delay has exactly the arithmetic
consequences of ZFC.** -/
theorem motion_iff_zfc {s : ℕ} (hs : 1 ≤ s) (σ : ArFml Empty 0) :
    RuleProves.{u} (fun C => C.OneMotion s) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (motion_eventual M s).selection),
    fun h _ _ _ _ _ _ k => motion_zfc_arithmetic hs k h⟩

theorem motion_eventual_iff_zfc {s : ℕ} (hs : 1 ≤ s) (σ : ArFml Empty 0) :
    RuleEventually.{u} (fun C => C.OneMotion s) σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    haveI : Uni.Power M := ⟨ax.powerSet⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (motion_eventual M s)),
    fun h => .of_proves ((motion_iff_zfc hs σ).2 h)⟩

/-- **Without delay it has exactly those of ZFC without Power Set.** -/
theorem motion_iff_zfcMinus (σ : ArFml Empty 0) :
    RuleProves.{u} (fun C => C.OneMotion 0) σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (motion_eventual_minus M).selection),
    fun h _ _ _ _ _ _ k => motion_zfcMinus_arithmetic k h⟩

theorem motion_eventual_iff_zfcMinus (σ : ArFml Empty 0) :
    RuleEventually.{u} (fun C => C.OneMotion 0) σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax =>
    letI : Uni M := ⟨mem, ax.toZFminus⟩
    (Om.omega_iff (M := M) σ).2 (h (Om M) (motion_eventual_minus M)),
    fun h => .of_proves ((motion_iff_zfcMinus σ).2 h)⟩

end Samples
