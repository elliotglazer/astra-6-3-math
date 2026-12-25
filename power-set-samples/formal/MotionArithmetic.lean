import Origin
import ArithmeticStrength

/-! The rule with one motion inside a model of Peano arithmetic, in terms of
squares of the Gram table with the origin, and the lower bounds on the arithmetic
of its schemes. The origin is the number `0`. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N]

namespace IList
variable {d : ℕ} (C : IList N d)

/-- Sample `i` with the origin `0`. -/
def D0 (i : ℕ) (x : N) : Prop := x = 0 ∨ C.D i x

/-- The Gram table, extended by zero. -/
noncomputable def gram0 (x y : N) : N := if x = 0 ∨ y = 0 then 0 else C.gram x y

/-- The nonnegative tables with values in `N` in the least spaces on samples with
the origin, closed under linear operations and squares from the next sample. Sums
of definable families may have any number of terms in `N`. -/
inductive Sq (C : IList N d) : ℕ → (N → N → N) → Prop
  | ext {i A B} : (∀ x y, C.D0 i x → C.D0 i y → A x y = B x y) → Sq C i A → Sq C i B
  | const {i} (c : N) : i ≤ d → Sq C i fun _ _ => c
  | lt {i} : i ≤ d → Sq C i fun x y => ibit N (x < y)
  | gt {i} : i ≤ d → Sq C i fun x y => ibit N (y < x)
  | gram {i} : i ≤ d → Sq C i C.gram0
  | add {i A B} : Sq C i A → Sq C i B → Sq C i fun x y => A x y + B x y
  | sub {i A B T} : Sq C i A → Sq C i B →
      (∀ x y, C.D0 i x → C.D0 i y → A x y = B x y + T x y) → Sq C i T
  | mul {i A} (c : N) : Sq C i A → Sq C i fun x y => c * A x y
  | div {i A} {c : N} : c ≠ 0 → Sq C i (fun x y => c * A x y) → Sq C i A
  | sum {i A T} (b : N) : i ≤ d → DT A → (∀ k < b, Sq C i (A k)) →
      (∀ x y, C.D0 i x → C.D0 i y → IsSum b (fun k => A k x y) (T x y)) → Sq C i T
  | sq {i A T} : i < d → Sq C (i+1) A →
      (∀ x y, C.D0 i x → C.D0 i y → (∃ z, C.D0 (i+1) z ∧ T x y = A x z + A z y) ∧
        ∀ z, C.D0 (i+1) z → T x y ≤ A x z + A z y) → Sq C i T

/-- **The rule with one motion in `N`.** The faces are those of columns at labels,
among labels. The origin occurs only in the tables. -/
abbrev OneMotion (s : ℕ) : Prop := C.Tests C.Sq s

/-- Spaces allowed by the rule with one motion, given by their nonnegative members
with values in `N`. -/
structure SqSpaces (W : ℕ → (N → N → N) → Prop) : Prop where
  ext : ∀ {i A B}, (∀ x y, C.D0 i x → C.D0 i y → A x y = B x y) → W i A → W i B
  const : ∀ {i} (c : N), i ≤ d → W i fun _ _ => c
  lt : ∀ {i}, i ≤ d → W i fun x y => ibit N (x < y)
  gt : ∀ {i}, i ≤ d → W i fun x y => ibit N (y < x)
  gram : ∀ {i}, i ≤ d → W i C.gram0
  add : ∀ {i A B}, W i A → W i B → W i fun x y => A x y + B x y
  sub : ∀ {i A B T}, W i A → W i B → (∀ x y, C.D0 i x → C.D0 i y → A x y = B x y + T x y) → W i T
  mul : ∀ {i A} (c : N), W i A → W i fun x y => c * A x y
  div : ∀ {i A} {c : N}, c ≠ 0 → W i (fun x y => c * A x y) → W i A
  sum : ∀ {i A T} (b : N), i ≤ d → DT A → (∀ k < b, W i (A k)) →
    (∀ x y, C.D0 i x → C.D0 i y → IsSum b (fun k => A k x y) (T x y)) → W i T
  sq : ∀ {i A T}, i < d → W (i+1) A →
    (∀ x y, C.D0 i x → C.D0 i y → (∃ z, C.D0 (i+1) z ∧ T x y = A x z + A z y) ∧
      ∀ z, C.D0 (i+1) z → T x y ≤ A x z + A z y) → W i T

variable {C}

theorem SqSpaces.least {W : ℕ → (N → N → N) → Prop} (h : C.SqSpaces W) {i A} (t : C.Sq i A) : W i A := by
  induction t with
  | ext e _ a => exact h.ext e a
  | const c hi => exact h.const c hi
  | lt hi => exact h.lt hi
  | gt hi => exact h.gt hi
  | gram hi => exact h.gram hi
  | add _ _ a b => exact h.add a b
  | sub _ _ e a b => exact h.sub a b e
  | mul c _ a => exact h.mul c a
  | div c0 _ a => exact h.div c0 a
  | sum b hi dA _ e a => exact h.sum b hi dA a e
  | sq hi _ sp a => exact h.sq hi a sp

/-- The rule asks for any spaces at all, as in the paper. -/
theorem oneMotion_iff {s : ℕ} : C.OneMotion s ↔ ∃ W, C.SqSpaces W ∧ C.Tests W s :=
  ⟨fun h => ⟨_, ⟨.ext, .const, .lt, .gt, .gram, .add, .sub, .mul, .div, .sum, .sq⟩, h⟩, fun ⟨_, sp, h⟩ =>
    ⟨fun hi ha t => h.first hi ha (sp.least t), fun hi ha t => h.row hi ha (sp.least t), h.empty,
      fun hi ha t => h.six hi ha (sp.least t)⟩⟩

theorem D0_mono {i x} (h : C.D0 i x) : C.D0 (i+1) x := h.imp id D_mono
theorem def_D0 (i : ℕ) : D1 (C.D0 i) := by
  have := def_D (C := C) i
  show Dfn fun e : Fin 1 → N => e 0 = 0 ∨ C.D i (e 0)
  ar

namespace Sq
variable {i : ℕ} {A : N → N → N}

theorem flip (h : C.Sq i A) : C.Sq i fun x y => A y x := by
  induction h with
  | ext e _ ih => exact .ext (fun x y hx hy => e y x hy hx) ih
  | const c h => exact .const c h
  | lt h => exact .gt h
  | gt h => exact .lt h
  | gram h =>
    refine .ext (fun x y _ _ => ?_) (.gram h)
    unfold gram0 IList.gram
    simp only [or_comm (a := x = 0), eq_comm (a := x) (b := y), or_comm (a := C.E y x)]
  | add _ _ h k => exact .add h k
  | sub _ _ e h k => exact .sub h k fun x y hx hy => e y x hy hx
  | mul c _ h => exact .mul c h
  | div c _ h => exact .div c h
  | @sum i A T b hi dA _ e h =>
    have dA : Dfn fun e : Fin 4 → N => A (e 0) (e 1) (e 2) = e 3 := dA
    exact .sum (A := fun k x y => A k y x) b hi
      ((dA.sub (a := ![fun e => e 0, fun e => e 2, fun e => e 1, fun e => e 3]) fun i => by
        fin_cases i <;> exact .var _).iff fun e => Iff.rfl) h fun x y hx hy => e y x hy hx
  | sq hi _ s h =>
    refine .sq hi h fun x y hx hy => ?_
    obtain ⟨⟨z, hz, e⟩, l⟩ := s y x hy hx
    exact ⟨⟨z, hz, e.trans (add_comm _ _)⟩, fun z hz => (l z hz).trans_eq (add_comm _ _)⟩

theorem ne (h : i ≤ d) : C.Sq i fun x y => ibit N (¬x = y) :=
  .ext (fun x y _ _ => by
    rcases lt_trichotomy x y with l | l | l
    · simp [ibit, l, l.ne, l.not_gt]
    · subst l; simp [ibit]
    · simp [ibit, l, l.ne', l.not_gt]) ((Sq.lt h).add (.gt h))
theorem eq (h : i ≤ d) : C.Sq i fun x y => ibit N (x = y) :=
  .sub (.const 1 h) (ne h) fun x y _ _ => by by_cases e : x = y <;> simp [ibit, e]

/-- A large off-diagonal cost forces the turn to an endpoint. -/
theorem ends (hi : i < d) (h : C.Sq (i+1) A) (k : C.Sq i A) {M : N} (b : ∀ x y, A x y ≤ M) :
    C.Sq i fun x y => min (A x x) (A y y) := by
  have s : C.Sq i fun x y => (A x y + 2 * M * ibit N (¬x = y)) + min (A x x) (A y y) := by
    refine .sq hi (h.add ((ne hi).mul (2*M))) fun x y hx hy => ?_
    have big : ∀ z, ¬x = z → ¬z = y → A x y + 2 * M * ibit N (¬x = y) + min (A x x) (A y y) ≤
        A x z + 2 * M * ibit N (¬x = z) + (A z y + 2 * M * ibit N (¬z = y)) := fun z h1 h2 => by
      have o : ibit N (¬x = y) ≤ 1 := by unfold ibit; split <;> simp
      simp only [ibit, h1, h2, not_false_eq_true, ite_true, mul_one]
      calc _ ≤ M + 2 * M * 1 + M := add_le_add (add_le_add (b _ _) (mul_le_mul_right o _)) ((min_le_left _ _).trans (b _ _))
        _ = 2 * M + 2 * M := by ring
        _ ≤ _ := add_le_add le_add_self le_add_self
    have e1 : A x x + 2 * M * ibit N (¬x = x) + (A x y + 2 * M * ibit N (¬x = y)) = A x y + 2 * M * ibit N (¬x = y) + A x x := by
      simp [ibit]; ring
    have e2 : A x y + 2 * M * ibit N (¬x = y) + (A y y + 2 * M * ibit N (¬y = y)) = A x y + 2 * M * ibit N (¬x = y) + A y y := by
      simp [ibit]
    constructor
    · rcases le_total (A x x) (A y y) with l | l
      · exact ⟨x, D0_mono hx, by rw [min_eq_left l, e1]⟩
      · exact ⟨y, D0_mono hy, by rw [min_eq_right l, e2]⟩
    · intro z _
      by_cases h1 : x = z
      · subst h1; rw [e1]; exact add_le_add_right (min_le_left _ _) _
      · by_cases h2 : z = y
        · subst h2; rw [e2]; exact add_le_add_right (min_le_right _ _) _
        · exact big z h1 h2
  exact .sub s (k.add ((ne hi.le).mul (2*M))) fun _ _ _ _ => rfl

theorem gram0_diag (x : N) : C.gram0 x x = if x = 0 then 0 else 4 * C.n d := by
  unfold gram0 IList.gram; simp
theorem four_pos : (4 * C.n d) ≠ 0 := mul_ne_zero (by norm_num) (n_pos le_rfl).ne'
theorem gram0_le [Peano N] (x y : N) : C.gram0 x y ≤ 4 * C.n d := by
  have o : 1 ≤ 4 * C.n d := Peano.one_le.2 four_pos
  unfold gram0 IList.gram ibit
  split
  · exact zero_le
  · split
    · exact le_rfl
    · split
      · exact o
      · exact zero_le

variable [Peano N]

/-- Both labels are positive. -/
theorem pos (h : i < d) : C.Sq i fun x y => ibit N (¬x = 0 ∧ ¬y = 0) :=
  .div (c := 4 * C.n d) four_pos (.ext (fun x y _ _ => by
    rw [gram0_diag, gram0_diag]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [ibit, hx, hy]) (ends h (.gram h) (.gram h.le) gram0_le))

/-- Both labels are the origin. -/
theorem orig (h : i < d) : C.Sq i fun x y => ibit N (x = 0 ∧ y = 0) := by
  choose T hT using fun x y => le_iff_exists_add.1 (gram0_le (C := C) x y)
  have t : ∀ {j}, j ≤ d → C.Sq j T := fun hj => .sub (.const (4 * C.n d) hj) (.gram hj) fun x y _ _ => hT x y
  have dg : ∀ x, T x x = if x = 0 then 4 * C.n d else 0 := fun x => by
    have := hT x x
    rw [gram0_diag] at this
    by_cases hx : x = 0
    · simpa [hx] using this.symm
    · simpa [hx] using this
  refine .div (c := 4 * C.n d) four_pos (.ext (fun x y _ _ => ?_) (ends h (t h) (t h.le) (M := 4 * C.n d)
    fun x y => by rw [hT x y]; exact le_add_self))
  rw [dg, dg]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [ibit, hx, hy]

/-- Different positive labels, neither in the row of the other. -/
theorem inc (h : i < d) : C.Sq i fun x y => ibit N ((¬x = 0 ∧ ¬y = 0) ∧ ¬x = y ∧ ¬(C.E x y ∨ C.E y x)) :=
  .sub (.gram h.le) (.mul (4 * C.n d) (.sub (T := fun x y => ibit N (x = y ∧ ¬x = 0)) (eq h.le) (orig h) fun x y _ _ => by
    by_cases e : x = y
    · subst e; by_cases hx : x = 0 <;> simp [ibit, hx]
    · have : ¬(x = 0 ∧ y = 0) := fun h => e (h.1.trans h.2.symm)
      simp [ibit, e, this])) fun x y _ _ => by
    unfold gram0 IList.gram
    by_cases hx : x = 0
    · subst hx; by_cases e : (0:N) = y <;> simp [ibit]
    · by_cases hy : y = 0
      · subst hy; simp [ibit, hx]
      · by_cases e : x = y
        · subst e; simp [ibit, hx]
        · simp [ibit, hx, hy, e, or_comm]
end Sq

theorem linear0 {i : ℕ} (hi : i ≤ d) : Linear (C.D0 i) (C.Sq i) := ⟨def_D0 i, fun c => .const c hi, .add, .sub⟩

variable [Peano N]

/-- Tables with standard values on the samples with the origin. -/
def origin (C : IList N d) : Origin C.level where
  o := 0
  o_lt h := Peano.one_le.1 (D_pos h) |> pos_of_ne_zero
  V i A := i ≤ d ∧ StdOn (C.D0 i) (C.Sq i) A
  ext e h := ⟨h.1, h.2.ext e⟩
  bdd h := let ⟨_, L, b, _⟩ := h; ⟨L, Int.natCast_nonneg _, b⟩
  flip {i A} h := by
    obtain ⟨hi, L, b, df, B, hB, e⟩ := h
    refine ⟨hi, L, fun x y hx hy => b y x hy hx, fun c => ?_, _, hB.flip, fun x y hx hy => e y x hy hx⟩
    have dc := df c
    exact (Dfn.of2 dc (.var 1) (.var 0)).iff fun e => and_congr_left fun _ => and_comm
  const c h := ⟨h, .const (linear0 h) c⟩
  add h k := ⟨h.1, .add (linear0 h.1) h.2 k.2⟩
  smul c h := ⟨h.1, .smul (linear0 h.1) c h.2⟩
  half {i A} h := by
    obtain ⟨hi, L, b, df, B, hB, e⟩ := h
    beta_reduce at b df e
    refine ⟨hi, L, fun x y hx hy => by have := b x y hx hy; omega, fun c => (df (2*c)).iff fun e =>
      and_congr_right fun _ => by omega, fun x y => ((A x y + L).toNat : N), ?_, fun _ _ _ _ => rfl⟩
    refine .div (c := 2) two_ne_zero (.ext (fun x y hx hy => ?_) (hB.add (.const (L : N) hi)))
    have := b x y hx hy
    rw [e x y hx hy, ← Nat.cast_add, ← Nat.cast_ofNat (R := N), ← Nat.cast_mul]; congr 1; omega
  lt h := ⟨h, .of_bit (by show Dfn fun e : Fin 2 → N => e 0 < e 1; ar) (linear0 h) (.lt h)⟩
  pos h := ⟨Nat.le_of_lt h, .of_bit (by show Dfn _; ar) (linear0 (Nat.le_of_lt h)) (.pos h)⟩
  orig h := ⟨Nat.le_of_lt h, .of_bit (by show Dfn _; ar) (linear0 (Nat.le_of_lt h)) (.orig h)⟩
  inc h := ⟨Nat.le_of_lt h, .of_bit (by
    have := C.def_E
    show Dfn fun e : Fin 2 → N => (¬e 0 = 0 ∧ ¬e 1 = 0) ∧ ¬e 0 = e 1 ∧ ¬(C.E (e 0) (e 1) ∨ C.E (e 1) (e 0))
    ar) (linear0 (Nat.le_of_lt h)) (.inc h)⟩
  sq h k sp := by
    obtain ⟨_, L, b, df, B, hB, e⟩ := k
    exact ⟨Nat.le_of_lt h, .prod (def_D0 _) (def_D0 _) D0_mono b b df df e e (.sq h hB) sp⟩

/-- Tables on labels have the faces of tables of the rule, at labels. -/
theorem motion_face {i A a} (h : C.origin.Pos i A) (ha : C.D i a) :
    ∃ B, C.Sq i B ∧ C.level.Face i A a = C.Face i B a := by
  obtain ⟨B, hB, e⟩ := StdOn.face h.2 (S' := C.D i) (fun _ h => .inr h) (.inr ha)
  refine ⟨B, hB, .trans (funext fun x => propext (and_congr_right fun hx => forall₂_congr fun z hz => ?_)) e⟩
  have n : ∀ {x}, C.D i x → ¬x = C.origin.o := fun h => Origin.ne (T := C.origin) h
  rw [Origin.ext0_pos (n hz) (n ha), Origin.ext0_pos (n hx) (n ha)]

theorem def_motion_face {i A a} (h : C.origin.Pos i A) (ha : C.D i a) : D1 (C.level.Face i A a) := by
  have n : ∀ {x}, C.D i x → ¬x = C.origin.o := fun h => Origin.ne (T := C.origin) h
  refine (StdOn.def_face h.2 (S' := C.D i) (def_D i) (fun _ h => .inr h) (.inr ha)).iff fun e =>
    and_congr_right fun hx => forall₂_congr fun z hz => ?_
  rw [Origin.ext0_pos (n hz) (n ha), Origin.ext0_pos (n hx) (n ha)]

/-- The tables on labels given by the rule with one motion. -/
def OneMotion.tables {s} (h : C.OneMotion s) : LevelTables C.level :=
  C.origin.tables (fun {i A a} hi ha hA => by
      have ha2 := D_mono (D_mono ha)
      obtain ⟨B, hB, e⟩ := motion_face hA ha2
      obtain ⟨L, L0, b⟩ := hA.bdd
      obtain ⟨x, hx, l⟩ := exists_min (C.D (i+2)) (fun x => L - A x a) ⟨1, one_mem _⟩ fun x hx => by
        have := b x a hx ha2; omega
      have f : C.level.Face (i+2) A a x := ⟨hx, fun z hz => by have := l z hz; omega⟩
      obtain ⟨m, hm, fm, lm⟩ := h.first hi ha hB ⟨x, e ▸ f⟩
      exact ⟨m, hm, e ▸ fm, fun x hx => not_lt.2 (lm x (e ▸ hx))⟩)
    fun {i A a} hi ha hA k => by
      obtain ⟨B, hB, e⟩ := motion_face hA (D_mono (D_mono ha))
      obtain ⟨t, ht, _, r⟩ := h.row hi ha hB fun x hx => ⟨a, ha, not_lt.1 (k x (e ▸ hx))⟩
      exact ⟨t, ht, fun x hx => (r x hx).trans (e ▸ Iff.rfl)⟩

theorem OneMotion.six {s} (h : C.OneMotion s) : (OneMotion.tables h).Six s :=
  Tests.clauses h _ motion_face def_motion_face
end IList

variable [Peano N]

/-- Lists for the rule with one motion give chains. -/
noncomputable def ILists0.motionChains {s : ℕ} (L : ILists0 N) (h : ∀ k, (L.C k).OneMotion s) : L.Chains s where
  K F := (Levels.motionChain L.levels F (fun k => (L.C k).origin) (fun k => (h k).tables) (fun _ => rfl) fun k => (h k).six).toSetChain
  e i := 6*i
  le_e i := by omega
  lt_eq _ := rfl
  D_eq _ _ := rfl
  def_vis F R r j := by
    obtain ⟨B, hB, _⟩ := Squares.avail_iff.1 r (6*j)
    refine L.internal_vis (fun k => (h k).tables) (fun k B q => ?_) ⟨B, hB⟩
    obtain ⟨_, _, _, df, _⟩ := q
    have dD := IList.def_D (C := L.C k) (6*j)
    have d1 := df 1
    have n : ∀ {x}, (L.C k).D (6*j) x → ¬x = (L.C k).origin.o := fun h => Origin.ne (T := (L.C k).origin) h
    have : Dfn fun e : Fin 2 → N => ((L.C k).D (6*j) (e 0) ∧ (L.C k).D (6*j) (e 1)) ∧
      (((L.C k).D0 (6*j) (e 0) ∧ (L.C k).D0 (6*j) (e 1)) ∧ (L.C k).origin.ext0 B (e 0) (e 1) = 1) := by
      refine .and (by ar) (.of2 d1 (.var 0) (.var 1))
    refine this.iff fun e => and_congr_right fun ⟨h0, h1⟩ => ?_
    rw [Origin.ext0_pos (n h0) (n h1)]
    exact ⟨fun h => h.2, fun h => ⟨⟨.inr h0, .inr h1⟩, h⟩⟩

theorem SelectionOf.motion_universe {s : ℕ} (h : SelectionOf N fun C => C.OneMotion s) (σ : ArFml Empty 0) :
    ∃ (U : Type u) (K : SetChain U s), σ.Omega K.Mem ↔ σ.True N :=
  SelectionOf.universe h (fun L p => L.motionChains p) σ

/-- **The lower bound for one motion.** With positive delay, models of the scheme
satisfy the arithmetic theorems of ZFC. -/
theorem motion_zfc_arithmetic {s : ℕ} (hs : 1 ≤ s) (h : SelectionOf N fun C => C.OneMotion s) {σ : ArFml Empty 0}
    (hσ : ZFCProves.{u} σ) : σ.True N :=
  let ⟨_, K, e⟩ := h.motion_universe σ
  e.1 (hσ _ _ (K.zfc hs))

/-- Without delay they satisfy those of ZFC without Power Set. -/
theorem motion_zfcMinus_arithmetic {s : ℕ} (h : SelectionOf N fun C => C.OneMotion s) {σ : ArFml Empty 0}
    (hσ : ZFCminusProves.{u} σ) : σ.True N :=
  let ⟨_, K, e⟩ := h.motion_universe σ
  e.1 (hσ _ _ K.zfcMinus)

end Samples
