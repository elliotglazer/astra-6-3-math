import Origin

/-! Finite lists for the rule with one motion, in terms of squares of the Gram
table with the origin. After a few stages the origin can be removed, and an
ultraproduct of lists gives a `MotionChain`. -/

open Classical

namespace Samples

namespace Choice
variable {d : Nat} (C : Choice d)

/-- Sample `i` with the origin `0`. -/
def D0 (i x : Nat) : Prop := x = 0 ∨ C.D i x

/-- The Gram table of the simplex with one vertex at the origin. -/
noncomputable def gram (x y : Nat) : Int :=
  if x = 0 ∨ y = 0 then 0 else if x = y then (4 * C.n d : Nat) else bit (¬(C.E y x ∨ C.E x y))

/-- The integer tables in the least rational spaces closed under squares, on
samples with the origin. -/
inductive Sq (C : Choice d) : Nat → (Nat → Nat → Int) → Prop
  | ext {i A B} : (∀ x y, C.D0 i x → C.D0 i y → A x y = B x y) → Sq C i A → Sq C i B
  | const {i} (c : Int) : i ≤ d → Sq C i (fun _ _ => c)
  | lt {i} : i ≤ d → Sq C i (fun x y => bit (x < y))
  | gt {i} : i ≤ d → Sq C i (fun x y => bit (y < x))
  | gram {i} : i ≤ d → Sq C i C.gram
  | add {i A B} : Sq C i A → Sq C i B → Sq C i (fun x y => A x y + B x y)
  | smul {i A} (c : Int) : Sq C i A → Sq C i (fun x y => c * A x y)
  | div {i A} {c : Int} : c ≠ 0 → Sq C i (fun x y => c * A x y) → Sq C i A
  | sq {i A T} : i < d → Sq C (i+1) A →
      (∀ x y, C.D0 i x → C.D0 i y → (∃ z, C.D0 (i+1) z ∧ T x y = A x z + A z y) ∧
        ∀ z, C.D0 (i+1) z → T x y ≤ A x z + A z y) → Sq C i T

/-- The list passes the tests of the rule with one motion. -/
abbrev OneMotion (s : Nat) : Prop := C.Tests C.Sq s

variable {C}
namespace Sq

theorem depth {i A} (h : C.Sq i A) : i ≤ d := by
  induction h with
  | sq h _ _ _ => omega
  | _ => assumption

theorem flip {i A} (h : C.Sq i A) : C.Sq i (fun x y => A y x) := by
  induction h with
  | ext e _ ih => exact .ext (fun x y hx hy => e y x hy hx) ih
  | const c h => exact .const c h
  | lt h => exact .gt h
  | gt h => exact .lt h
  | gram h =>
    refine .ext (fun x y _ _ => ?_) (.gram h)
    unfold Choice.gram
    by_cases h0 : x = 0 ∨ y = 0
    · rw [ite_eq_left h0, ite_eq_left h0.symm]
    · rw [ite_eq_right h0, ite_eq_right fun h : y = 0 ∨ x = 0 => h0 h.symm]
      by_cases e : x = y
      · rw [ite_eq_left e, ite_eq_left e.symm]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
        exact congrArg bit (propext (not_congr Or.comm))
  | add _ _ h k => exact .add h k
  | smul c _ h => exact .smul c h
  | div c _ h => exact .div c h
  | sq hi _ s h =>
    refine .sq hi h fun x y hx hy => ?_
    obtain ⟨⟨z, hz, e⟩, l⟩ := s y x hy hx
    exact ⟨⟨z, hz, by omega⟩, fun z hz => by have := l z hz; omega⟩

theorem sub {i A B} (h : C.Sq i A) (k : C.Sq i B) : C.Sq i (fun x y => A x y - B x y) :=
  .ext (fun _ _ _ _ => by omega) (h.add (k.smul (-1)))

theorem ne {i} (h : i ≤ d) : C.Sq i (fun x y => bit (¬x = y)) :=
  .ext (fun x y _ _ => by
    rcases Nat.lt_trichotomy x y with k | k | k
    · rw [bit_true k, bit_false (by omega), bit_true (by omega : ¬x = y)]; rfl
    · rw [bit_false (by omega), bit_false (by omega), bit_false (by omega : ¬¬x = y)]; rfl
    · rw [bit_true k, bit_false (by omega), bit_true (by omega : ¬x = y)]; rfl) ((Sq.lt h).add (.gt h))

theorem D0_mono {i x} (h : C.D0 i x) : C.D0 (i+1) x := h.imp id C.D_mono
theorem zero_mem (i : Nat) : C.D0 i 0 := .inl rfl

/-- Tables are bounded on labels. -/
theorem bounded (A : Nat → Nat → Int) : ∃ L : Int, 0 ≤ L ∧ ∀ {i x y}, C.D0 i x → C.D0 i y →
    -L ≤ A x y ∧ A x y ≤ L := by
  have row : ∀ (f : Nat → Int) N, ∃ L : Int, 0 ≤ L ∧ ∀ x, x < N → -L ≤ f x ∧ f x ≤ L := by
    intro f N
    induction N with
    | zero => exact ⟨0, by omega, fun _ h => by omega⟩
    | succ N ih =>
      obtain ⟨L, L0, h⟩ := ih
      refine ⟨L + ((f N).natAbs : Int), by omega, fun x hx => ?_⟩
      by_cases e : x = N
      · subst e; omega
      · have := h x (by omega); omega
  have k : ∀ x, ∃ L : Int, 0 ≤ L ∧ ∀ y, y < 2*C.n d + 1 → -L ≤ A x y ∧ A x y ≤ L := fun x => row _ _
  obtain ⟨L, L0, h⟩ := row (fun x => (k x).choose) (2*C.n d + 1)
  have le : ∀ {i x}, C.D0 i x → x < 2*C.n d + 1 := fun h => by
    rcases h with h | h
    · omega
    · have := C.D_le h; omega
  refine ⟨L, L0, fun {i x y} hx hy => ?_⟩
  have a := (h x (le hx)).2
  have b := (k x).choose_spec.2 y (le hy)
  omega

/-- Read a square off its least entries. -/
theorem read {i A T} (hi : i < d) (hA : C.Sq (i+1) A)
    (h : ∀ x y m, C.D0 i x → C.D0 i y → (∃ z, C.D0 (i+1) z ∧ m = A x z + A z y) →
      (∀ z, C.D0 (i+1) z → m ≤ A x z + A z y) → T x y = m) : C.Sq i T :=
  .sq hi hA fun x y hx hy => by
    obtain ⟨z, hz, l⟩ := exists_least (P := C.D0 (i+1)) (fun z => A x z + A z y) (2 * C.n d)
      (fun x h => by
        rcases h with h | h
        · omega
        · exact C.D_le h) ⟨0, zero_mem _⟩
    have e := h x y _ hx hy ⟨z, hz, rfl⟩ l
    exact ⟨⟨z, hz, e⟩, fun w hw => by have := l w hw; omega⟩

/-- A large off-diagonal cost forces the turn to an endpoint. -/
theorem ends {i A} (hi : i < d) (h : C.Sq (i+1) A) (k : C.Sq i A) :
    C.Sq i (fun x y => min (A x x) (A y y)) := by
  obtain ⟨L, L0, b⟩ := bounded (C := C) A
  have : C.Sq i (fun x y => min (A x x) (A y y) + (A x y + 4 * L * bit (¬x = y))) := by
    refine read hi (h.add ((ne hi).smul (4*L))) fun x y m hx hy ⟨z, hz, e⟩ l => ?_
    have hx := D0_mono hx
    have hy := D0_mono hy
    have b1 := b hx hx; have b2 := b hy hy; have b3 := b hx hy
    have b4 := b hx hz; have b5 := b hz hy
    have l1 := l x hx
    have l2 := l y hy
    rw [bit_false (p := ¬x = x) (by omega)] at l1
    rw [bit_false (p := ¬y = y) (by omega)] at l2
    by_cases exy : x = y
    · subst exy
      rw [bit_false (p := ¬x = x) (by omega)] at l2 ⊢
      by_cases ex : x = z
      · subst ex; rw [bit_false (p := ¬x = x) (by omega)] at e; omega
      · rw [bit_true ex, bit_true (Ne.symm ex)] at e; omega
    · rw [bit_true exy] at l1 l2 ⊢
      by_cases ex : x = z
      · subst ex; rw [bit_false (p := ¬x = x) (by omega), bit_true exy] at e; omega
      · by_cases ey : z = y
        · subst ey; rw [bit_false (p := ¬z = z) (by omega), bit_true exy] at e; omega
        · rw [bit_true ex, bit_true ey] at e; omega
  exact .ext (fun _ _ _ _ => by omega) (this.sub (k.add ((ne (by omega)).smul (4*L))))

/-- Both labels are positive. -/
theorem pos {i} (h : i < d) : C.Sq i (fun x y => bit (0 < x ∧ 0 < y)) := by
  have n0 : (0 : Int) < (4 * C.n d : Nat) := by
    have := C.pos; have := C.n_mono (Nat.zero_le d) (Nat.le_refl _); omega
  refine .div (c := (4 * C.n d : Nat)) (by omega) (.ext (fun x y _ _ => ?_) (ends h (.gram h) (.gram (by omega))))
  have g : ∀ x, C.gram x x = if x = 0 then 0 else ((4 * C.n d : Nat) : Int) := fun x => by
    unfold Choice.gram
    by_cases e : x = 0 <;> simp [e]
  rw [g, g]
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [ite_eq_left hx, ite_eq_left hy, bit_false (by omega)]; omega
  · rw [ite_eq_left hx, ite_eq_right hy, bit_false (by omega)]; omega
  · rw [ite_eq_right hx, ite_eq_left hy, bit_false (by omega)]; omega
  · rw [ite_eq_right hx, ite_eq_right hy, bit_true (by omega)]; omega

/-- Both labels are the origin. -/
theorem orig {i} (h : i < d) : C.Sq i (fun x y => bit (x = 0 ∧ y = 0)) := by
  have n0 : (0 : Int) < (4 * C.n d : Nat) := by
    have := C.pos; have := C.n_mono (Nat.zero_le d) (Nat.le_refl _); omega
  have k := ends h ((Sq.gram (C := C) h).smul (-1)) ((Sq.gram (by omega : i ≤ d)).smul (-1))
  refine .div (c := (4 * C.n d : Nat)) (by omega) (.ext (fun x y _ _ => ?_)
    ((Sq.const (4 * C.n d : Nat) (by omega : i ≤ d)).add k))
  have g : ∀ x, C.gram x x = if x = 0 then 0 else ((4 * C.n d : Nat) : Int) := fun x => by
    unfold Choice.gram
    by_cases e : x = 0 <;> simp [e]
  rw [g, g]
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [ite_eq_left hx, ite_eq_left hy, bit_true (by omega)]; omega
  · rw [ite_eq_left hx, ite_eq_right hy, bit_false (by omega)]; omega
  · rw [ite_eq_right hx, ite_eq_left hy, bit_false (by omega)]; omega
  · rw [ite_eq_right hx, ite_eq_right hy, bit_false (by omega)]; omega

end Sq

/-- The samples of a list, without tables. -/
def level (C : Choice d) : Level Nat where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  tri := Nat.lt_trichotomy
  d := d
  D := C.D
  mono := C.D_mono
  p := 1
  q := C.n d + 1
  p_mem := C.tables.p_mem
  q_mem := C.tables.q_mem
  p_lt_q := C.tables.p_lt_q
  p_le := C.tables.p_le
  E := C.E
  E_lt h := (C.E_lt h).2
  top i := let ⟨m, hm, l⟩ := C.exists_top i; ⟨m, hm, fun x hx => Nat.not_lt.2 (l x hx)⟩
  next {i x} h hx l := by
    have h : i < d := h
    have g := C.grow h
    have g' := C.n_mono (i := i+1) (j := d) (by omega) (Nat.le_refl _)
    have e : min i d = i := by omega
    have e' : min (i+1) d = i+1 := by omega
    unfold D at hx ⊢
    rw [e] at hx; rw [e']
    have hx := hx.resolve_right fun k => by have := (C.up k).1; omega
    exact ⟨x+1, .inl (by omega), by omega, by omega⟩

/-- Tables on the samples with the origin, for the argument of `Origin`. -/
def origin (C : Choice d) : Origin C.level where
  o := 0
  o_lt h := C.D_pos h
  V := C.Sq
  ext := .ext
  bdd {_ A} _ := let ⟨L, L0, b⟩ := Sq.bounded (C := C) A; ⟨L, L0, fun _ _ hx hy => b hx hy⟩
  flip := .flip
  const := .const
  add := .add
  smul := .smul
  half h := .div (c := 2) (by omega) h
  lt := .lt
  pos h := .ext (fun x y _ _ => congrArg bit (propext (and_congr Nat.pos_iff_ne_zero Nat.pos_iff_ne_zero))) (Sq.pos h)
  orig := Sq.orig
  inc {i} h := by
    refine .ext (fun x y _ _ => ?_) (Sq.sub (.gram (Nat.le_of_lt h)) (.smul (4 * C.n d : Nat)
      ((Sq.sub (.const 1 (Nat.le_of_lt h)) (Sq.ne (Nat.le_of_lt h))).sub (Sq.orig h))))
    show _ = bit ((¬x = 0 ∧ ¬y = 0) ∧ ¬x = y ∧ ¬(C.E x y ∨ C.E y x))
    unfold gram
    by_cases z : x = 0 ∨ y = 0
    · rw [ite_eq_left z, bit_false (p := (¬x = 0 ∧ ¬y = 0) ∧ _) fun h => z.elim h.1.1 h.1.2]
      by_cases e : x = y
      · rw [bit_false (p := ¬x = y) fun h => h e, bit_true (p := x = 0 ∧ y = 0) (by omega)]; omega
      · rw [bit_true (p := ¬x = y) e, bit_false (p := x = 0 ∧ y = 0) (by omega)]; omega
    · rw [ite_eq_right z, bit_false (p := x = 0 ∧ y = 0) (by omega)]
      by_cases e : x = y
      · rw [ite_eq_left e, bit_false (p := ¬x = y) fun h => h e, bit_false (p := _ ∧ ¬x = y ∧ _) fun h => h.2.1 e]; omega
      · rw [ite_eq_right e, bit_true (p := ¬x = y) e, Int.sub_self, Int.sub_zero, Int.mul_zero, Int.sub_zero]
        exact congrArg bit (propext ⟨fun h => ⟨by omega, e, fun k => h k.symm⟩, fun h k => h.2.2 k.symm⟩)
  sq := .sq

/-- The tests see only labels. -/
theorem face_pos {i j a} {A : Nat → Nat → Int} (ha : C.D i a) :
    C.level.Face j A a = C.level.Face j (C.origin.ext0 A) a := by
  have n : ∀ {j x}, C.D j x → ¬x = C.origin.o := fun h => Origin.ne (T := C.origin) h
  refine funext fun x => propext (and_congr_right fun hx => forall_congr' fun z => forall_congr' fun hz => ?_)
  rw [Origin.ext0_pos (n hz) (n ha), Origin.ext0_pos (n hx) (n ha)]

/-- The tables on labels given by the rule with one motion. -/
def OneMotion.tables {s} (h : C.OneMotion s) : LevelTables C.level :=
  C.origin.tables (fun {i A a} hi ha hA => by
      rw [face_pos ha]
      obtain ⟨m, hm, f, l⟩ := h.first hi ha hA (C.exists_face _ _ _)
      exact ⟨m, hm, f, fun x hx => Nat.not_lt.2 (l x hx)⟩)
    fun {i A a} hi ha hA b => by
      rw [face_pos ha] at b ⊢
      obtain ⟨t, ht, _, r⟩ := h.row hi ha hA fun x hx => ⟨a, ha, Nat.not_lt.1 (b x hx)⟩
      exact ⟨t, ht, r⟩

theorem OneMotion.six {s} (h : C.OneMotion s) : (OneMotion.tables h).Six s where
  late {i A a} hi ha hA b := by
    rw [face_pos ha] at b ⊢
    exact h.row hi ha hA fun x hx => (b x hx).imp fun c k => ⟨k.1, Nat.not_lt.1 k.2⟩
  empty := h.empty
  six {i A c} hi hc tc hA ab cert := by
    rw [face_pos hc] at ab cert ⊢
    exact h.certified hi hc tc hA ab cert
end Choice

namespace Lists
/-- The samples of the lists. -/
def levels (L : Lists) : Levels Nat := ⟨fun k => (L.C k).level, L.long⟩

/-- **Compactness for the rule with one motion.** -/
noncomputable def motionChain (L : Lists) (F : Ultra) {s} (hp : ∀ k, (L.C k).OneMotion s) :
    MotionChain (L.levels.Point F) s :=
  Levels.motionChain L.levels F (fun k => (L.C k).origin) (fun k => (hp k).tables) (fun _ => rfl) fun k => (hp k).six
end Lists
end Samples
