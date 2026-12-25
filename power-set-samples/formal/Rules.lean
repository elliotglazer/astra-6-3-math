import Definable

/-! The clauses in the papers imply the conditions in `Rule`, with five fewer
stages. The last section gives a model of all the conditions in `Chain`. -/

open Classical

namespace Samples
open Tables

/-- Rows whose symmetric nonincidence matrix is visible. The diagonal is a
constant, equal to twice the number of labels in the papers. -/
structure Incidence (U : Type u) extends Tables U where
  E : U → U → Prop
  E_lt : ∀ {t x}, E t x → lt x t
  diag : Int
  matrix : ∀ {i}, i ≤ d → Vis i (fun x y => if x = y then diag else bit (¬(E y x ∨ E x y)))

namespace Incidence
variable {U : Type u} (S : Incidence U)

theorem vis_E {i} (hi : i + 5 ≤ S.d) : S.V i (fun x t => bit (S.E t x)) := by
  have m : S.V (i+5) (fun x y => if x = y then S.diag else bit (¬(S.E y x ∨ S.E x y))) :=
    ⟨S.matrix hi, S.ext (fun x y _ _ => by
      by_cases h : x = y
      · subst h; rfl
      · dsimp only
        rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
        exact congrArg bit (propext (not_congr Or.comm))) (S.matrix hi)⟩
  have n : S.V (i+5) (fun x y => bit (S.E y x ∨ S.E x y)) :=
    ((V.const 1 hi).sub (m.add ((V.eq hi).smul (1 - S.diag)))).congr fun x y _ _ => by
      by_cases h : x = y
      · subst h
        rw [ite_eq_left rfl, bit_true rfl, bit_false (fun h => by
          rcases h with h | h <;> exact S.irrefl _ (S.E_lt h))]; omega
      · rw [ite_eq_right h, bit_false h]
        rcases bit_cases (S.E y x ∨ S.E x y) with ⟨k, e⟩ | ⟨k, e⟩
        · rw [e, bit_false (not_not_intro k)]; omega
        · rw [e, bit_true k]; omega
  exact (V.and hi n (V.lt hi)).congr fun x y _ _ => congrArg bit (propext
    ⟨fun ⟨h, l⟩ => h.elim id (fun h => absurd (S.E_lt h) (S.asymm l)),
      fun h => ⟨.inl h, S.E_lt h⟩⟩)

/-- Discard the last five samples. -/
def cut : Tables U := { S.toTables with
  d := S.d - 5
  const := fun c h => S.const c (by omega)
  vis_lt := fun h => S.vis_lt (by omega)
  vis_gt := fun h => S.vis_gt (by omega)
  prod := fun h => S.prod (by omega) }

end Incidence

/-- Clauses (i) and (a) of the one-label six-vertex problem, for all visible
integer tables. In (a) a face is the set of maximizers of a visible column. The
separate request for the empty face, clause (b) and the two halves of the label
set are omitted. -/
structure OneLabel (U : Type u) extends Incidence U where
  first : ∀ {i A a}, i + 2 ≤ d → D i a → Vis (i+2) A →
    (∃ x, toTables.Face (i+2) A a x) →
    ∃ m, D (i+1) m ∧ toTables.Face (i+2) A a m ∧
      ∀ x, toTables.Face (i+2) A a x → ¬lt x m
  row : ∀ {i A a}, i + 2 ≤ d → D i a → Vis (i+2) A →
    (∀ x, toTables.Face (i+2) A a x → ∃ c, D i c ∧ ¬lt c x) →
    ∃ t, D (i+1) t ∧ (∀ c, D i c → lt c t) ∧
      ∀ x, D (i+2) x → (E t x ↔ toTables.Face (i+2) A a x)

def OneLabel.toRule {U : Type u} (S : OneLabel U) (h5 : 5 ≤ S.d) : Rule U :=
  { S.cut with
    E := S.E
    E_lt := S.E_lt
    vis_E := fun {i} hi => S.vis_E (by have : i ≤ S.d - 5 := hi; omega)
    first := fun {i _ _} hi ha hA => S.first (by have : i + 2 ≤ S.d - 5 := hi; omega) ha hA.1
    row := fun {i _ a} hi ha hA _ b =>
      let ⟨t, ht, _, r⟩ := S.row (by have : i + 2 ≤ S.d - 5 := hi; omega) ha hA.1
        (fun x hx => ⟨a, ha, b x hx⟩)
      ⟨t, ht, r⟩ }

/-- The consequences of the diameter-edge condition used in Papers V and VI,
for lengths recorded by incidence. The set `X` is either a face not extending
past its anchor or the first point of a face. Such sets always satisfy the
dimension test. That geometric step is proved in the papers, not here. The
field `least` holds automatically for finite samples. -/
structure DiameterEdge (U : Type u) extends Incidence U where
  least : ∀ {i A a}, i ≤ d → Vis i A → (∃ x, toTables.Face i A a x) →
    ∃ m, toTables.Face i A a m ∧ ∀ x, toTables.Face i A a x → ¬lt x m
  edge : ∀ {i A a} {X : U → Prop}, i + 2 ≤ d → D i a → Vis (i+2) A →
    (((∃ x, X x) ∧ (∀ x, X x ↔ toTables.Face (i+2) A a x) ∧ ∀ x, X x → ¬lt a x) ∨
      ∃ m, toTables.Face (i+2) A a m ∧ (∀ x, toTables.Face (i+2) A a x → ¬lt x m) ∧
        ∀ x, X x ↔ x = m) →
    ∃ v y, D (i+1) v ∧ D (i+1) y ∧ E v y ∧ ∀ x, D (i+2) x → (E v x ↔ X x)

def DiameterEdge.toRule {U : Type u} (S : DiameterEdge U) (h5 : 5 ≤ S.d) : Rule U :=
  { S.cut with
    E := S.E
    E_lt := S.E_lt
    vis_E := fun {i} hi => S.vis_E (by have : i ≤ S.d - 5 := hi; omega)
    first := fun {i A a} hi ha hA ne => by
      have hi : i + 2 ≤ S.d := by have : i + 2 ≤ S.d - 5 := hi; omega
      obtain ⟨m, fm, l⟩ := S.least hi hA.1 ne
      obtain ⟨v, y, _, hy, e, r⟩ := S.edge (X := fun x => x = m) hi ha hA.1
        (.inr ⟨m, fm, l, fun _ => Iff.rfl⟩)
      have : y = m := (r y (S.mono hy)).1 e
      exact ⟨m, this ▸ hy, fm, l⟩
    row := fun {i A a} hi ha hA ne b => by
      have hi : i + 2 ≤ S.d := by have : i + 2 ≤ S.d - 5 := hi; omega
      obtain ⟨v, _, hv, _, _, r⟩ := S.edge hi ha hA.1 (.inl ⟨ne, fun _ => Iff.rfl, b⟩)
      exact ⟨v, hv, r⟩ }

/-- Lemma 2(2) from the clauses of the one-label problem. -/
theorem OneLabel.two_steps {U : Type u} (S : OneLabel U) {j l} (hj : 3 ≤ j)
    (hd : l + 18 ≤ S.d) {R Q : U → U → Prop}
    (hR : S.V (l+1) (fun z x => bit (R z x))) (hQ : S.V (l+1) (fun z x => bit (Q z x)))
    {a b} (ha : S.D j a) (hb : S.D j b) (h : ∃ z, S.D l z ∧ R z a ∧ Q z b) :
    ∃ z, S.D (j+2) z ∧ R z a ∧ Q z b :=
  Rule.two_steps (S := S.toRule (by omega)) hj (show l + 13 ≤ S.d - 5 by omega) hR hQ ha hb h

/-- Lemma 2(2) from the diameter-edge condition. -/
theorem DiameterEdge.two_steps {U : Type u} (S : DiameterEdge U) {j l} (hj : 3 ≤ j)
    (hd : l + 18 ≤ S.d) {R Q : U → U → Prop}
    (hR : S.V (l+1) (fun z x => bit (R z x))) (hQ : S.V (l+1) (fun z x => bit (Q z x)))
    {a b} (ha : S.D j a) (hb : S.D j b) (h : ∃ z, S.D l z ∧ R z a ∧ Q z b) :
    ∃ z, S.D (j+2) z ∧ R z a ∧ Q z b :=
  Rule.two_steps (S := S.toRule (by omega)) hj (show l + 13 ≤ S.d - 5 by omega) hR hQ ha hb h

/-! ### Hereditarily finite rows -/

theorem exists_bits (A : Nat → Prop) : ∀ n, ∃ t : Nat, ∀ x, t.testBit x = true ↔ x < n ∧ A x
  | 0 => ⟨0, fun x => by simp⟩
  | n+1 => by
    obtain ⟨t, h⟩ := exists_bits A n
    by_cases a : A n
    · refine ⟨t ||| 2^n, fun x => ?_⟩
      rw [Nat.testBit_or, Bool.or_eq_true, h, Nat.testBit_two_pow]
      by_cases e : n = x
      · subst e; simp [a]
      · simp only [e, decide_false, Bool.false_eq_true, or_false]
        exact and_congr_left fun _ => by omega
    · refine ⟨t, fun x => (h x).trans ⟨fun k => ⟨by omega, k.2⟩, fun k => ⟨?_, k.2⟩⟩⟩
      have : x ≠ n := fun e => a (e ▸ k.2)
      omega

theorem nat_least {A : Nat → Prop} (h : ∃ x, A x) : ∃ m, A m ∧ ∀ x, A x → ¬x < m := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | _ x ih =>
    by_cases k : ∃ y, y < x ∧ A y
    · obtain ⟨y, l, a⟩ := k; exact ih y l a
    · exact ⟨x, hx, fun y a l => k ⟨y, l, a⟩⟩

/-- Every sample is all of `Nat`, every table is visible and rows are given by
binary digits. -/
def finiteSets (n : Nat) : Rule Nat where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  tri := Nat.lt_trichotomy
  d := n
  D _ _ := True
  mono _ := trivial
  p := 0
  q := 1
  p_mem := trivial
  q_mem := trivial
  p_lt_q := Nat.zero_lt_one
  p_le _ := Nat.not_lt_zero _
  Vis _ _ := True
  ext _ _ := trivial
  const _ _ := trivial
  add _ _ := trivial
  smul _ _ := trivial
  vis_lt _ := trivial
  vis_gt _ := trivial
  prod _ _ _ _ := trivial
  E t x := t.testBit x = true
  E_lt {t x} h := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)
  vis_E _ := ⟨trivial, trivial⟩
  first _ _ _ h := let ⟨m, a, l⟩ := nat_least h; ⟨m, trivial, a, l⟩
  row {i A a} _ _ _ _ b := by
    obtain ⟨t, h⟩ := exists_bits (fun x => True ∧ ∀ z, True → A z a ≤ A x a) (a+1)
    exact ⟨t, trivial, fun x _ => (h x).trans ⟨fun k => k.2, fun k =>
      ⟨Nat.lt_succ_of_le (Nat.not_lt.mp (b x k)), k⟩⟩⟩

/-- The hypotheses on a chain are consistent. The samples here are infinite. -/
def finiteSetsChain : Chain Nat where
  at_ := finiteSets
  depth _ := rfl
  lt := (· < ·)
  E t x := t.testBit x = true
  D _ _ := True
  Vis _ _ := True
  lt_eq _ := rfl
  E_eq _ := rfl
  D_eq _ := rfl
  Vis_eq _ := rfl
  cover _ := ⟨0, trivial⟩

end Samples
