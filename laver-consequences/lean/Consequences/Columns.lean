import Consequences.Rows

/-! # Strong edges, height conversion and numerical support -/

namespace Consequences.Rows

/-- Only indices from 0 to the height inclusive are observed. -/
abbrev Col := Nat → Nat

structure Column (T : Rows) (d : Nat) (X : Col) : Prop where
  inc : ∀ i j, i < j → j ≤ d → X i < X j
  top : X d < T.cap

/-- Position i+1 controls the image of the i-th entry of the target. -/
structure Edge (T : Rows) (d : Nat) (X Y : Col) : Prop where
  src : T.Column d X
  dst : T.Column d Y
  sep : X d < Y 0
  witness : ∀ i, i < d → ∃ P, X 0 ≤ T.crit P ∧
    (∀ j, j ≤ i → T.act P (X j) = Y j) ∧ T.act P (Y i) ≤ Y (i + 1)

variable {T : Rows} {d h w : Nat} {X Y Z : Col}

theorem Column.le (a : T.Column d X) {i j : Nat} (ij : i ≤ j) (jd : j ≤ d) : X i ≤ X j := by
  by_cases e : i = j
  · exact Nat.le_of_eq (congrArg X e)
  · exact Nat.le_of_lt (a.inc _ _ (Nat.lt_of_le_of_ne ij e) jd)

theorem Column.truncate (a : T.Column d X) (hd : h ≤ d) : T.Column h X :=
  ⟨fun _ _ ij jh ↦ a.inc _ _ ij (Nat.le_trans jh hd),
    Nat.lt_of_le_of_lt (a.le hd (Nat.le_refl _)) a.top⟩

theorem Column.image (a : T.Column d X) (P : T.Row) (ok : T.act P (X d) < T.cap) :
    T.Column d (T.act P ∘ X) :=
  ⟨fun _ _ ij jd ↦ T.strict _ _ _ (a.inc _ _ ij jd)
    (below P (a.le jd (Nat.le_refl _)) ok), ok⟩

theorem Edge.truncate (a : T.Edge d X Y) (hd : h ≤ d) : T.Edge h X Y :=
  ⟨a.src.truncate hd, a.dst.truncate hd, Nat.lt_of_le_of_lt (a.src.le hd (Nat.le_refl _)) a.sep,
    fun i hi ↦ a.witness i (Nat.lt_of_lt_of_le hi hd)⟩

theorem Edge.image (a : T.Edge d X Y) (R : T.Row) (ok : T.act R (Y d) < T.cap) :
    T.Edge d (T.act R ∘ X) (T.act R ∘ Y) := by
  have y0 := below R (a.dst.le (Nat.zero_le _) (Nat.le_refl _)) ok
  have xd := below R (Nat.le_of_lt a.sep) y0
  refine ⟨a.src.image R xd, a.dst.image R ok, T.strict _ _ _ a.sep y0, ?_⟩
  intro i hi
  obtain ⟨P, cp, align, up⟩ := a.witness i hi
  refine ⟨T.app R P, ?_, ?_, ?_⟩
  · rw [T.critical]
    exact T.mono R _ _ cp
  · intro j hj
    simp only [Function.comp_apply, T.transport, align j hj]
  · simp only [Function.comp_apply, T.transport]
    exact T.mono R _ _ up

theorem Edge.trans (a : T.Edge d X Y) (b : T.Edge d Y Z) : T.Edge d X Z := by
  have sep := Nat.lt_of_lt_of_le a.sep (a.dst.le (Nat.zero_le _) (Nat.le_refl d))
  refine ⟨a.src, b.dst, Nat.lt_trans sep b.sep, ?_⟩
  intro i hi
  obtain ⟨P, cp, p, up⟩ := a.witness i hi
  obtain ⟨R, cr, r, ur⟩ := b.witness i hi
  have fix (j) (hj : j ≤ d) : T.act R (X j) = X j :=
    T.fix R _ (Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (a.src.le hj (Nat.le_refl _)) a.sep) cr)
  refine ⟨T.app R P, ?_, ?_, ?_⟩
  · rw [T.critical, ← fix 0 (Nat.zero_le _)]
    exact T.mono R _ _ cp
  · intro j hj
    have e := T.transport R P (X j)
    rwa [fix j (by omega), p j hj, r j hj] at e
  · have e := T.transport R P (Y i)
    rw [r i (Nat.le_refl _)] at e
    have yz := Nat.le_trans (a.dst.le hi (Nat.le_refl _))
      (Nat.le_trans (Nat.le_of_lt b.sep) (b.dst.le (Nat.zero_le i) (Nat.le_of_lt hi)))
    rw [e]
    exact Nat.le_trans (T.mono R _ _ (Nat.le_trans up yz)) ur

/-- The highest witness maps the old source prefix to the target prefix. -/
theorem Edge.next (a : T.Edge (d + 1) X Y) : ∃ Z, T.Edge d Y Z ∧ Z d ≤ Y (d + 1) := by
  obtain ⟨P, _, align, up⟩ := a.witness d (Nat.lt_succ_self _)
  have ok := Nat.lt_of_le_of_lt up a.dst.top
  have b := (a.truncate (Nat.le_succ d)).image P ok
  refine ⟨T.act P ∘ Y, ⟨a.dst.truncate (Nat.le_succ d), b.dst, ?_, ?_⟩, up⟩
  · have := b.sep
    simpa only [Function.comp_apply, align d (Nat.le_refl _)] using this
  · intro i hi
    obtain ⟨R, cr, eq, last⟩ := b.witness i hi
    simp only [Function.comp_apply, align 0 (Nat.zero_le _)] at cr
    refine ⟨R, cr, ?_, last⟩
    intro j hj
    simpa only [Function.comp_apply, align j (by omega)] using eq j hj

def Chain (T : Rows) (h : Nat) (A : Nat → Col) (n : Nat) :=
  ∀ i, i < n → T.Edge h (A i) (A (i + 1))

/-- The chain in §2 has w+1 edges including the edge out of the fixed base. -/
theorem height_to_length (a : T.Edge d X Y) (budget : h + w ≤ d) :
    ∃ A, A 0 = X ∧ A 1 = Y ∧ T.Chain h A (w + 1) ∧ A (w + 1) h ≤ Y d := by
  induction w generalizing X Y d with
  | zero =>
    let A (i : Nat) := if i = 0 then X else Y
    refine ⟨A, rfl, rfl, ?_, a.dst.le budget (Nat.le_refl _)⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact a.truncate budget
  | succ w ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨Z, step, top⟩ := a.next
      obtain ⟨A, start, _, chain, last⟩ := ih step (by omega)
      let B (n : Nat) : Col := Nat.casesOn (motive := fun _ ↦ Col) n X A
      refine ⟨B, rfl, start, ?_, Nat.le_trans last top⟩
      intro i hi
      cases i with
      | zero =>
        change T.Edge h X (A 0)
        rw [start]
        exact a.truncate (by omega)
      | succ i => exact chain i (by omega)

/-- Existence of a short-column chain with top below the time is equivalent
to availability defined via the minimum support. -/
def Available (T : Rows) (h : Nat) (B Y : Col) (n : Nat) : Prop :=
  ∃ A, A 0 = B ∧ T.Chain (h - 1) A n ∧ A n (h - 1) < Y 0

theorem Chain.rise {A : Nat → Col} (c : T.Chain h A w) {i j : Nat} (ij : i ≤ j) (jw : j ≤ w) :
    A i h + (j - i) ≤ A j h := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases e : i = j + 1
    · subst i; omega
    have prev := ih (by omega) (by omega)
    have edge := c j jw
    have lt := Nat.lt_of_lt_of_le edge.sep (edge.dst.le (Nat.zero_le _) (Nat.le_refl _))
    omega

theorem Available.lt (a : T.Available h X Y d) : d < Y 0 := by
  obtain ⟨A, _, chain, top⟩ := a
  have := chain.rise (Nat.zero_le d) (Nat.le_refl _)
  omega

theorem Available.down (a : T.Available h X Y d) {i : Nat} (le : i ≤ d) :
    T.Available h X Y i := by
  obtain ⟨A, first, chain, top⟩ := a
  have := chain.rise le (Nat.le_refl _)
  exact ⟨A, first, fun j hj ↦ chain j (Nat.lt_of_lt_of_le hj le), by omega⟩

theorem Chain.usable {A : Nat → Col} (c : T.Chain h A (w + 1)) {i : Nat} (hi : i ≤ w) :
    T.Edge h (A 0) (A (i + 1)) ∧ T.Available h (A 0) (A (i + 1)) i := by
  constructor
  · induction i with
    | zero => exact c 0 (by omega)
    | succ i ih => exact (ih (by omega)).trans (c (i + 1) (by omega))
  · refine ⟨A, rfl, fun j hj ↦ (c j (by omega)).truncate (by omega), ?_⟩
    exact ((c i (by omega)).truncate (Nat.sub_le h 1)).sep

end Consequences.Rows
