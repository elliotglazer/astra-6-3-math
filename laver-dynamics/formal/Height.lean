import LT.Orbit

/-!
A finite-table part of the shelf result. Import the LT sources from Rogerhu12/laver-reflection
at 90b46bfe40481994ea73a3d79de9dd3b9ff8423b. This file concerns actual tables in Lean,
without a claim of arithmetization inside PA.
-/
namespace Laver.Dynamics

abbrev A (s : Nat) := Fin (2 ^ s)

def row {s : Nat} (a x : A s) : A s := ⟨table s a.val x.val, table_lt ..⟩

def power {s : Nat} (a : A s) : Nat → A s → A s
  | 0, x => x
  | n + 1, x => row a (power a n x)

theorem at_index {s : Nat} (a : A s) (n : Nat) : (power a n a).val = R s a.val n := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ n ih =>
    change table s a.val (power a n a).val = table s a.val (R s a.val n)
    rw [ih]

theorem moved_row {s : Nat} (a : A s) (n : Nat) (x : A s) :
    (power a (n + 1) x).val = table s (R s a.val n) (power a n x).val := by
  induction n with
  | zero => simp only [R, table_mod_left]; rfl
  | succ n ih =>
    change table s a.val (power a (n + 1) x).val = _
    conv => lhs; rw [ih, ld]
    rfl

theorem stabilizes_iff {s : Nat} (a : A s) (n : Nat) :
    power a (n + 1) = power a n ↔ R s a.val n = 0 := by
  constructor
  · intro h
    have e := moved_row a n a
    rw [h, at_index] at e
    rcases table_rise (R_lt s a.val n) (R s a.val n) with hz | hlt
    · exact e.trans hz
    · exact False.elim ((Nat.ne_of_lt hlt) e)
  · intro h
    funext x
    apply Fin.ext
    rw [moved_row, h, table_zero, Nat.mod_eq_of_lt (power a n x).isLt]

def Drop {s : Nat} (a : A s) (n : Nat) : Prop :=
  (∀ x, ∃ y, power a (n + 1) x = power a n y) ∧
  (∃ y, ∀ x, power a n y ≠ power a (n + 1) x)

theorem drop_iff {s : Nat} (a : A s) (n : Nat) :
    Drop a n ↔ R s a.val n ≠ 0 := by
  constructor
  · rintro ⟨_, y, missing⟩ hz
    exact missing y (congrFun ((stabilizes_iff a n).mpr hz) y).symm
  · intro h
    constructor
    · intro x
      refine ⟨row a x, ?_⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        exact congrArg (row a) (ih (fun hz ↦ h (by rw [R, hz, table_col_zero])))
    · refine ⟨a, ?_⟩
      intro x e
      have eq := congrArg Fin.val e
      rw [at_index, moved_row] at eq
      rcases table_rise (R_lt s a.val n) (power a n x).val with hz | hlt
      · exact h (eq.trans hz)
      · exact (Nat.ne_of_lt hlt) eq

theorem drops_iff_LT :
    (∀ n, ∃ s, 1 ≤ s ∧ ∃ a : A s, ∀ k, k ≤ n → Drop a k) ↔ LT := by
  constructor
  · intro h
    apply CL_to_LT
    intro n
    obtain ⟨s, hs, a, ha⟩ := h n
    have h0 := (drop_iff a 0).mp (ha 0 (Nat.zero_le _))
    rw [R, Nat.mod_eq_of_lt a.isLt] at h0
    exact ⟨s, a.val, hs, Nat.pos_of_ne_zero h0, a.isLt,
      (gamma_iff_R ..).mpr ((drop_iff a n).mp (ha n (Nat.le_refl _)))⟩
  · intro h n
    obtain ⟨s, hs, hn⟩ := LT_orbit h n
    refine ⟨s, hs, ⟨1, Nat.one_lt_two_pow (Nat.ne_of_gt hs)⟩, ?_⟩
    intro k hk
    apply (drop_iff ..).mpr
    change R s 1 k ≠ 0
    intro hz
    apply hn
    clear hn
    induction hk with
    | refl => exact hz
    | step _ ih => rw [R, ih, table_col_zero]

/-- A first hit for the period threshold, expressed without assuming LT. -/
def FirstHit (k m : Nat) : Prop :=
  ∀ s, 2 ^ k ≤ period s ↔ m ≤ s

/-- The graph of the n-fold iterate of q at 1, allowing missing hits. -/
inductive Threshold : Nat → Nat → Prop
  | start : Threshold 0 1
  | step {n k m : Nat} : Threshold n k → FirstHit k m → Threshold (n + 1) m

theorem threshold_test {n m : Nat} (h : Threshold n m) (s : Nat) :
    R s 1 n ≠ 0 ↔ m ≤ s := by
  induction h generalizing s with
  | start => exact R_start _
  | @step n k m _ hit ih =>
    rw [ne_eq, R_down, ← ne_eq, ih, ← hit s, (f_spec s).2,
      Nat.pow_le_pow_iff_right (by decide)]

theorem drop_nonzero {s n : Nat} {a : A s} (hd : Drop a n) : 0 < a.val := by
  have h := (drop_iff a n).mp hd
  apply Nat.pos_of_ne_zero
  intro e
  apply h
  rw [e]
  clear h hd
  induction n with
  | zero => simp [R]
  | succ n ih => rw [R, ih, table_col_zero]

theorem minimum_level {n m : Nat} (h : Threshold n m) (s : Nat) :
    (∃ a : A s, Drop a n) ↔ m ≤ s := by
  rw [← threshold_test h]
  constructor
  · rintro ⟨a, hd⟩
    exact R_from_row (drop_nonzero hd) a.isLt ((drop_iff a n).mp hd)
  · intro hn
    exact ⟨⟨1, Nat.one_lt_two_pow (by have := R_long hn; omega)⟩,
      (drop_iff ..).mpr hn⟩


theorem unique_at_minimum {n m : Nat} (h : Threshold n m) (a : A m) (hd : Drop a n) :
    a.val = 1 := by
  have ha := drop_nonzero hd
  have hlt := a.isLt
  have hn := (drop_iff a n).mp hd
  have hm := R_long (R_from_row ha hlt hn)
  by_cases e : a.val = 1
  · exact e
  have nz : (a.val - 1) % 2^m ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨r, _, hr⟩ := rowPeriod_power m (a.val - 1)
  have lt := rowPeriod_lt nz
  rw [hr, Nat.pow_lt_pow_iff_right (by decide)] at lt
  have small : R r 1 n = 0 := by
    apply Classical.byContradiction
    intro ne
    exact Nat.not_le.mpr lt ((threshold_test h r).mp ne)
  have eq := R_image m (a.val - 1) 1 n
  rw [table_one, Nat.sub_add_cancel ha, Nat.mod_eq_of_lt hlt] at eq
  apply False.elim
  apply hn
  rw [eq, zero_iff, hr, Nat.dvd_iff_mod_eq_zero, R_project (Nat.le_of_lt lt), small]

end Laver.Dynamics
