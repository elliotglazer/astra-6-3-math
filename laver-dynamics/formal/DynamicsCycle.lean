import Words

/-! Finite orbits of a right translation and the last dyadic segment of rows. -/
namespace Laver.Dynamics.Words

/-- A right translation reaches zero within one table length. From zero the
orbit follows row a, so the next table length returns it to the same state. -/
theorem periodic {m : Nat} (a : Nat) (f : Nat → Nat) (start : f 0 < 2^m)
    (step : ∀ i, f (i+1) = table m (f i) (table m a 1)) :
    f (2^m + 2^m) = f (2^m) := by
  have fit (i : Nat) : f i < 2^m := by
    cases i with
    | zero => exact start
    | succ i => rw [step]; exact table_lt ..
  have hit : ∃ i, i ≤ 2^m ∧ f i = 0 := by
    apply Classical.byContradiction
    intro none
    have growth (i : Nat) (hi : i ≤ 2^m) : i ≤ f i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have prev := ih (by omega)
        rcases table_rise (fit i) (table m a 1) with zero | rise
        · exact False.elim (none ⟨i+1, hi, (step i).trans zero⟩)
        rw [step]
        exact Nat.lt_of_le_of_lt prev rise
    exact Nat.not_le_of_lt (fit _) (growth _ (Nat.le_refl _))
  obtain ⟨i, hi, zero⟩ := hit
  have row (j : Nat) : f (i+j) = table m a j := by
    induction j with
    | zero => rw [Nat.add_zero, zero, table_col_zero]
    | succ j ih =>
      rw [← Nat.add_assoc, step, ih, table_one, table_mod_right, table_step m a j]
  let j := 2^m-i
  have atEnd : i+j = 2^m := Nat.add_sub_of_le hi
  have later := row (j+2^m)
  have now := row j
  rw [← Nat.add_assoc, atEnd, ← table_mod_right, Nat.add_mod_right, table_mod_right] at later
  rw [atEnd] at now
  exact later.trans now.symm

theorem final_value {m n : Nat} (le : n ≤ m) (z : Nat) :
    table m (2^m-2^n) z = if z % 2^n = 0 then 0 else (2^m-2^n) + z % 2^n := by
  let a := 2^m-2^n
  change table m a z = if z % 2^n = 0 then 0 else a + z % 2^n
  have size : 2^n ≤ 2^m := Nat.pow_le_pow_right (by decide) le
  have pos := Nat.two_pow_pos n
  have fit : a < 2^m := by unfold a at *; omega
  have div : 2^n ∣ a := Nat.dvd_sub (Nat.pow_dvd_pow 2 le) (Nat.dvd_refl _)
  have proj := project le a z
  rw [← table_mod_left n a, Nat.mod_eq_zero_of_dvd div, table_zero] at proj
  rcases table_rise fit z with zero | rise
  · rw [zero, Nat.zero_mod] at proj
    rw [zero, ← proj, ite_eq_left rfl]
  have bound := table_lt m a z
  have low : table m a z - a < 2^n := by unfold a at *; omega
  have residue : table m a z - a = z % 2^n := by
    rw [← proj, ← Nat.mod_eq_of_lt low]
    conv => rhs; rw [← Nat.sub_add_cancel (Nat.le_of_lt rise)]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
  rw [ite_eq_right (by omega : z % 2^n ≠ 0)]
  omega

/-- The last dyadic segment contains at most one possible output per residue,
where zero represents the right endpoint. -/
theorem final_segment {m n x y : Nat} (le : n ≤ m) (eq : x % 2^n = y % 2^n) :
    table m (2^m-2^n) x = table m (2^m-2^n) y := by
  rw [final_value le, final_value le, eq]

end Laver.Dynamics.Words
