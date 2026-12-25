import Atoms

/-! An interval can certify a first-row crossing below its own level. -/
namespace Laver.Dynamics.Atoms

variable {s a k : Nat}

def Run (s start len : Nat) : Prop :=
  0 < start ∧ ∀ i, start ≤ i → i < start+len → Atom s i

private theorem cross (h : 2^k < rowPeriod s a) : ∃ e < s, rowPeriod e a = 2^k := by
  induction s with
  | zero =>
    have := Nat.le_of_dvd (Nat.two_pow_pos 0) (rowPeriod_dvd 0 a)
    have := Nat.two_pow_pos k
    omega
  | succ s ih =>
    by_cases hi : 2^k < rowPeriod s a
    · obtain ⟨e,le,eq⟩ := ih hi
      exact ⟨e,by omega,eq⟩
    refine ⟨s,Nat.lt_succ_self _,?_⟩
    obtain ⟨j,_,eq⟩ := rowPeriod_power s a
    rcases rowPeriod_double s a with d | d
    · omega
    rw [d,eq,← Nat.pow_succ, Nat.pow_lt_pow_iff_right (by decide)] at h
    rw [eq,Nat.pow_lt_pow_iff_right (by decide)] at hi
    rw [eq,show j = k by omega]

theorem certify {H : Nat} (pos : 0 < H) (div : 2^k ∣ H) (atH : Atom s (H+1)) :
    ∃ e < s, 2^k ≤ period e := by
  have hi : 2^k < rowPeriod s (H+1) := by
    obtain ⟨r,_,eq⟩ := rowPeriod_power s (H+1)
    rw [eq, Nat.pow_lt_pow_iff_right (by decide)]
    by_cases le : r ≤ k
    · have d : rowPeriod s (H+1) ∣ H := eq ▸ Nat.dvd_trans (Nat.pow_dvd_pow _ le) div
      apply False.elim
      refine atH.2.2 H pos (Nat.lt_succ_self _) ⟨2,?_⟩
      have := atH.2.1
      rw [table_step s H 1, table_one, table_mod_left, (next_iff ..).mpr d,
        table_one, Nat.mod_eq_of_lt this]
    omega
  obtain ⟨e,le,eq⟩ := cross hi
  refine ⟨e,le,?_⟩
  have d : rowPeriod e (H+1) ∣ H := by rw [eq]; exact div
  have name : comp e H 1 = (H+1) % 2^e := by
    rw [comp, table_step, table_one, table_mod_left, (next_iff ..).mpr d, table_one,
      Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (Nat.two_pow_pos e) |>.symm]
    simp
  have zero : table e (H+1) (period e) = 0 := by
    rw [← table_mod_left, ← name, comp_table, period, (zero_iff e 1 _).mpr (Nat.dvd_refl _),
      table_col_zero]
  rw [zero_iff, eq] at zero
  exact Nat.le_of_dvd (period_spec e 1).pos zero

theorem run_crossing {start : Nat} (run : Run s start (2^k+1)) :
    ∃ e < s, 2^k ≤ period e := by
  let D := 2^k
  let H := D*((start-1)/D+1)
  have div : 2^k ∣ H := Nat.dvd_mul_right _ _
  have bounds : start ≤ H ∧ H < start+D := by
    unfold H
    rw [Nat.mul_succ]
    have := Nat.mod_add_div (start-1) D
    have := Nat.mod_lt (start-1) (Nat.two_pow_pos k)
    have pos := run.1
    change (start-1) % D < D at this
    omega
  exact certify (by have := run.1; omega : 0 < H) div
    (run.2 (H+1) (by omega) (by change H+1 < start+(D+1); omega))

theorem thirty_three {start : Nat} (run : Run s start 33) :
    ∃ e < s, 32 ≤ period e := run_crossing (k := 5) run

private theorem high (a : Nat) (h : LT) (hp : 0 < a) (k : Nat) :
    ∃ m, ∀ s, m ≤ s → 2^k < rowPeriod s a := by
  have test {s a k : Nat} : 2^k < rowPeriod s a ↔ act s a k < s := by
    rw [act, v_ne (table_lt ..), ne_eq, zero_iff]
    obtain ⟨r,_,eq⟩ := rowPeriod_power s a
    rw [eq, Nat.pow_lt_pow_iff_right (by decide), Nat.pow_dvd_pow_iff_le_right (by decide)]
    omega
  obtain ⟨m,hm,up⟩ := h (k+1)
  have one : 2^k < rowPeriod m 1 :=
    Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) up
  have aux (s : Nat) (le : m ≤ s) : act s 1 k < m := by
    have ne := (v_ne (table_lt m 1 (2^k))).mp (test.mp one)
    rw [act]
    by_cases hh : m ≤ v s (table s 1 (2^k))
    · exact False.elim (ne ((zero_iff ..).mpr ((v_table le ..).mp hh)))
    omega
  clear up one
  induction a generalizing k m with
  | zero => omega
  | succ a ih =>
    by_cases zero : a = 0
    · subst a
      exact ⟨m, fun s le ↦ test.mpr (Nat.lt_of_lt_of_le (aux s le) le)⟩
    obtain ⟨b,bp,hb⟩ := h (m+1)
    have nxt (s : Nat) (le : b ≤ s) : act s 1 m < b := by
      have ne := (v_ne (table_lt b 1 (2^m))).mp (test.mp
        (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) hb))
      rw [act]
      by_cases hh : b ≤ v s (table s 1 (2^m))
      · exact False.elim (ne ((zero_iff ..).mpr ((v_table le ..).mp hh)))
      omega
    obtain ⟨z,hz⟩ := ih (by omega) m b bp nxt
    refine ⟨max z m, fun s le ↦ test.mpr ?_⟩
    have lo := aux s (by omega)
    have hi := test.mp (hz s (by omega))
    have eq := act_intertwine s a 1 k
    rw [table_one] at eq
    have red : act s ((a+1)%2^s) = act s (a+1) := by funext j; simp [act]
    rw [red] at eq
    have ks : k ≤ s := by
      by_cases bad : s < k
      · have top := act_mono (s := s) (a := 1) (Nat.le_of_lt bad)
        rw [act_top] at top
        omega
      omega
    exact Nat.lt_of_le_of_lt (act_mono (act_ge ks a))
      (eq.symm ▸ Nat.lt_of_le_of_lt (act_mono (Nat.le_of_lt lo)) hi)


theorem initial (h : LT) (l : Nat) : ∃ s, Run s 1 l := by
  suffices ∃ b, ∀ s, b ≤ s → ∀ a, 1 ≤ a → a ≤ l → Atom s a by
    obtain ⟨b,hb⟩ := this
    exact ⟨b, Nat.le_refl _, fun a lo hi ↦ hb b (Nat.le_refl _) a lo (by omega)⟩
  induction l with
  | zero => exact ⟨0,fun _ _ _ _ _ ↦ by omega⟩
  | succ l ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨m,hm⟩ := high (l+1) h (by omega) (l+1)
    refine ⟨max (l+2) (max b m), fun s le a lo hi ↦ ?_⟩
    by_cases short : a ≤ l
    · exact hb s (by omega) a lo short
    have eq : a = l+1 := by omega
    have fit : a+1 < 2^s := Nat.lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    refine ⟨lo,fit,?_⟩
    intro u pos lt c
    obtain ⟨y,yp,yb,_,div⟩ := climb pos lt fit c
    have cap := Nat.le_of_dvd yp div
    have far := hm s (by omega)
    have : l+1 < 2^(l+1) := Nat.lt_two_pow_self
    subst a
    omega

theorem runs_iff_LT : (∀ l, ∃ s start, Run s start l) ↔ LT := by
  constructor
  · intro h k
    obtain ⟨s,start,run⟩ := h (2^(k+1)+1)
    obtain ⟨e,_,bound⟩ := run_crossing (k := k+1) run
    have lim := (f_spec e)
    rw [lim.2,Nat.pow_le_pow_iff_right (by decide)] at bound
    exact ⟨e,by omega,by rw [lim.2]; exact Nat.pow_le_pow_right (by decide) (by omega)⟩
  · intro h l
    obtain ⟨s,r⟩ := initial h l
    exact ⟨s,1,r⟩

end Laver.Dynamics.Atoms
