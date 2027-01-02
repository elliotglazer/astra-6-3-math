import NextBit

/-! F19. A single entry of the safe prefix distinguishes the two possible lifts.
All actions in the conclusion are computed at the successor cap. -/
namespace Laver.Dynamics
open Words

variable {u t m j a : Nat}

private theorem power_word (i : Nat) : ell (2^i) = 1 := by
  simpa using run (s := i) (d := 1) (r := 1) ⟨0,rfl⟩ (Nat.one_dvd _) (Nat.le_refl _)

theorem valuation_run (lt : u < t) (room : t ≤ m) :
    v m (2^t-2^u) = u := by
  have pos := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have lo := (le_v (Nat.le_trans (Nat.le_of_lt lt) room) (2^t-2^u)).mpr
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_of_lt lt)) (Nat.dvd_refl _))
  have hi : ¬u+1 ≤ v m (2^t-2^u) := by
    intro h
    have dvd := (le_v (by omega : u+1 ≤ m) _).mp h
    have both := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show u+1 ≤ t from lt)) dvd
    rw [Nat.sub_sub_self (Nat.le_of_lt pos),Nat.pow_dvd_pow_iff_le_right (by decide)] at both
    omega
  omega

/-- A run of ones from position u up to but excluding t. At cap t the action is
saturated. At any larger cap it is an exact hit. -/
theorem run_action (lt : u < t) (room : t ≤ m) :
    act m (2^t-2^u) u = t := by
  let z := 2^t-2^u
  have pos := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have move : act m z u = v m (table m (z-1) 2) := by
    rw [show 2 = 1+1 by rfl,table_step,table_one,table_mod_left,
      Nat.sub_add_cancel (by unfold z; omega : 1 ≤ z),act_spec,valuation_run lt room]
  have p := actual (m := t) (w := 2^u) pos
  rw [show 2^t-1-2^u = z-1 by unfold z; omega,power_word] at p
  have lo := (v_table room (z-1) 2).mpr (by rw [p]; exact Nat.dvd_refl _)
  change act m z u = t
  rw [move]
  by_cases endpt : t = m
  · have := v_le m (table m (z-1) 2)
    omega
  have fit' : 2^t+2^u < 2^(t+1) := by rw [Nat.pow_succ]; omega
  have p' := actual fit'
  have step := block (d := 1) (s := u) (X := 2^t) (y := 1)
    ⟨0,rfl⟩ (Nat.one_dvd _) (Nat.pow_dvd_pow _ lt) (by decide) (Nat.le_of_eq (power_word t))
  rw [Nat.mul_one,power_word,show T 1 1 1 = 2 from full 1 1] at step
  rw [show 2^(t+1)-1-(2^t+2^u) = z-1 by rw [Nat.pow_succ]; unfold z; omega,step] at p'
  have hi : ¬t+1 ≤ v m (table m (z-1) 2) := by
    rw [v_table (by omega : t+1 ≤ m),p']
    decide
  omega

theorem midpoint_action (lt : u < t) (room : t ≤ m) (early : j+1 ≤ m)
    (entry : table m a (2^j) = 2^t-2^u) :
    act m a (j+1) = t := by
  have col : act m (2^j) j = j+1 := by
    have e := run_action (Nat.lt_succ_self j) early
    rwa [show 2^(j+1)-2^j = 2^j by rw [Nat.pow_succ]; omega] at e
  have val : act m a j = u := by rw [act,entry,valuation_run lt room]
  rw [← col,← act_intertwine,entry,val,run_action lt room]

/-- Under the old diagonal entry the next bit is equivalent to preserving its low lift. -/
theorem low_lift_iff (lt : u < t) (early : j ≤ t)
    (old : table t a (2^j) = 2^t-2^u) :
    act (t+1) a (j+1) = t ↔ table (t+1) a (2^j) = 2^t-2^u := by
  refine ⟨?_,midpoint_action lt (Nat.le_succ t) (by omega)⟩
  intro hit
  have h := project (Nat.le_succ t) a (2^j)
  rw [old] at h
  have bound := table_lt (t+1) a (2^j)
  rw [Nat.pow_succ 2 t] at bound
  by_cases small : table (t+1) a (2^j) < 2^t
  · rwa [Nat.mod_eq_of_lt small] at h
  rw [Nat.mod_eq_sub_mod (by omega : 2^t ≤ table (t+1) a (2^j)),
    Nat.mod_eq_of_lt (by omega : table (t+1) a (2^j)-2^t < 2^t)] at h
  have pos := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have high : table (t+1) a (2^j) = 2^(t+1)-2^u := by rw [Nat.pow_succ]; omega
  have := midpoint_action (by omega : u < t+1) (Nat.le_refl _) (by omega) high
  omega

/-- F19 gives the midpoint of the doubled period. -/
theorem doubled_midpoint (lt : u < t) (early : j ≤ t)
    (entry : table (t+1) a (2^j) = 2^t-2^u) :
    table (t+1) a (2^(j+1)) = 2^t := by
  have val := midpoint_action lt (Nat.le_succ t) (by omega) entry
  rw [act] at val
  have ht := table_lt (t+1) a (2^(j+1))
  have ne := (v_ne ht).mp (Nat.lt_of_le_of_lt (Nat.le_of_eq val) (Nat.lt_succ_self t))
  have dvd := (le_v (Nat.le_succ t) _).mp (Nat.le_of_eq val.symm)
  rw [Nat.pow_succ] at ht
  exact (residue_twice ht (Nat.mod_eq_zero_of_dvd dvd)).resolve_left ne

private theorem increasing {m a x y : Nat} (xy : x < y) (le : y < rowPeriod m a) :
    table m a x < table m a y := by
  have h : table m a x + (y-x) ≤ table m a (x+(y-x)) := by
    apply rise_block (Nat.mod_lt _ (Nat.two_pow_pos _))
    intro i pos fit
    change table m a (x+i) ≠ 0
    intro hz
    have := Nat.le_of_dvd (by omega : 0 < x+i) ((zero_iff ..).mp hz)
    omega
  rw [Nat.add_sub_of_le (Nat.le_of_lt xy)] at h
  omega

/-- F19 after the safe column has been lifted. This determines every entry, including
zero and the midpoint, from the action at one column and the old period. -/
theorem doubled_row (lt : u < t) (early : j ≤ t)
    (period : rowPeriod t a = 2^(j+1)) (entry : table (t+1) a (2^j) = 2^t-2^u) :
    rowPeriod (t+1) a = 2^(j+1)*2 ∧
    ∀ i < 2^(j+1), table (t+1) a i = table t a i ∧
      table (t+1) a (i + 2^(j+1)) = table t a i + 2^t := by
  have mid := doubled_midpoint lt early entry
  have ne := Nat.two_pow_pos t
  have hp := Nat.two_pow_pos (j+1)
  have dbl := rowPeriod_double t a
  rw [period] at dbl
  have large := dbl.resolve_left fun h ↦ by
    have z := (zero_iff ..).mpr (show rowPeriod (t+1) a ∣ 2^(j+1) by rw [h]; exact Nat.dvd_refl _)
    omega
  refine ⟨large,fun i hi ↦ ?_⟩
  have low := increasing hi (by omega : 2^(j+1) < rowPeriod (t+1) a)
  have h := project (Nat.le_succ t) a i
  rw [Nat.mod_eq_of_lt (by omega : table (t+1) a i < 2^t)] at h
  refine ⟨h,?_⟩
  have high : 2^t ≤ table (t+1) a (i+2^(j+1)) := by
    by_cases e : i = 0
    · rw [e,Nat.zero_add,mid]; exact Nat.le_refl _
    have := increasing (by omega : 2^(j+1) < i+2^(j+1))
      (by omega : i+2^(j+1) < rowPeriod (t+1) a)
    omega
  have eq : table t a (i+2^(j+1)) = table t a i := by
    by_cases e : i = 0
    · rw [e,Nat.zero_add,table_col_zero,zero_iff,period]; exact Nat.dvd_refl _
    exact (shift_iff ..).mpr (by rw [period]; exact Nat.dvd_refl _) i (by omega)
  have bound := table_lt (t+1) a (i+2^(j+1))
  rw [Nat.pow_succ 2 t] at bound
  have proj := project (Nat.le_succ t) a (i+2^(j+1))
  rw [eq,Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt
    (by omega : table (t+1) a (i+2^(j+1))-2^t < 2^t)] at proj
  omega

end Laver.Dynamics
