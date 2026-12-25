import Words
import Carry

/-! Hu's insertion formula in forward representatives.

Throughout, the period bound on the filled row is expressed by its vanishing at 2^p.
Restoring the low bits gives the additive first block. At level s+p this works for
every aligned row, so left distributivity propagates the endpoint to every block.
Projection by one level then gives the period bound needed inside each block. -/
namespace Laver.Dynamics.Words

open Gamma11 Gamma11.Backward LaverLowerBounds

variable {m p s V i j r : Nat}

private theorem reduce_row {x : Nat} (zero : table m V x = 0) (b : Nat) :
    table m V b = table m V (b % x) := by
  rw [← tables_agree] at zero ⊢
  exact (tables m).reduce_period zero b

private theorem restore_row (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0)
    {l : Nat} (lo : l < 2^s) :
    table m (V+l) (2^(p+s)) = 0 ∧ (0 < l → table m (V+l) (2^s) = 0) := by
  have pos := Nat.two_pow_pos s
  have filled : fillLow (V+l) s = V+2^s-1 := by
    obtain ⟨a, rfl⟩ := aligned
    rw [fillLow, Nat.mul_add_div pos, Nat.div_eq_of_lt lo, Nat.add_zero]
    omega
  have start : FiniteTable.act tables m (fillLow (V+l) s) p = m := by
    apply Nat.le_antisymm (FiniteTable.act_le ..)
    rw [FiniteTable.le_act_iff tables m _ _ m (Nat.le_refl _), tables_agree, filled]
    exact hit
  have bound := restore_tail_periods finite_restoration s p room ⟨p, dy, by omega, mult⟩ start
  rw [← tables_agree, ← FiniteTable.le_act_iff tables m _ _ m (Nat.le_refl _),
    ← FiniteTable.le_act_iff tables m _ _ m (Nat.le_refl _)]
  refine ⟨Nat.le_of_eq bound.1.symm, fun hl ↦ Nat.le_of_eq (bound.2 ?_).symm⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd aligned, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt lo]
  omega

/-- The first block is consecutive, including its right endpoint. -/
theorem insertion_first (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0)
    (pos : 0 < j) (hi : j ≤ 2^s) : table m V j = (V+j) % 2^m := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      exact table_one ..
    have zero := (restore_row dy mult room aligned hit (show j < 2^s by omega)).2 (by omega)
    rw [table_step, ih (by omega) (by omega), table_mod_left, reduce_row zero,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd aligned, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 1 < 2^s by omega), table_one, Nat.add_assoc]

private theorem short_hit (s p V : Nat) (aligned : 2^s ∣ V) :
    table (s+p) (V+2^s-1) (2^p) = 0 := by
  induction p with
  | zero =>
    rw [Nat.pow_zero, table_one, Nat.sub_add_cancel (by have := Nat.two_pow_pos s; omega)]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add aligned (Nat.dvd_refl _))
  | succ p ih =>
    rw [zero_iff, ← Nat.add_assoc, Nat.pow_succ]
    rw [zero_iff] at ih
    rcases rowPeriod_double (s+p) (V+2^s-1) with e | e
    · rw [e]
      exact Nat.dvd_mul_right_of_dvd ih _
    · rw [e]
      exact Nat.mul_dvd_mul ih (Nat.dvd_refl _)

/-- Inside row V, all aligned rows act by addition throughout the first block. -/
private theorem nested_add (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0)
    (i : Nat) (pos : 0 < j) (hi : j ≤ 2^s) :
    table m V (table m (2^s*i) j) = table m V (2^s*i+j) := by
  have div := Nat.dvd_mul_right (2^s) i
  have add := insertion_first dy mult (Nat.le_add_right s p) div
    (short_hit s p _ div) pos hi
  by_cases h : m ≤ s+p
  · have same := congrArg (fun x ↦ x % 2^m) add
    rw [project h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)] at same
    rw [same, table_mod_right]
  have zero := (restore_row dy mult room aligned hit (l := 0) (Nat.two_pow_pos _)).1
  rw [Nat.add_zero, Nat.add_comm p s] at zero
  rw [reduce_row zero, project (show s+p ≤ m by omega), add, ← reduce_row zero]

/-- At multiples of the block width, the row agrees with the filled row. -/
theorem insertion_endpoint (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0) (i : Nat) :
    table m V (2^s*i) = table m (V+2^s-1) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have pos := Nat.two_pow_pos s
    rw [Nat.mul_succ, ← nested_add dy mult room aligned hit i pos (Nat.le_refl _),
      ld, ih, insertion_first dy mult room aligned hit pos (Nat.le_refl _),
      table_mod_right, table_step m (V+2^s-1) i, Nat.sub_add_cancel (by omega)]

/-- Inserting s low zero bits multiplies the period by 2^s. -/
theorem insertion_rank (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0) :
    rowPeriod m V = 2^s * rowPeriod m (V+2^s-1) := by
  have test (i : Nat) : rowPeriod m V ∣ 2^s*i ↔ rowPeriod m (V+2^s-1) ∣ i := by
    rw [← zero_iff, ← zero_iff, insertion_endpoint dy mult room aligned hit]
  apply Nat.dvd_antisymm ((test _).mpr (Nat.dvd_refl _))
  have zero := (zero_iff m V _).mpr (Nat.dvd_refl (rowPeriod m V))
  have small := project room V (rowPeriod m V)
  rw [zero, Nat.zero_mod, ← table_mod_left s V, Nat.mod_eq_zero_of_dvd aligned,
    table_zero] at small
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero small.symm
  rw [hk]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) ((test _).mp (hk ▸ Nat.dvd_refl _))

private theorem composed_zero (per : rowPeriod m V = 2^r) (hr : r ≤ m) (i x : Nat) :
    table m (comp m V i) x = 0 ↔ table r i x = 0 := by
  rw [comp_table, zero_iff, per, Nat.dvd_iff_mod_eq_zero, project hr]

private theorem composed_rank (per : rowPeriod m V = 2^r) (hr : r ≤ m) (i : Nat) :
    rowPeriod m (comp m V i) = rowPeriod r i := by
  have test (x : Nat) : rowPeriod m (comp m V i) ∣ x ↔ rowPeriod r i ∣ x := by
    rw [← zero_iff, composed_zero per hr, zero_iff]
  exact Nat.dvd_antisymm ((test _).mpr (Nat.dvd_refl _)) ((test _).mp (Nat.dvd_refl _))

private theorem comp_of_first {a b : Nat} (first : table m V (a+1) = (b+1) % 2^m) :
    comp m V a = b % 2^m := by
  rw [comp, first, Nat.mod_add_mod, Nat.add_assoc,
    show 1 + (2^m-1) = 2^m by have := Nat.two_pow_pos m; omega, Nat.add_mod_right]

private theorem comp_project (room : s ≤ m) (V i : Nat) :
    comp m V i % 2^s = comp s V i := by
  have first := project room (comp m V i) 1
  rw [comp_table, table_one, table_mod_right, project room, table_one] at first
  exact (comp_of_first first).symm

/-- The period within the block reduces to the table at level s+r. -/
theorem insertion_cut (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0)
    (per : rowPeriod m (V+2^s-1) = 2^r) (hi : j < 2^s) :
    rowPeriod m (V+j) = rowPeriod (s+r) j := by
  have eq := insertion_rank dy mult room aligned hit
  rw [per, ← Nat.pow_add] at eq
  have hr := rowPeriod_dvd m V
  rw [eq, Nat.pow_dvd_pow_iff_le_right (by decide)] at hr
  have add := insertion_first dy mult room aligned hit (j := j+1) (Nat.zero_lt_succ j) hi
  rw [← Nat.add_assoc] at add
  have rank := composed_rank eq hr j
  rw [comp_of_first add] at rank
  simpa [rowPeriod] using rank

/-- The capped action on shifted inputs agrees with that of the filled row. -/
theorem insertion_action (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0) (i : Nat) :
    act m V (s+i) = act m (V+2^s-1) i := by
  rw [act, act, Nat.pow_add, insertion_endpoint dy mult room aligned hit]

private theorem aligned_comp (room : s ≤ m) (aligned : 2^s ∣ V) (i : Nat) :
    2^s ∣ comp m V (2^s*i) := by
  rw [Nat.dvd_iff_mod_eq_zero, comp_project room]
  have one : table s V (2^s*i+1) = (0+1) % 2^s := by
    rw [← table_mod_left s V, Nat.mod_eq_zero_of_dvd aligned, table_zero, Nat.add_comm,
      Nat.add_mul_mod_self_left]
  rw [comp_of_first one, Nat.zero_mod]

/-- At a block boundary, composition commutes with filling the low bits.
Project by one level to transfer the period bound to the next block. -/
theorem insertion_comp (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0) (i : Nat) :
    (comp m V (2^s*i)+2^s-1) % 2^m = comp m (V+2^s-1) i := by
  induction m with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one, comp, Nat.pow_zero, Nat.mod_one]
  | succ m ih =>
    let K := comp (m+1) V (2^s*i)
    let C := V+2^s-1
    have pos := Nat.two_pow_pos s
    have alignK : 2^s ∣ K := aligned_comp room aligned i
    have block (j : Nat) (lo : 0 < j) (hi : j ≤ 2^s) :
        table (m+1) K j = table (m+1) V (2^s*i+j) := by
      unfold K
      rw [comp_table, nested_add dy mult room aligned hit i lo hi]
    have endpt : table (m+1) K (2^s) = table (m+1) C (i+1) := by
      rw [block _ pos (Nat.le_refl _), ← Nat.mul_succ,
        insertion_endpoint dy mult room aligned hit]
    have guard : table (m+1) (K+2^s-1) (2^p) = 0 := by
      by_cases fits : m+1 ≤ s+p
      · rw [← project fits, short_hit s p K alignK, Nat.zero_mod]
      obtain ⟨r, hr, per⟩ := rowPeriod_power (m+1) C
      have rp : r ≤ p := by
        change table (m+1) C (2^p) = 0 at hit
        rwa [zero_iff, per, Nat.pow_dvd_pow_iff_le_right (by decide)] at hit
      by_cases nz : i % 2^r = 0
      · have zero : table (m+1) V (2^s*i) = 0 := by
          rw [insertion_endpoint dy mult room aligned hit, zero_iff, per]
          exact Nat.dvd_of_mod_eq_zero nz
        have first : table (m+1) V (2^s*i+1) = (V+1) % 2^(m+1) := by
          rw [table_step, zero, table_zero]
        have same : (K+2^s-1) % 2^(m+1) = C % 2^(m+1) := by
          rw [show K = V % 2^(m+1) from comp_of_first first,
            Nat.add_sub_assoc pos, Nat.mod_add_mod, ← Nat.add_sub_assoc pos]
        rw [← table_mod_left, same, table_mod_left]
        exact hit
      have down := project (Nat.le_succ m) C (2^p)
      rw [hit, Nat.zero_mod] at down
      have prev := ih (by omega) down.symm
      have same : (K+2^s-1) % 2^m = comp (m+1) C i % 2^m := by
        rw [comp_project (Nat.le_succ m), ← prev, Nat.add_sub_assoc pos,
          Nat.add_sub_assoc pos, ← Nat.mod_add_mod K, comp_project (Nat.le_succ m)]
      have small := composed_rank per hr i
      have step := rowPeriod_double m (K+2^s-1)
      have div : rowPeriod m (K+2^s-1) ∣ rowPeriod r i := by
        rw [← zero_iff, ← table_mod_left, same, table_mod_left]
        have z : table (m+1) (comp (m+1) C i) (rowPeriod r i) = 0 := by
          simp [zero_iff, small]
        rw [← project (Nat.le_succ m), z, Nat.zero_mod]
      have lt := rowPeriod_lt nz
      rw [zero_iff]
      obtain ⟨t, _, ht⟩ := rowPeriod_power m (K+2^s-1)
      rw [ht] at step div
      obtain ⟨u, _, hu⟩ := rowPeriod_power r i
      rw [hu, Nat.pow_dvd_pow_iff_le_right (by decide)] at div
      rw [hu, Nat.pow_lt_pow_iff_right (by decide)] at lt
      rcases step with e | e
      · rw [e]; exact Nat.pow_dvd_pow _ (by omega)
      · rw [e, ← Nat.pow_succ]; exact Nat.pow_dvd_pow _ (by omega)
    have add := insertion_first dy mult room alignK guard pos (Nat.le_refl _)
    have first : table (m+1) C (i+1) = (K+2^s-1+1) % 2^(m+1) := by
      rw [← endpt, add, Nat.sub_add_cancel (by omega)]
    exact (comp_of_first first).symm

/-- Hu (10.1), extended to every block. Move the omitted suffix of the block
to the left to avoid truncated subtraction when the endpoint is zero. -/
theorem insertion_block (dy : IsDyadic p) (mult : p ∣ s) (room : s ≤ m)
    (aligned : 2^s ∣ V) (hit : table m (V+2^s-1) (2^p) = 0)
    (i : Nat) (lo : 0 < j) (hi : j ≤ 2^s) :
    (table m V (2^s*i+j) + (2^s-j)) % 2^m = table m (V+2^s-1) (i+1) := by
  let K := comp m V (2^s*i)
  have alignK : 2^s ∣ K := aligned_comp room aligned i
  have guard : table m (K+2^s-1) (2^p) = 0 := by
    obtain ⟨r, hr, per⟩ := rowPeriod_power m (V+2^s-1)
    rw [← table_mod_left, insertion_comp dy mult room aligned hit, composed_zero per hr,
      zero_iff]
    rw [zero_iff, per] at hit
    exact Nat.dvd_trans (rowPeriod_dvd ..) hit
  have add (x : Nat) (pos : 0 < x) (le : x ≤ 2^s) :
      table m V (2^s*i+x) = (K+x) % 2^m := by
    rw [← nested_add dy mult room aligned hit i pos le, ← comp_table]
    exact insertion_first dy mult room alignK guard pos le
  rw [add j lo hi, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hi,
    ← insertion_endpoint dy mult room aligned hit, Nat.mul_succ,
    add _ (Nat.two_pow_pos _) (Nat.le_refl _)]

end Laver.Dynamics.Words
