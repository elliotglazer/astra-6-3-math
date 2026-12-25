import CapInduction

/-! The exceptional digit in F17. The applications of F18 need no
transition test at X_w or at the upper endpoint of the interval. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

open Words Gamma11.Backward

theorem exact_period {d m k : Nat} (eq : m = k*d) (pos : 0 < d)
    (scale : ∀ j, j ≤ 1 → act m (2^d-2) j = d*j)
    (rep : ∀ i, i < 2^k → table m (2^d-2) i = repeatBits d k i) :
    rowPeriod m (2^d-2) = 2^k := by
  have zero : table m (2^d-2) (2^k) = 0 := by
    rw [← tables_agree,← LaverLowerBounds.FiniteTable.le_act_iff tables m _ _ _ (Nat.le_refl _)]
    apply Nat.le_of_not_gt
    intro bad
    have grow := linear_growth tables _ _ _ bad
    rw [action_agree,action_agree,scale 0 (by decide),scale 1 (by decide),
      Nat.mul_zero,Nat.mul_one,Nat.sub_zero,Nat.zero_add,Nat.mul_comm d,← eq] at grow
    exact Nat.not_le_of_lt bad grow
  have upper := Nat.le_of_dvd (Nat.two_pow_pos k) ((zero_iff ..).mp zero)
  apply Nat.le_antisymm upper
  apply Nat.le_of_not_gt
  intro small
  have h := rep _ small
  obtain ⟨r,_,per⟩ := rowPeriod_power m (2^d-2)
  have nz := repeatBits_pos pos
    (show 0 < rowPeriod m (2^d-2) by rw [per]; exact Nat.two_pow_pos _) small
  rw [← h,(zero_iff ..).mpr (Nat.dvd_refl _)] at nz
  exact Nat.lt_irrefl _ nz

set_option exponentiation.threshold 65536 in
/-- The repeated representatives define an injective homomorphism. -/
theorem wide_embedding (s : Nat) :
    let k := 256*256
    let d := 256^s
    let m := k*d
    rowPeriod m (2^d-2) = 2^k ∧
    ∀ i j, i < 2^k → j < 2^k →
      (repeatBits d k i = repeatBits d k j → i = j) ∧
      repeatBits d k (table k i j) = table m (repeatBits d k i) (repeatBits d k j) := by
  let d := 256^s
  let k := 256*256
  let m := k*d
  have pos : 0 < d := Nat.pow_pos (by decide)
  have room : 256*d+1 ≤ m := by unfold m k; omega
  have scale (j : Nat) (hj : j ≤ 1) : act m (2^d-2) j = d*j := by
    have h := wide_scale s j (by omega)
    rw [← action_agree,act_at_smaller_degree tables room,action_agree] at h
    have bound := Nat.mul_le_mul_left d hj
    rw [Nat.mul_one] at bound
    change min (256*d+1) (act m (2^d-2) j) = d*j at h
    omega
  have per := exact_period (show m = k*d from rfl) pos scale (wide_square s)
  have le : k ≤ m := Nat.le_mul_of_pos_right _ pos
  refine ⟨per,fun i j hi hj ↦ ?_⟩
  rw [← wide_square s _ hi,← wide_square s _ hj,← wide_square s _ (table_lt ..)]
  constructor
  · rw [row_kernel,per,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
    exact id
  · rw [← ld,row_kernel,per,Nat.mod_eq_of_lt (table_lt ..),project le]

theorem exceptional_columns (s : Nat) :
    let a := 256^s
    let w := 256*a
    table (256*w) (2^a-2) (2^256-2) = 2^w-2^a ∧
    table (256*w) (2^a-2) (2^256-1) = 2^w-1 := by
  dsimp only
  rw [← Nat.mul_assoc,wide_precision _ _ (by decide),wide_precision _ _ (by decide),
    penultimate _ 255,repeatBits_last]
  exact ⟨rfl,rfl⟩

theorem exceptional_step (s : Nat) :
    let a := 256^s
    let w := 256*a
    table (256*w) (2^a-2) (2^256-2) = 2^w-2^a ∧
    comp (256*w) (2^a-2) (2^256-2) = 2^w-2 := by
  obtain ⟨first,last⟩ := exceptional_columns s
  refine ⟨first,?_⟩
  let w := 256*256^s
  have pos : 0 < w := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have lo : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 256*w by omega)
  change comp (256*w) _ _ = 2^w-2
  rw [comp,show 2^256-2+1 = 2^256-1 by decide,last,
    show 2^w-1+(2^(256*w)-1) = 2^w-2+2^(256*w) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem top_slack {s : Nat} (lo : 2 ≤ s) :
    table (256*256^s) (2^(256^s)-2) (2^(256^s-1)) = 0 := by
  have hit := wide_scale s 256 (Nat.le_refl _)
  rw [Nat.mul_comm (256^s)] at hit
  have bound := Nat.pow_le_pow_right (by decide : 0 < 256) lo
  have le : 256 ≤ 256^s-1 := by omega
  rw [zero_iff]
  apply Nat.dvd_trans _ (Nat.pow_dvd_pow 2 le)
  rw [← v_table (Nat.le_succ _)]
  exact Nat.le_of_eq hit.symm

/-- What remains of F17 after removing the two distinguished labels. -/
def Regular : Prop := ∀ s, 2 ≤ s → s < 256 →
  let w := 256^s
  ∀ x, 1 ≤ x → x < 2^w-2 → x ≠ 2^w-2^(256^(s-1)) →
    table (256*w) x (2^(w-1)) = 0 ∨
    ∃ b β z, x < z ∧ z ≤ 2^w-2 ∧ act (256*w) b β = w ∧
      w ≤ act (256*w) x β ∧ table (256*w) x b = z

theorem Regular.higher (regular : Regular) : Higher := by
  intro s lo hi x pos le
  by_cases top : x = 2^(256^s)-2
  · exact Or.inl (top ▸ top_slack lo)
  by_cases special : x = 2^(256^s)-2^(256^(s-1))
  · right; right
    cases s with
    | zero => omega
    | succ s =>
      rw [special,Nat.succ_sub_one,Nat.pow_succ']
      exact ⟨_,exceptional_step s⟩
  exact (regular s lo hi x pos (by omega) special).imp_right Or.inl

set_option exponentiation.threshold 2048 in
theorem diagonal_of_regular (short : Short (2^2048) 256) (regular : Regular) :
    Old (2^2048) ∧ Embeds (2^2048) ∧ Doubled (2^2048) ∧
    act (2^2048+1) (2^256-3) 256 = 2^2048 ∧
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 :=
  diagonal_256 short regular.higher

end Laver.Dynamics.Diagonal
