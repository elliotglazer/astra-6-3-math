import Transitions
import ByteCheck
/-! The last interval of Lemma 16. The checked byte table supplies the small products.
At level 256 every nonzero output is above its row, so for the last fifteen rows a
zero in the four-bit projection already forces a zero at level 256. -/

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
open Cert

variable {t : Nat}

private def index (j : Nat) := if j = 7 ∨ j = 11 then 0 else if j = 4 ∨ j = 8 then 2 else 1

private theorem check_rows : ∀ i : Fin 11,
    let j := i.val+1
    let k := index j
    4 ∣ Small.data.read j (2^k) ∧ ¬16 ∣ Small.data.read j (2^k) ∧
      16 ∣ Small.data.read j (2^(k+1)) := by decide +kernel

private theorem check_witness : ∀ i : Fin 3,
    ¬32 ∣ Small.data.read (2^i.val) (2^(i.val+1)) := by decide +kernel

private theorem small_witness (room : 256 < t) {k : Nat} (hk : k < 3) :
    act t (2^k) (k+1) ≤ 4 := by
  apply Nat.le_of_not_gt
  intro h
  have small : 2^k < 256 := Nat.lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) hk)
    (by decide)
  apply check_witness ⟨k,hk⟩
  change 2^5 ∣ Small.data.read (2^k) (2^(k+1))
  rw [read_small _ _ small,Nat.dvd_iff_mod_eq_zero,project (by decide)]
  exact (at_least (by omega : 5 ≤ t) ..).mp h

private theorem last_pair (room : 256 < t) {j : Nat} (lo : 1 ≤ j) (hi : j ≤ 11) :
    let x := 2^256-16+j
    let k := index j
    2 ≤ act t x k ∧ act t x k < 256 ∧ 256 ≤ act t x (k+1) := by
  intro x k
  have test := check_rows ⟨j-1,by omega⟩
  dsimp only at test
  rw [Nat.sub_add_cancel lo,read_small _ _ (by omega),read_small _ _ (by omega)] at test
  obtain ⟨low,high,zero⟩ := test
  have reduce (r : Nat) (hr : r ≤ 4) (b : Nat) :
      2^r ∣ table 8 j b ↔ table r x b = 0 := by
    have tail : x % 2^4 = j := by unfold x; omega
    rw [Nat.dvd_iff_mod_eq_zero, project (by omega : r ≤ 8),← tail,
      ← table_mod_left r (x % 2^4),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hr),table_mod_left]
  refine ⟨(at_least (by omega : 2 ≤ t) ..).mpr ((reduce 2 (by decide) _).mp low),?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro h
    exact high ((reduce 4 (by decide) _).mpr
      ((at_least (by omega : 4 ≤ t) ..).mp (Nat.le_trans (by decide) h)))
  rw [at_least (Nat.le_of_lt room)]
  have rem := (reduce 4 (by decide) _).mp zero
  rw [← project (by decide : 4 ≤ 256)] at rem
  rcases table_rise (show x < 2^256 by unfold x; omega) (2^(k+1)) with eq | gt
  · exact eq
  have := table_lt 256 x (2^(k+1))
  change table 256 x (2^(k+1)) % 16 = 0 at rem
  unfold x at *
  omega

variable (room : 256 < t) (cross : ∀ z, 2 ≤ signature t z → signature t z < 256 →
    256 ≤ act t z (signature t z) → act t z 256 = t)
  (g : table t (2^256-3) (2^256) = 0)

include room cross g
/-- Cross 256 with a power-of-two witness, using the successor rule for the last row. -/
theorem last_interval_rank (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 12) :
    table t (2^256-16+j) (2^4) = 0 := by
  rw [← at_least (Nat.le_refl _)]
  by_cases last : j = 12
  · rw [last, show 2^256-16+12 = 2^256-2^2 by decide]
    have first : act t 1 2 = 4 := by
      apply persist (by decide : 4 < 8) (by omega)
      have low : 4 ≤ act 8 1 2 := by
        rw [act, le_v (by decide : 4 ≤ 8),← read_small 1 _ (by decide)]
        decide +kernel
      have high : ¬5 ≤ act 8 1 2 := by
        rw [act, le_v (by decide : 5 ≤ 8),← read_small 1 _ (by decide)]
        decide +kernel
      omega
    have step := act_intertwine t (2^256-2^2) 1 2
    rw [first,run_action (by decide : 2 < 256) (Nat.le_of_lt room),table_one,
      act,table_mod_left,show 2^256-2^2+1 = 2^256-3 by decide] at step
    rw [← step]
    exact (at_least (Nat.le_refl _) ..).mpr g
  let x := 2^256-16+j
  let k := index j
  have hk : k < 3 := by unfold k index; split <;> first | decide | split <;> decide
  have sig : signature t (table t x (2^k)) = act t x k := by
    rw [← tables_agree,signature_mul,signature_pow t k (by omega),action_agree]
  obtain ⟨low,high,after⟩ := last_pair room lo (by omega : j ≤ 11)
  have sat := cross (table t x (2^k))
  have move : act t (2^k) k = k+1 := by
    have h := run_action (Nat.lt_succ_self k) (by omega : k+1 ≤ t)
    rwa [show 2^(k+1)-2^k = 2^k by rw [Nat.pow_succ]; omega] at h
  rw [sig,act_intertwine,move] at sat
  change t ≤ act t x 4
  have step := act_intertwine t x (2^k) (k+1)
  exact Nat.le_trans (Nat.le_of_eq (sat low high after).symm)
    (Nat.le_trans (act_mono after) (Nat.le_trans (Nat.le_of_eq step)
      (act_mono (small_witness room hk))))

/-- Each intermediate row forgets all but the four low bits of its argument. -/
theorem last_interval_fill (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 13) :
    table t (2^256-16) j = 2^256-16+j := by
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) room
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases base : j = 0
    · rw [base,table_one,Nat.mod_eq_of_lt (by omega)]
    have rank := last_interval_rank room cross g j (by omega) (by omega)
    rw [table_step,ih (by omega) (by omega),
      forget (b := 1) ((zero_iff ..).mp rank) (by decide),table_one,Nat.mod_eq_of_lt (by omega)]
    omega

theorem last_interval_strict (hit : act t 13 4 = 256) :
    Strict t 256 (2^256-16) := by
  refine ⟨13,4,2^256-3,by decide,by decide,by decide,by decide,by decide,hit,?_,?_⟩
  · exact Nat.le_of_eq (run_action (by decide : 4 < 256) (Nat.le_of_lt room)).symm
  · rw [last_interval_fill room cross g 13 (by decide) (by decide)]

end Laver.Dynamics.Diagonal
