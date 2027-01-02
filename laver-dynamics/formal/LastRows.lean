import LastInterval
import LastPure
import Thirteen
import LongRank

/-! Strict transitions for the five individual rows in the table of Lemma 16. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

variable {t : Nat}

set_option exponentiation.threshold 257 in
/-- The two carries already give the third entry used for the short hits. -/
theorem thirteen_of_carries (room : 257 ≤ t) (carry : table t 14 14 = 65520)
    (next : table t 65520 14 = 65534) : table 257 13 3 = 65534 := by
  have small : 14 < 2^t := Nat.lt_of_lt_of_le (by decide : 14 < 2^4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have third : table t 13 3 = 65534 := by
    rw [show 3 = 2+1 by decide,table_step,show 2 = 1+1 by decide,
      table_step t 13,table_one,
      show 13+1 = 14 by decide,Nat.mod_eq_of_lt small,carry,next]
  rw [← project room,third,Nat.mod_eq_of_lt (by decide)]

private theorem twelve_hit (room : 257 ≤ t) (hit : act t 13 4 = 256) :
    act t 12 4 = 256 := by
  have two : act t 1 1 = 2 := by
    apply persist (c := 5) (by decide) (by omega)
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have four : act t 1 2 = 4 := by
    have step := act_intertwine t 1 1 1
    rw [two,table_one,act,table_mod_left] at step
    exact step.symm.trans (scaling 0 (d := 2) rfl (by omega) (by decide))
  have start : act t 12 2 = 4 := run_action (m := t) (by decide : 2 < 4) (by omega)
  have step := act_intertwine t 12 1 2
  rw [start,four,table_one,act,table_mod_left] at step
  exact step.symm.trans hit

theorem last_rows (room : 257 ≤ t) (entry : table t 12 13 = 2^256-3)
    (carry : table t 14 14 = 65520) (next : table t 65520 14 = 65534)
    (fill : ∀ k, 1 ≤ k → k ≤ 65534 → table t 65534 k = repeatBits 16 16 k)
    (last : table t (2^256-65536) 14 = 2^256-65536+14) :
    Strict t 256 12 ∧ Strict t 256 14 ∧ Strict t 256 65520 ∧ Strict t 256 65534 ∧
    Strict t 256 (2^256-65536) := by
  obtain ⟨_,_,hit,high⟩ := thirteen_hits room (thirteen_of_carries room carry next)
  have middle : act t 65520 16 = 256 := by
    have small : act t 14 4 = 16 := scaling 1 (d := 4) rfl (by omega) (by decide)
    have step := act_intertwine t 14 14 4
    rwa [carry,small,high] at step
  have wide : act t 65534 16 = 256 := scaling 2 (d := 16) rfl room (by decide)
  have endpt : act t (2^256-65536) 16 = 256 :=
    run_action (m := t) (by decide : 16 < 256) (by omega)
  have strict {x z : Nat} (incr : x < z) (top : z < 2^256-2)
      (move : act t x 16 = 256) (prod : table t x 14 = z) : Strict t 256 x :=
    ⟨14,16,z,by decide,by decide,by decide,incr,top,high,Nat.le_of_eq move.symm,prod⟩
  exact ⟨⟨13,4,2^256-3,by decide,by decide,by decide,by decide,by decide,hit,
    Nat.le_of_eq (twelve_hit room hit).symm,entry⟩,
    strict (by decide) (by decide) high carry,strict (by decide) (by decide) middle next,
    strict (by decide +kernel) (by decide +kernel) wide (fill 14 (by decide) (by decide)),
    strict (by decide) (by decide) endpt last⟩

theorem final_fill (room : 257 ≤ t)
    (guard : ∀ i, 1 ≤ i → i < 65520 → table t (2^256-65536+i) (2^16) = 0)
    (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 65520) :
    table t (2^256-65536) j = 2^256-65536+j := by
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) room
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases base : j = 0
    · rw [base,table_one,Nat.mod_eq_of_lt (by omega)]
    have rank := guard j (by omega) (by omega)
    rw [table_step,ih (by omega) (by omega),
      forget (b := 1) ((zero_iff ..).mp rank) (by decide),table_one,Nat.mod_eq_of_lt (by omega)]
    omega

theorem last_product (room : 257 ≤ t) (cap : t ≤ 256^256)
    (carry : table t 14 14 = 65520) (next : table t 65520 14 = 65534)
    (wide : table t 65534 65534 = 2^256-65536)
    (bottom : ∀ i, 1 ≤ i → i < 65520 → table t (2^256-65536+i) (2^16) = 0)
    (small : table 256 1 2 = 12) (rank : table t 13 (2^16) = 0) :
    table t 13 14 = 2^256-16 ∧ table t 12 12 = 2^256-16 ∧ table t 12 13 = 2^256-3 := by
  have prod := thirteen_of_carries room carry next
  have bound := long_rank room cap prod
  have large := Nat.pow_lt_pow_right (by decide : 1 < 2) room
  have col (x : Nat) (fit : x < 16) : table t x 1 = x+1 := by
    rw [table_one,Nat.mod_eq_of_lt (by omega)]
  have two : table t 13 2 = 65520 := by
    rw [show 2 = 1+1 by decide,table_step,col _ (by decide)]
    exact carry
  have three : table t 13 3 = 65534 := by
    rw [show 3 = 2+1 by decide,table_step,two]; exact next
  have low : table 16 3 3 = 12 := by
    have eq : table 256 3 3 = 12 := by
      rw [show 2 = 1+1 by decide,table_step,table_one] at small
      change table 256 2 2 = 12 at small
      rw [show 2 = 1+1 by decide,table_step,table_one] at small
      exact small
    rw [← project (by decide : 16 ≤ 256),eq]
  have read (a b c : Nat) (eq : table 16 a b = c) :
      table t 13 c = table t (table t 13 a) (table t 13 b) := by
    rw [← ld]
    exact forget ((zero_iff ..).mp rank) (by rw [project (by omega),eq,
      Nat.mod_eq_of_lt (show c < 2^16 from eq ▸ table_lt ..)])
  have last := final_fill room bottom
  have twelve := read 3 3 12 low
  rw [three,wide] at twelve
  have mid : table 16 12 2 = 14 := by
    have cut : table 16 13 (2^2) = 0 := by
      have h := act_intertwine t 13 1 1
      have one : act t 1 1 = 2 := (action_agree t 1 1).symm.trans
        (adjacent_pair tables t 1 (by omega)).2
      rw [one,(thirteen_hits room prod).2.1,col _ (by decide)] at h
      exact (at_least (by omega : 16 ≤ t) ..).mp (by
        rw [← h]
        exact Nat.le_of_eq (scaling 1 (m := t) (d := 4) (i := 4) rfl (by omega) (by decide)).symm)
    rw [show 2 = 1+1 by decide,table_step,table_one]
    change table 16 13 13 = 14
    rw [forget (b := 1) ((zero_iff ..).mp cut) (by decide),table_one]
  have endpt := read 12 2 14 mid
  rw [twelve,two,last 65520 (by decide) (by decide)] at endpt
  have earlier : table t 13 13 = 2^256-65536+14 := by
    rw [show 13 = 12+1 by decide,table_step,twelve]; exact last 14 (by decide) (by decide)
  have twice : table t 12 12 = 2^256-16 := by
    have old := (zero_iff ..).mp (bound 12 (by decide) (by decide))
    rw [forget (b := table t 1 2) old (by rw [project (by omega),small]),
      ld,col _ (by decide)]
    have sq : table t 12 2 = table t 13 13 := by
      rw [show 2 = 1+1 by decide,table_step,col _ (by decide)]
    rw [sq,earlier,forget (b := 14) ((zero_iff ..).mp rank) (by decide)]
    exact endpt
  refine ⟨endpt,twice,?_⟩
  rw [show 13 = 12+1 by decide,table_step,twice]
  exact last_interval_fill room (long_jump room cap prod)
    (bound _ (by decide) (by decide)) 13 (by decide) (by decide)

end Laver.Dynamics.Diagonal
