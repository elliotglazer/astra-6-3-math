import Certified

/-! A short descent from the exact hit on row 13 computes the second
entry of row one at level 256. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

set_option exponentiation.threshold 257
private theorem back {x i j k : Nat} (small : x < 13) (step : act 257 1 i = j)
    (low : Cert.Small.data.read x (2^i) % 2^k = 0) (fit : k ≤ 8)
    (next : 256 ≤ act 257 (x+1) k) : 256 ≤ act 257 x j := by
  rw [Cert.read_small _ _ (by omega)] at low
  have le : k ≤ act 257 x i := by
    rw [at_least (by omega : k ≤ 257),← project fit]
    exact low
  have h := act_intertwine 257 x 1 i
  rw [step,table_one,Nat.mod_eq_of_lt (by omega : x+1 < 2^257)] at h
  rw [← h]
  exact Nat.le_trans next (act_mono le)

private theorem four {x : Nat} (small : x ≤ 8)
    (h1 : 256 ≤ act 257 (x+1) 2) (h2 : 256 ≤ act 257 (x+2) 2)
    (h3 : 256 ≤ act 257 (x+3) 2) (div : 4 ∣ x) : table 256 x 4 = x+4 := by
  have step (i : Nat) (hi : i ≤ 3) (h : 256 ≤ act 257 (x+i) 2)
      (eq : table 256 x i = x+i) : table 256 x (i+1) = x+(i+1) := by
    have per := (zero_iff ..).mp ((at_least (by decide : 256 ≤ 257) ..).mp h)
    rw [table_step,eq,skip_period (Nat.dvd_trans per div),table_one,
      Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
  exact step 3 (by decide) h3 (step 2 (by decide) h2 (step 1 (by decide) h1
    (by rw [table_one,Nat.mod_eq_of_lt (by omega)])))

theorem small_product : table 256 1 2 = 12 := by
  have one : act 257 1 1 = 2 := by
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have two : act 257 1 2 = 4 := by
    have h := act_intertwine 257 1 1 1
    rw [one,table_one] at h
    exact h.symm.trans (scaling 0 (d := 2) rfl (by decide) (by decide))
  have h13 := Nat.le_of_eq (thirteen_hits (Nat.le_refl _) thirteen_product).2.2.1.symm
  have h12 := back (x := 12) (by decide) two (by decide +kernel) (by decide) h13
  have h11 := back (x := 11) (by decide) one (by decide +kernel) (by decide) h12
  have h10 := back (x := 10) (by decide) one (by decide +kernel) (by decide) h11
  have h9 := back (x := 9) (by decide) one (by decide +kernel) (by decide) h10
  have h8 := back (x := 8) (by decide) two (by decide +kernel) (by decide) h9
  have h7 := back (x := 7) (by decide) one (by decide +kernel) (by decide) h8
  have h6 := back (x := 6) (by decide) one (by decide +kernel) (by decide) h7
  have h5 := back (x := 5) (by decide) one (by decide +kernel) (by decide) h6
  have a := four (x := 4) (by decide) h5 h6 h7 (by decide)
  have b := four (x := 8) (by decide) h9 h10 h11 (by decide)
  rw [table_step 256 1 1,table_one]
  change table 256 2 2 = 12
  rw [table_step 256 2 1,table_one]
  change table 256 3 3 = 12
  rw [table_step 256 3 2,table_step 256 3 1,table_one]
  change table 256 (table 256 4 4) 4 = 12
  rw [a]
  exact b

end Laver.Dynamics.Diagonal
