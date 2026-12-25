import SmallStep

/-! Repeated digits in the strict descent of Lemma 16. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

variable {t y : Nat}

private theorem scale16 (room : 256 < t) {i : Nat} (hi : i ≤ 16) :
    act t 65534 i = 16*i :=
  scaling 2 (d := 16) rfl room hi

private theorem pure_slack16 (room : 256 < t)
    (fill : ∀ k, 1 ≤ k → k ≤ 65534 → table t 65534 k = repeatBits 16 16 k)
    (rank : table t 65534 (2^256) = 0) (pos : 1 ≤ y) (top : y ≤ 65534)
    {i : Nat} (hi : i ≤ 16) (hit : table 256 y (2^i) = 0) :
    table t (repeatBits 16 16 y) (2^(16*i)) = 0 := by
  rw [← at_least (Nat.le_refl _)] at rank ⊢
  rw [← fill y pos top,← scale16 room hi,act_intertwine]
  exact Nat.le_trans rank (act_mono ((at_least (Nat.le_of_lt room) ..).mpr hit))

private theorem pure_top16 {z : Nat} (hi : z ≤ 65534) :
    repeatBits 16 16 z < 2^256-2 := by
  have bound : repeatBits 16 16 z ≤ repeatBits 16 16 (2^16-2^1) := by
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt (repeat_strict 2 rfl (by decide) (by decide) lt (by decide))
  rw [repeat_exception 16 (by decide)] at bound
  omega

/-- Repetition makes even the largest allowed target strictly smaller than P. -/
theorem last_pure (room : 256 < t)
    (fill : ∀ k, 1 ≤ k → k ≤ 65534 → table t 65534 k = repeatBits 16 16 k)
    (rank : table t 65534 (2^256) = 0) (pos : 1 ≤ y) (top : y < 65534)
    (step : table 256 y (2^15) = 0 ∨ SmallStep y) :
    table t (repeatBits 16 16 y) (2^255) = 0 ∨ Strict t 256 (repeatBits 16 16 y) := by
  rcases step with slack | ⟨b,β,z,bp,bt,hi,inc,zt,bhit,yhit,prod⟩
  · left
    have hit := pure_slack16 room fill rank pos (Nat.le_of_lt top) (by decide : 15 ≤ 16) slack
    rw [zero_iff] at hit ⊢
    exact Nat.dvd_trans hit (Nat.pow_dvd_pow _ (by decide))
  right
  refine ⟨repeatBits 16 16 b,16*β,repeatBits 16 16 z,
    repeatBits_pos (by decide) bp (by omega),Nat.le_of_lt (pure_top16 bt),by omega,
    repeat_strict 2 rfl (by decide) (by decide) inc (by omega),pure_top16 zt,?_,?_,?_⟩
  · rw [← fill b bp bt,← scale16 room (Nat.le_of_lt hi),act_intertwine,
      persist (by decide) (Nat.le_of_lt room) bhit,scale16 room (Nat.le_refl _)]
  · rw [← fill y pos (Nat.le_of_lt top),← scale16 room (Nat.le_of_lt hi),act_intertwine]
    exact Nat.le_trans (Nat.le_of_eq (scale16 room (Nat.le_refl _)).symm)
      (act_mono (Nat.le_trans yhit (extend (Nat.le_of_lt room) _ _)))
  · rw [← fill y pos (Nat.le_of_lt top),← fill b bp bt,← fill z (by omega) zt,← ld]
    apply forget ((zero_iff ..).mp rank)
    rw [project (Nat.le_of_lt room),prod,Nat.mod_eq_of_lt (by omega)]

/-- The all-ones digit of length fifteen needs only two input bits. -/
private theorem short_fifteen : table 256 (2^15-1) (2^2) = 0 := by
  have hit : act 256 (2^15-1) 1 = 16 := by
    apply midpoint_action (j := 0) (u := 15) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have one : act 256 1 1 = 2 := by
    apply midpoint_action (j := 0) (u := 1) (by decide) (by decide) (by decide)
    rw [Nat.pow_zero,table_one]
  have step := act_intertwine 256 (2^15-1) 1 1
  rw [hit,one,table_one] at step
  rw [← at_least (Nat.le_refl _),← step,at_least (Nat.le_refl _)]
  rw [show (2^15-1+1)%2^256 = 2^15 by decide]
  have sq := short_square (n := 16) (x := 2^15) 2 rfl (by decide) (by decide)
  exact sq

/-- Repeating that digit gives the rank bound for the shift by 240 bits. -/
theorem last_shift_period (room : 256 < t)
    (fill : ∀ k, 1 ≤ k → k ≤ 65534 → table t 65534 k = repeatBits 16 16 k)
    (rank : table t 65534 (2^256) = 0) : table t (2^240-1) (2^32) = 0 := by
  have hit := pure_slack16 (y := 2^15-1) (i := 2) room fill rank
    (by decide) (by decide) (by decide) short_fifteen
  rw [repeat_trim _ (by decide : 15 ≤ 16) (by decide),repeatBits_last] at hit
  exact hit

end Laver.Dynamics.Diagonal
