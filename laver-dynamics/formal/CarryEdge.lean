import Thirteen

/-! Transport a jump along one edge of the carry calculation. -/
namespace Laver.Dynamics
open Words Diagonal Gamma11 Gamma11.Backward

private theorem jump_test {x i r : Nat} (hr : r ≤ 16) :
    r ≤ act 257 x i ↔ table 16 x (2^i) % 2^r = 0 := by
  rw [at_least (by omega : r ≤ 257),project hr]

theorem jump_witness {w i j : Nat} (hj : j < 16)
    (a : table 16 w (2^i) % 2^j = 0) (b : table 16 w (2^i) % 2^(j+1) ≠ 0) :
    act 257 w i = j := by
  rw [← jump_test (Nat.le_of_lt hj)] at a
  have : ¬ j+1 ≤ act 257 w i := fun h ↦ b ((jump_test hj).mp h)
  omega

theorem jump_fourteen : act 257 14 4 = 16 :=
  scaling 1 (d := 4) rfl (by decide) (by decide)

private theorem jump_seed {a z : Nat} (hz : a % 65536 = z)
    (lo : 1 ≤ z) (hi : z ≤ 65534) : 256 ≤ act 257 a 16 := by
  rw [← action_agree]
  exact shifted_period_bound (by decide : 2 ≤ 16) ⟨4,rfl⟩ (Nat.dvd_zero 16)
    (by decide) (by decide) (by decide) (by decide) (double_width_bridges 2 _ (by decide))
    a z lo hi (by rw [Nat.pow_zero,Nat.one_mul,Nat.sub_self,Nat.add_zero]; exact hz)
    (by intro h; omega)

/-- Either the target already reaches 257 or the 16-bit seed reaches 256,
in which case one more action input suffices. -/
theorem jump_edge {x y w i j u : Nat} (hw : act 257 w i = j) (hy : x % 65536 = y)
    (mode : (u = j ∧ ∃ r, r ≤ 16 ∧ table 16 y (2^i) % 2^r = 0 ∧
        (∀ a, a % 65536 = table 16 y w → 257 ≤ act 257 a r)) ∨
      (u = j+1 ∧ table 16 y (2^i) = 0 ∧ 1 ≤ table 16 y w ∧ table 16 y w ≤ 65534)) :
    257 ≤ act 257 x u := by
  have low (k : Nat) : table 16 y k = table 16 x k := by
    rw [← hy]
    exact table_mod_left 16 x k
  have word : table 257 x w % 65536 = table 16 y w := by
    rw [low]
    exact project (by decide : 16 ≤ 257) x w
  have carry := act_intertwine 257 x w i
  rw [hw] at carry
  rcases mode with ⟨rfl,r,hr,test,hit⟩ | ⟨rfl,test,lo,hi⟩
  · rw [low,← jump_test hr] at test
    rw [← carry]
    exact Nat.le_trans (hit _ word) (act_mono test)
  · rw [low,← at_least (by decide : 16 ≤ 257)] at test
    have base : 256 ≤ act 257 x j := by
      rw [← carry]
      exact Nat.le_trans (jump_seed word lo hi) (act_mono test)
    by_cases h : act 257 x j < 257
    · exact Nat.lt_of_le_of_lt base (act_strict h (Nat.lt_succ_self j))
    exact Nat.le_trans (by omega : 257 ≤ act 257 x j) (act_mono (Nat.le_succ _))

end Laver.Dynamics
