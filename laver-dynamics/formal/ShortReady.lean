import ShortRanks
import Transition
/-! F17 for a short label. The only external transition information
needed here is at half the first cubic cap. -/

namespace Laver.Dynamics.Diagonal
open Words Gamma11

-- Work at half the target level so seven doublings preserve the bound of 256
-- needed for the descent through strict witnesses.
set_option exponentiation.threshold 65536 in
private theorem half_special : table (2^23) (2^256-3) (2^256) = 0 := by
  have pre := complete_block (k := 1) (first_digit (by decide))
  have per := block_period (by decide : 1 ≤ 2) (by decide) pre
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 256 ≤ 256^2)
  have old : table (256^2) (2^256-3) (2^2) = 0 := by
    rw [zero_iff,per]
    exact Nat.dvd_refl _
  have ans := dyad_iterate 7 (a := 2^256-3) (d := 256^2) (i := 2) ⟨16,rfl⟩ ⟨1,rfl⟩
    (by omega : 2^256-3 < 2^(256^2)-1) old
  rwa [show 2^7*256^2 = 2^23 by decide,show 2^7*2 = 256 by decide] at ans

private theorem half_bound (first : Short (2^23) 256) (x : Nat) (lo : 1 ≤ x)
    (hi : x < 2^256-2) : 2^23 ≤ act (2^23) x 256 := by
  by_cases last : x = 2^256-3
  · subst x
    exact (at_least (Nat.le_refl _) _ _).mpr half_special
  rcases first x lo (by omega) with
      slack | ⟨b,j,z,_,_,_,xz,zh,hit,ge,prod⟩
  · exact Nat.le_trans ((at_least (Nat.le_refl _) _ _).mpr slack) (act_mono (by decide))
  have next := half_bound first z (by omega) zh
  have step := act_intertwine (2^23) x b j
  rw [prod,hit] at step
  exact Nat.le_trans next (Nat.le_trans (act_mono ge) (Nat.le_of_eq step))
termination_by 2^256-2-x
decreasing_by omega

private theorem last_ready : Transition (256*256) (2^256-2) := by
  have scale := scaling 3 (d := 256) rfl (m := 256*256*256) (by decide)
    (i := 256) (by decide)
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 257 ≤ 256*256)
  refine ⟨2^256-2,256,2^(256*256)-2^256,by decide,by omega,by decide,by omega,by omega,
    scale,Nat.le_of_eq scale.symm,?_⟩
  rw [show 256*(256*256) = 256*256*256 by decide,
    cube_repeat 3 (n := 256) rfl (2^256-2) (by decide)]
  have eq := penultimate 256 255
  rw [show 255+1 = 256 by decide] at eq
  exact eq

theorem short_ready {d x : Nat} (j : Nat) (hd : d = 2^(2^j)) (width : 256 ≤ d)
    (first : Short (2^23) 256) (lo : 1 ≤ x) (hi : x ≤ 2^d-2) : Ready (d*d) x := by
  by_cases base : d = 256
  · clear hd; subst d
    by_cases last : x = 2^256-2
    · subst x; exact Or.inr last_ready
    left
    have old := (at_least (Nat.le_refl _) _ _).mp (half_bound first x lo (by omega))
    have small {m : Nat} (h : 256 ≤ m) : x % 2^m < 2^m-1 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have := Nat.mod_le x (2^m)
      omega
    have step {m : Nat} (dy : IsDyadic m) (h : 256 ≤ m)
        (prior : table m x (2^256) = 0) := dyad_double dy ⟨8,rfl⟩ (small h) prior
    have hit := step (m := 2^23) ⟨23,rfl⟩ (by decide) old
    rw [show 2^23+2^23 = 256*(256*256) by decide, zero_iff] at hit
    rw [zero_iff]
    apply Nat.dvd_trans hit
    apply Nat.pow_dvd_pow
    decide
  left
  have sq : d*d = 2^(2^(j+1)) := by rw [hd,Nat.pow_succ 2 j,Nat.mul_two,Nat.pow_add]
  have big := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_right d (by omega : 0 < d))
  have hit := dyad_iterate 8 ⟨_,sq⟩ ⟨_,hd⟩ (by omega) (short_square j hd lo hi)
  have := Nat.mul_lt_mul_of_pos_right (by omega : 256 < d) (by omega : 0 < d)
  rw [zero_iff] at hit ⊢
  exact Nat.dvd_trans hit (Nat.pow_dvd_pow 2 (by omega))

end Laver.Dynamics.Diagonal
