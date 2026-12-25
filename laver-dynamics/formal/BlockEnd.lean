import Diagonal
namespace Laver.Dynamics.Diagonal
open Gamma11

theorem penultimate (w n : Nat) :
    repeatBits w (n+1) (2^(n+1)-2) = 2^((n+1)*w)-2^w := by
  have := Nat.two_pow_pos n
  rw [Nat.pow_succ 2 n, repeatBits, ite_eq_left (by omega : (2^n*2-2)%2 = 0),
    show (2^n*2-2)/2 = 2^n-1 by omega, repeatBits_last, Nat.succ_mul, Nat.pow_add]
  simp only [Nat.mul_sub, Nat.one_mul, Nat.zero_add, Nat.mul_comm]

theorem next_half {k t : Nat} (lo : 256^k < t) (hi : t ≤ 256^(k+1))
    (pre : ∀ i, i < 2^k → table t (2^256-3) i = pi 256 k i) :
    table t (2^256-3) (2^k) = 2^t - 2^(256^k) := by
  have pos := Nat.two_pow_pos k
  rw [Nat.pow_succ'] at hi
  rw [← Nat.sub_add_cancel pos, table_step, pre _ (by omega), ones (by decide),
    show 2^256-3+1 = 2^256-2 by decide, ← Laver.project hi, wide_repeat _ _ (by decide),
    penultimate _ 255, show 255+1 = 256 by rfl]
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) lo
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have d := Nat.dvd_sub (Nat.pow_dvd_pow 2 hi) (Nat.dvd_refl _)
  rw [show 2^((256)*256^k)-2^(256^k) =
      (2^(256*256^k)-2^t)+(2^t-2^(256^k)) by omega,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd d, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (256^k); omega)]

theorem complete_block {k : Nat}
    (pre : ∀ i, i < 2^k → table (256^(k+1)) (2^256-3) i = pi 256 k i) :
    ∀ i, i < 2^(k+1) → table (256^(k+1)) (2^256-3) i = pi 256 (k+1) i := by
  intro i hi
  by_cases small : i < 2^k
  · rw [low _ small, pre _ small]
  have lo := Nat.le_of_not_lt small
  have room : 256^k < 256^(k+1) := Nat.pow_lt_pow_right (by decide : 1 < 256) (Nat.lt_succ_self k)
  have mid := next_half room (Nat.le_refl _) pre
  have early : k+1 ≤ 256^(k+1) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 256) _)
  have per := (old_rank room early mid).1
  have down := before lo (per.symm ▸ hi : i < rowPeriod (256^(k+1)) (2^256-3))
  rw [mid] at down
  have up := table_lt (256^(k+1)) (2^256-3) i
  have align := Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_of_lt room)) (Nat.dvd_refl _)
  have short : rowPeriod (256^k) (2^256-3) ∣ 2^k := by
    rw [← zero_iff, ← Laver.project (Nat.le_of_lt room), mid, Nat.mod_eq_zero_of_dvd align]
  have fit : i-2^k < 2^k := by rw [Nat.pow_succ] at hi; omega
  have proj := Laver.project (Nat.le_of_lt room) (2^256-3) i
  have red := Laver.project (Nat.le_of_lt room) (2^256-3) (i-2^k)
  have pos := Nat.two_pow_pos k
  have bound := before (show i-2^k ≤ 2^k-1 by omega)
    (show 2^k-1 < rowPeriod (256^(k+1)) (2^256-3) by rw [per]; omega)
  rw [pre _ fit, pre _ (by omega), ones (by decide)] at bound
  have size := Nat.two_pow_pos (256^k)
  rw [pre _ fit, Nat.mod_eq_of_lt (by omega)] at red
  have res := skip_period short (i-2^k)
  rw [Nat.add_sub_of_le lo] at res
  let D := 2^(256^(k+1))-2^(256^k)
  let x := table (256^(k+1)) (2^256-3) i
  have split : x = D+(x-D) := by unfold x D; omega
  have diff : x-D < 2^(256^k) := by unfold x D; omega
  change x % 2^(256^k) = _ at proj
  change 2^(256^k) ∣ D at align
  rw [res, ← red, split, Nat.add_mod, Nat.mod_eq_zero_of_dvd align, Nat.zero_add,
    Nat.mod_mod, Nat.mod_eq_of_lt diff] at proj
  rw [high _ lo hi, digit, ← proj]
  exact split

end Laver.Dynamics.Diagonal
