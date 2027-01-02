import Seed

/-! Check column two at level nine and column four at level sixteen with the existing
sparse certificate. Monotonicity gives all eight positive inputs. -/
namespace Laver.Dynamics.Words

open Laver.Dynamics.Cert Classical

private def good (positive : Bool) (y : Nat) : Bool :=
  let a := 255-y
  if positive then
    Wide.data.known a 2 && Wide.data.known a 4 &&
      Wide.data.read a 2 % 512 != 0 && Wide.data.read a 4 == 0
  else byteLength a == 4

private def tally (positive : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tally positive n + if good positive n then 1 else 0

set_option maxRecDepth 4096 in
private theorem total (b : Bool) : 135 ≤ tally b 256 := by
  cases b <;> decide +kernel

private theorem good_bound {y r : Nat} (hy : y < 256) (le : r ≤ 8)
    (h : good (0 < r) y) : T 8 y r = 2 := by
  have fit : 255-y < 2^16 := by omega
  have ok := Wide.data.correct wide_valid (255-y) fit
  by_cases pos : 0 < r
  · simp only [good, decide_eq_true pos, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at h
    rw [Wide.data.read_correct wide_valid fit h.1.1.1 ok,
        Wide.data.read_correct wide_valid fit h.1.1.2 ok,
        show 512 = 2^9 by decide,project (by decide : 9 ≤ 16)] at h
    have lo := actual (m := 9) (w := 256+y) (by omega)
    have hi := actual (m := 16) (w := 65280+y) (by omega)
    rw [show 2^9-1-(256+y) = 255-y by omega] at lo
    rw [show 2^16-1-(65280+y) = 255-y by omega] at hi
    have nz := h.1.2
    have z := h.2
    rw [Ne,zero_iff,lo,show 2 = 2^1 by rfl,Nat.pow_dvd_pow_iff_le_right (by decide)] at nz
    rw [zero_iff,hi,show 4 = 2^2 by rfl,Nat.pow_dvd_pow_iff_le_right (by decide)] at z
    change ¬ T 8 y 1 ≤ 1 at nz
    change T 8 y 8 ≤ 2 at z
    have := T_mono (d := 8) hy (show 1 ≤ r from pos)
    have := T_mono (d := 8) hy le
    omega
  · have eq : r = 0 := by omega
    subst r
    have e := actual (m := 8) (w := y) hy
    change (byteLength (255-y) == 4) = true at h
    rw [beq_iff_eq, byteLength_eq _ (by omega)] at h
    change rowPeriod 8 (255-y) = 2^ell y at e
    rw [h] at e
    simp only [T, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
    exact Nat.le_antisymm
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq e.symm))
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_eq e))

theorem four_bytes {r : Nat} (le : r ≤ 8) :
    135 ≤ count (fun y ↦ T 8 y r = 2) 256 := by
  apply Nat.le_trans (total (0 < r))
  suffices ∀ n ≤ 256, tally (0 < r) n ≤ count (fun y ↦ T 8 y r = 2) n from
    this _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; exact Nat.le_refl _
  | succ n ih =>
    intro fit
    rw [tally,count]
    apply Nat.add_le_add (ih (by omega))
    split
    next h => rw [ite_eq_left (good_bound fit le h)]; exact Nat.le_refl _
    exact Nat.zero_le _

end Laver.Dynamics.Words
