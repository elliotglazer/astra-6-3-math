import Stopping

/-! Finite coupling of the row periods at widths d and d². -/
namespace Laver.Dynamics.Words
open Gamma11 Classical

theorem jump {d i j : Nat} (dy : IsDyadic d) (sq : Square d)
    (hi : 2^d*i+j < 2^(d*d)) (hj : j < 2^d)
    (mix : Mixed d (i % 2^d)) (ok : ¬Fails d j) :
    ell (2^d*i+j) = ell j := by
  have lim := sq d (2^d*i) (Nat.dvd_refl _) (Nat.dvd_mul_right _ _) (by omega)
    (by rwa [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)])
  have eq := block dy (Nat.dvd_zero _) (X := 2^d*i)
    (by rw [Nat.zero_add]; exact Nat.dvd_mul_right _ _) hj lim
  simpa using eq.trans (reset hj ok lim)

theorem one_jump {d : Nat} (dy : IsDyadic d) (sq : Square d) (hd : 2 ≤ d) :
    count (fun w => ell w ≠ ell (w % 2^d)) (2^(d*d)) ≤ 2^(d*d-d)*(bad d+2) := by
  have dd : d+d ≤ d*d := by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ hd
  have len : 2^(d*d-d) = 2^d*2^(d*d-d-d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have few : count (fun i => ¬Mixed d (i % 2^d)) (2^(d*d-d)) ≤ 2^(d*d-d-d)*2 := by
    rw [len]
    refine Nat.le_trans ?_ (Nat.mul_le_mul (count_le (fun _ => True) _) (homogeneous d))
    apply product_le
    intro i _ j hj
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact fun h => ⟨trivial, h⟩
  have split : 2^(d*d) = 2^d*2^(d*d-d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  rw [split, Nat.mul_add]
  refine Nat.le_trans (grid (q := fun i => ¬Mixed d (i % 2^d)) (b := 2^d) ?_)
    (Nat.add_le_add_left ?_ _)
  · intro i hi
    split
    · exact Nat.le_trans (count_le _ _) (Nat.le_add_left ..)
    next h =>
      rw [Nat.add_zero]
      refine mono ?_
      intro j hj ne eq
      have fit := Nat.mul_le_mul_left (2^d) hi
      rw [Nat.mul_succ, ← split] at fit
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at ne
      exact ne (jump dy sq (by omega) hj (Classical.byContradiction h) (fun f => f eq))
  · refine Nat.le_trans (Nat.mul_le_mul_right _ few) ?_
    rw [len]
    exact Nat.le_of_eq (by ac_rfl)

end Laver.Dynamics.Words
