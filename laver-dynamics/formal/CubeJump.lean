import Amplify
import DyadCut

/-! For a mixed upper half, use the first crossing of its right endpoint.
At the last cut the square estimate replaces one more doubling. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

theorem cube_jump {n d : Nat} (e : Nat) (hn : n = 2^(2^e)) (dy : IsDyadic d)
    (nd : n ≤ d) (fit : d+d ≤ n*n)
    (c : Nat) (lo : d ≤ act (n*n*n) c 0) (hi : act (n*n*n) c 0 < d+d)
    (bg : 2^d ≤ c % 2^(d+d)) :
    (if d+d = n*n then n*n*n else d+d+d+d) ≤ act (n*n*n) c d := by
  let m := n*n*n
  let f := J m c
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have lim := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at lim
  have room : n*n < m := by dsimp [m]; omega
  rw [← action_agree] at lo hi ⊢
  change d ≤ f 0 at lo
  change f 0 < d+d at hi
  have high : d+d ≤ f (d-1) := by
    apply Nat.le_of_not_gt
    intro bad
    have vis : f (d-1) < m := by omega
    have dist : f 0 + (d-1-0) ≤ f (d-1) := act_distance tables m c (Nat.zero_le _) vis
    have tight := consecutive_residue_lt tables (Nat.zero_le (d-1)) vis (by
      change f (d-1) = f 0 + (d-1-0); omega)
    change c % 2^(f (d-1)+1) < 2^(f 0) at tight
    rw [show f (d-1)+1 = d+d by omega, show f 0 = d by omega] at tight
    omega
  obtain ⟨r,small,hit,prior⟩ := least_bounded_hit (P := fun i ↦ d+d ≤ f i) (d-1) high
  have pos : 0 < r := by
    by_cases h : r = 0
    · rw [h] at hit; omega
    · omega
  obtain ⟨k,dk⟩ := dy
  have kp : 1 ≤ k := by
    by_cases h : k = 0
    · rw [h] at dk; omega
    · omega
  obtain ⟨i,ik,l,u⟩ := dyadic_interval (n := d) (r := r) (k-1)
    (by rw [Nat.sub_add_cancel kp,← dk]; omega) (by omega)
  obtain ⟨b,data⟩ := dyadic_anchors tables k m (by omega) i (by omega)
  rw [← dk] at data
  obtain ⟨sig,_,last⟩ := data
  let z := (tables m).mul c b
  have zs : signature m z = f (d-2^(i+1)) :=
    (signature_mul tables m c b).trans (congrArg f sig)
  have lower : d ≤ signature m z := by
    rw [zs]; exact Nat.le_trans lo (FiniteTable.act_mono tables m c (Nat.zero_le _))
  have upper : signature m z < d+d := by rw [zs]; exact Nat.lt_of_not_ge (prior _ l)
  have step := act_application tables m c b (d-2^i)
  rw [last] at step
  refine Nat.le_trans ?_ (Nat.le_trans (FiniteTable.act_mono tables m z
    (Nat.le_trans hit (FiniteTable.act_mono tables m c u))) (Nat.le_of_eq step))
  split
  next eq =>
    rw [eq] at upper ⊢
    have sq : n*n = 2^(2^(e+1)) := by rw [hn,Nat.pow_succ 2 e,Nat.mul_two,Nat.pow_add]
    exact mixed_cap (z := z) (e+1) sq (by omega) room
      (Nat.mul_le_mul_left _ (by omega)) (Nat.lt_of_lt_of_le (by omega : 0 < d) lower) upper
  next =>
    have dy2 : IsDyadic (d+d) := ⟨k+1,by rw [Nat.pow_succ,← dk,Nat.mul_two]⟩
    have nz : z % 2^(d+d) ≠ 0 := fun h ↦ Nat.not_le_of_lt upper
      ((le_signature m z _ (by omega)).mpr h)
    rw [action_agree, Nat.add_assoc (d+d) d d]
    exact dyad_cross dy2 (by dsimp [m]; omega) nz

end Laver.Dynamics.Diagonal
