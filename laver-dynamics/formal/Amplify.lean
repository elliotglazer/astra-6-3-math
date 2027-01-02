import Midpoint
import LowFill

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

private theorem first_pair {m n : Nat} (width : 2 ≤ n) (room : n < m) :
    ∃ c, signature m c = 0 ∧ J m c 1 = n := by
  have big : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) width
  refine ⟨2^n-3, ?_, act_of_lower_entry tables room (row_minus_three_at_two tables n width)⟩
  have first : J m (2^n-3) 0 = 1 := by
    rw [FiniteTable.act_zero, show 2^n-3+1 = 2^n-2^1 by omega]
    exact dyadic_tail_signature m n 1 (by omega) (by omega)
  apply Nat.eq_zero_of_not_pos
  intro h
  have := fixes_below_signature tables m (2^n-3) 0 h
  omega

theorem mixed_cap {m q z : Nat} (e : Nat) (hq : q = 2^(2^e))
    (width : 2 ≤ q) (room : q < m) (cap : m ≤ q*q)
    (pos : 0 < signature m z) (small : signature m z < q) : m ≤ J m z q := by
  have nz : z%2^q ≠ 0 := fun h ↦ Nat.not_le_of_lt small
    ((le_signature m z q (by omega)).mpr h)
  have even := (le_signature m z 1 (by omega)).mp pos
  have rem := Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (show 1 ≤ q by omega))
  have parity := Nat.pow_succ 2 (q-1)
  rw [show (q-1).succ = q by omega] at parity
  have bound := Nat.mod_lt z (Nat.two_pow_pos q)
  have bridges : AllUpperBridges q := hq.symm ▸ double_width_bridges e
  exact shifted_period_bound width ⟨_,hq⟩ (Nat.dvd_zero q) (by omega) room
    (Nat.le_refl _) (by omega) (bridges m room) z (z%2^q) (by omega) (by omega)
    (by simp) (by intro h; omega)

theorem cube_amp {n a : Nat} (e : Nat) (hn : n = 2^(2^e)) (first : act (n*n*n) a 0 < n)
    (low : 0 < act (n*n*n) a 1) (high : n*n ≤ act (n*n*n) a (n-1)) :
    table (n*n*n) a (2^n) = 0 := by
  let m := n*n*n
  let f := J m a
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq := Nat.mul_le_mul_left n width
  have cube := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at sq cube
  have room : n*n < m := by unfold m; omega
  rw [← action_agree] at first low high
  change f 0 < n at first
  change 0 < f 1 at low
  change n*n ≤ f (n-1) at high
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  change m ≤ f n
  apply Nat.le_of_not_gt
  intro vis
  obtain ⟨r,short,hit,prior⟩ :=
    least_bounded_hit (P := fun i ↦ n*n ≤ f i) (n-1) high
  have rp : 0 < r := by
    by_cases h : r = 0
    · rw [h] at hit; omega
    · omega
  have pair : ∃ α β c, α < r ∧ r ≤ β ∧ signature m c = α ∧ J m c β = n ∧ 0 < f α := by
    by_cases h : r = 1
    · rw [h] at hit
      obtain ⟨c,sig,last⟩ := first_pair width (show n < m by omega)
      refine ⟨0,1,c,rp,by omega,sig,last,?_⟩
      apply Nat.pos_of_ne_zero
      intro zero
      have lin : f 0 + (f 1 - f 0)*n ≤ f n := linear_growth tables m a n vis
      rw [zero,Nat.sub_zero,Nat.zero_add] at lin
      exact Nat.not_le_of_lt vis (Nat.le_trans (Nat.mul_le_mul_right n hit) lin)
    · have bridges : AllUpperBridges n := hn.symm ▸ double_width_bridges e
      obtain ⟨α,β,c,p,l,u,sig,_,last⟩ := bridges m (by omega) r (by omega) (by omega)
      exact ⟨α,β,c,l,u,sig,last,Nat.lt_of_lt_of_le low (FiniteTable.act_mono tables m a p)⟩
  obtain ⟨α,β,c,l,u,sig,last,pos⟩ := pair
  let z := (tables m).mul a c
  have zs : signature m z = f α := (signature_mul tables m a c).trans (congrArg f sig)
  have hq : n*n = 2^(2^(e+1)) := by rw [hn,Nat.pow_succ 2 e,Nat.mul_two,Nat.pow_add]
  have bound := mixed_cap (z := z) (e+1) hq (by omega) room
    (Nat.mul_le_mul_left _ (by omega)) (zs.symm ▸ pos) (zs.symm ▸ Nat.lt_of_not_ge (prior α l))
  have step := act_application tables m a c β
  rw [last] at step
  exact Nat.not_le_of_lt vis (Nat.le_trans bound (Nat.le_trans
    (FiniteTable.act_mono tables m z (Nat.le_trans hit (FiniteTable.act_mono tables m a u)))
    (Nat.le_of_eq step)))

theorem cube_guard {n : Nat} (e : Nat) (hn : n = 2^(2^e))
    (terminal : ∀ a, a % 2^n = 2^n-2 → 2^n ≤ a % 2^(n*n) → table (n*n*n) a (2^n) = 0)
    (a : Nat) (lo : 0 < a % 2^n) (hi : a % 2^n ≤ 2^n-2) (bg : 2^n ≤ a % 2^(n*n)) :
    table (n*n*n) a (2^n) = 0 := by
  by_cases last : a % 2^n = 2^n-2
  · exact terminal a last bg
  let m := n*n*n
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq := Nat.mul_le_mul_left n width
  have cube := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at sq cube
  have room : n*n < m := by unfold m; omega
  have bridges : AllUpperBridges n := hn.symm ▸ double_width_bridges e
  obtain ⟨z,y,β,inc,top,rep,_,passed,link,c,row⟩ :=
    shifted_crossing_with_row tables width (s := 0) (a := a) (by omega)
      (show n < m by omega) (bridges m (by omega)) lo (by omega) (by simp)
  simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] at rep passed
  have nz : z%2^(n*n) ≠ 0 := by
    intro zero
    have proj := Nat.mod_mod_of_dvd z (Nat.pow_dvd_pow 2 (show n ≤ n*n by omega))
    rw [zero,Nat.zero_mod,rep] at proj
    omega
  have more : a%2^(n*n) < z%2^(n*n) := by
    rw [row] at nz ⊢
    exact left_residue_lt tables (by omega) nz
  have next := cube_guard e hn terminal z (by omega) (by omega) (by omega)
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)] at next ⊢
  exact Nat.le_trans next (Nat.le_trans (FiniteTable.act_mono tables m z passed)
    (Nat.le_of_eq link))
termination_by 2^n-1-a%2^n
decreasing_by
  simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] at rep
  omega

end Laver.Dynamics.Diagonal
