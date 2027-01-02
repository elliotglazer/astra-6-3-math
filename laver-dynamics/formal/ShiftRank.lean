import Exceptional

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward

private theorem shifted_half {d e m : Nat} (k : Nat) (hd : d = 2^(2^k))
    (mult : d ∣ e) (fit : d ≤ e) (room : e < m) (cap : m ≤ d*d) :
    m ≤ act m (2^(e-1)) e := by
  let s := e-d
  have width : 2 ≤ d := hd ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos k)
  have align : d ∣ s := Nat.dvd_sub mult (Nat.dvd_refl _)
  have eq : s+d = e := Nat.sub_add_cancel fit
  have dy : IsDyadic d := ⟨_,hd⟩
  have bridges : AllUpperBridges d := hd.symm ▸ double_width_bridges k
  have pos := Nat.two_pow_pos s
  have half := Nat.pow_succ 2 (e-1)
  rw [show (e-1).succ = e by omega] at half
  have less := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ e-1 by omega)
  have word : (2^(e-1)+2^s-1)%2^(s+d) = 2^s*2^(d-1)+(2^s-1) := by
    rw [eq,← Nat.pow_add,show s+(d-1) = e-1 by omega,Nat.mod_eq_of_lt (by omega)]
    omega
  have digit := Nat.pow_succ 2 (d-1)
  rw [show (d-1).succ = d by omega] at digit
  have two : 2 ≤ 2^(d-1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ d-1 by omega)
  have hit := shifted_period_bound width dy align (by omega) (show d < m by omega)
    (Nat.le_refl _) (by omega) (bridges m (by omega)) _ _ (Nat.two_pow_pos (d-1))
    (by omega) word (by intro h; omega)
  have carry := shifted_action_bound dy align
    (Nat.pow_dvd_pow 2 (show s ≤ e-1 by omega)) m
  rw [eq,action_agree m _ e] at carry
  exact Nat.le_trans hit carry

theorem short_two (r : Nat) (hr : 1 ≤ r) :
    let e := 256^r
    table (256*e) (2^(e-1)-1) (2^2) = 0 := by
  let e := 256^r
  let m := 256*e
  let f := 2^r.log2
  have low : f ≤ r := Nat.log2_self_le (by omega)
  have high : r < f*2 := by simpa only [Nat.pow_succ] using Nat.lt_log2_self (n := r)
  have dyadic : 256^f = 2^(2^(3+r.log2)) := by rw [Nat.pow_add,Nat.pow_mul]
  have cap : m ≤ 256^f*256^f := by
    unfold m e
    rw [Nat.mul_comm,← Nat.pow_succ,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have width : 256 ≤ e := Nat.pow_le_pow_right (by decide : 0 < 256) hr
  have room : e < m := by unfold m; omega
  have bound := shifted_half _ dyadic (Nat.pow_dvd_pow 256 low)
    (Nat.pow_le_pow_right (by decide) low) room cap
  have hit : act m (2^(e-1)-1) 1 = e := by
    apply midpoint_action (j := 0) (u := e-1) (by omega) (by omega) (by omega)
    have double := Nat.pow_succ 2 (e-1)
    rw [show (e-1).succ = e by omega] at double
    rw [Nat.pow_zero,table_one,Nat.sub_add_cancel (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show e-1 < m by omega))]
    omega
  have one : act m 1 1 = 2 := by
    apply midpoint_action (j := 0) (u := 1) (by decide) (by omega) (by omega)
    rw [Nat.pow_zero,table_one,Nat.mod_eq_of_lt]
    · exact Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < m by omega)
  have step := act_intertwine m (2^(e-1)-1) 1 1
  rw [hit,one,table_one,Nat.sub_add_cancel (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (show e-1 < m by omega))] at step
  rw [step] at bound
  exact (zero_iff ..).mpr ((v_table (Nat.le_refl m) _ _).mp bound)

end Laver.Dynamics.Diagonal
