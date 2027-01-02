import Transition

namespace Laver.Dynamics.Diagonal
open Words Gamma11

private theorem shift_hit {d t m : Nat} (width : 2 ≤ d) (room : t+d ≤ m)
    (fill : ∀ u, 1 ≤ u → u < 2^d → table m (2^t-1) u = 2^t*u) :
    act m (2^t-1) d = t+d := by
  have big : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) width
  have last := fill (2^d-1) (by omega) (by omega)
  rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add] at last
  have pos := Nat.two_pow_pos t
  rw [act,← Nat.sub_add_cancel (show 1 ≤ 2^d by omega),table_step,last,
    Nat.sub_add_cancel pos,act_spec,v_pow (by omega),run_action (by omega) room]

theorem shift_ready {d e y : Nat} (dy : IsDyadic d) (lo : 256 ≤ e) (le : e ≤ d)
    (pos : 1 ≤ y) (top : y ≤ 2^d-2)
    (small : table (2*d) y (2^(d-1)) = 0 ∨ Transition d y) :
    let t := (e-1)*d
    let m := 256*(e*d)
    let L := 2^t-1
    (∀ u, 1 ≤ u → u < 2^d → table m L u = 2^t*u) →
    (∀ u, 1 ≤ u → u ≤ 2^d-2 → table m (2^t*u+2^t-1) (2^d) = 0) →
    table m L (2^(2*d)) = 0 → Ready (e*d) (2^t*y) := by
  intro t m L fill guard period
  have eq : t+d = e*d := by
    unfold t
    rw [← Nat.succ_mul,show (e-1).succ = e by omega]
  have room : 256*d ≤ m := by unfold m; omega
  have tm : t+d ≤ m := by unfold m; omega
  have mult : d ∣ t := Nat.dvd_mul_left _ _
  have rank := (zero_iff ..).mp period
  have point (u : Nat) (p : 1 ≤ u) (h : u ≤ 2^d-2) :
      comp m L u = 2^t*u+2^t-1 := by
    simpa only [Nat.zero_add] using old_comp (H := 0) (l := t) (w := d) (t := m)
      (fun i pi hi ↦ by simpa only [Nat.zero_add] using fill i pi (by omega)) p h
  have product (i : Nat) :
      table m (2^t*y) (2^t*i) = table m L (table m y i) := by
    rw [insertion_endpoint dy mult (by omega) (Nat.dvd_mul_right _ _) (guard y pos top),
      ← point y pos top,comp_table]
  rcases small with slack | trans
  · left
    change table m (2^t*y) _ = 0
    rw [show e*d-1 = t+(d-1) by omega,Nat.pow_add,product]
    exact (forget rank (b := 0) (by rw [project (by omega),slack,Nat.zero_mod])).trans
      (table_col_zero ..)
  obtain ⟨b,β,z,bp,bt,beta,inc,zt,bhit,yhit,entry⟩ := trans
  have action (u : Nat) (p : 1 ≤ u) (h : u ≤ 2^d-2) :
      act m (2^t*u) (t+β) = act m L (act m u β) := by
    rw [insertion_action dy mult (by omega) (Nat.dvd_mul_right _ _) (guard u p h),
      ← point u p h,act_comp]
  have hit : act m L d = e*d := (shift_hit (by omega) tm fill).trans eq
  have two : 2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ t by unfold t; exact Nat.mul_pos (by omega) (by omega))
  have bound (u : Nat) (h : u ≤ 2^d-2) : 2^t*u ≤ 2^(e*d)-2 := by
    have big : 4 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ d by omega)
    have aux := Nat.mul_le_mul_left (2^t) (show u+1 ≤ 2^d by omega)
    rw [Nat.mul_succ,← Nat.pow_add,eq] at aux
    omega
  right
  refine ⟨2^t*b,t+β,2^t*z,Nat.mul_pos (Nat.two_pow_pos _) bp,bound b bt,by omega,
    Nat.mul_lt_mul_of_pos_left inc (Nat.two_pow_pos _),bound z zt,?_,?_,?_⟩
  · change act m _ _ = _
    rw [action b bp bt,persist (by omega) room bhit,hit]
  · change e*d ≤ act m _ _
    rw [action y pos top,← hit]
    exact act_mono (Nat.le_trans yhit (extend room y β))
  · change table m _ _ = _
    rw [product,forget rank (b := z) (by
      rw [project (by omega),← entry,project (by omega)]),fill z (by omega) (by omega)]

end Laver.Dynamics.Diagonal
