import Repeated

/-! Transport through a repeated digit in F17. -/
namespace Laver.Dynamics.Diagonal
open Gamma11

variable {d e y : Nat}

theorem repeat_exception (d : Nat) {a : Nat} (le : a ≤ e) :
    repeatBits d e (2^e-2^a) = 2^(e*d)-2^(a*d) := by
  have eq : a+(e-a) = e := Nat.add_sub_of_le le
  have split : 2^e-2^a = 0 + 2^a*(2^(e-a)-1) := by
    rw [Nat.zero_add,Nat.mul_sub,Nat.mul_one,← Nat.pow_add,eq]
  rw [split,repeat_split d a _ _ _ le (Nat.two_pow_pos _),
    repeatBits_zero,repeatBits_last,Nat.zero_add,Nat.mul_sub,Nat.mul_one,
    ← Nat.pow_add,← Nat.add_mul,eq]

theorem pure_ready (j : Nat) (hd : d = 2^(2^j)) (lo : 256 ≤ e) (le : e ≤ d)
    (pos : 1 ≤ y) (top : y ≤ 2^e-2) (step : Ready e y) :
    Ready (e*d) (repeatBits d e y) := by
  have fit : 256*e ≤ d*d := Nat.mul_le_mul (by omega) le
  have hk : 1 ≤ 256*e := by omega
  have kd : 256*e ≤ 256*e*d := Nat.le_mul_of_pos_right _ (by omega)
  have room : e ≤ 256*e := by omega
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) room
  have yfit : y < 2^e := by omega
  have entry (u : Nat) (hu : u < 2^e) :
      repeatBits d e u = table (256*e*d) (2^d-2) u := by
    rw [cube_at j hd fit (by omega : u < 2^(256*e)),repeat_trim _ room hu]
  have action (u β : Nat) (hu : u < 2^e) (hβ : β < e) :
      act (256*(e*d)) (repeatBits d e u) (β*d) = act (256*e) u β * d := by
    rw [← Nat.mul_assoc,entry u hu,repeat_action j hd fit hk _ _ (by omega)]
  have dp : 0 < d := by omega
  rcases step with slack | trans
  · left
    have hit := repeat_slack j hd fit hk (by omega : e-1 ≤ 256*e)
      (by omega : y < 2^(256*e)) slack
    rw [repeat_trim _ room yfit,Nat.mul_assoc 256] at hit
    have lt := Nat.mul_lt_mul_of_pos_right (by omega : e-1 < e) dp
    rw [zero_iff]
    exact Nat.dvd_trans ((zero_iff ..).mp hit) (Nat.pow_dvd_pow _ (by omega))
  obtain ⟨b,β,z,bp,bt,beta,inc,zt,bhit,yhit,prod⟩ := trans
  have size := Nat.le_trans room fit
  have ep : 1 ≤ e := by omega
  obtain ⟨bl,bh⟩ := repeat_range j hd size ep bp bt
  have zh := (repeat_range j hd size ep (by omega : 1 ≤ z) zt).2
  right
  refine ⟨repeatBits d e b,β*d,repeatBits d e z,bl,bh,
    Nat.mul_lt_mul_of_pos_right beta dp,repeat_strict j hd size ep inc (by omega),zh,?_,?_,?_⟩
  · rw [action b β (by omega) beta,bhit]
  · rw [action y β yfit beta]
    exact Nat.mul_le_mul_right _ yhit
  · rw [← Nat.mul_assoc,entry y yfit,entry b (by omega),entry z (by omega),← ld]
    apply forget (by rw [cube_period j hd fit hk]; exact Nat.dvd_refl _)
    rw [project kd,prod,Nat.mod_eq_of_lt (by omega)]

end Laver.Dynamics.Diagonal
