import TheoremB.Products
import TheoremB.Sizing

/-! The four choices of y and the initial polynomial family in Theorem B(1). -/

namespace TheoremB.Polys
open Pair
set_option exponentiation.threshold 640

variable {b R L Y r d c : ℕ}

private theorem Site.small (h : Site b R L d Y r) (x : ℕ) (piece : Ready b Y L d r x) :
    Small b R (radius L) x := by
  obtain ⟨a,i,ap,div,bd,_,deg,rfl⟩ := piece
  have db := dvd_trans (dvd_mul_right b Y) div
  have dy := dvd_trans (dvd_mul_left Y b) div
  exact ⟨dvd_mul_of_dvd_left db _,
    h.yp.trans_le ((Nat.le_of_dvd ap dy).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.dp))),
    radius_fits h.lp h.dh bd deg⟩

private theorem Site.y_small (h : Site b R L d Y r) : Small b R (radius L) (Y*d^r) :=
  ⟨dvd_mul_of_dvd_left h.yd _,h.yp.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos h.dp)),
    radius_fits h.lp h.dh (pup h.lp h.yl (by decide)) (h.ru.trans (by decide))⟩

private theorem parameters (hb : 0 < b) (_hr : 2 ≤ R) (hc : c = 2*R+1)
    (hl : L = b*c*(c+1)) :
    b ≤ L ∧ R < L ∧ b ∣ L ∧ ∀ f, f = c ∨ f = c+1 → 0 < f ∧ f ≤ L ∧ b*f ∣ L := by
  have cp : 0 < c := by omega
  have lp : 0 < L := by rw [hl]; exact Nat.mul_pos (Nat.mul_pos hb cp) (Nat.succ_pos _)
  have bl : b ∣ L := by rw [hl]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have cl : c ∣ L := by rw [hl]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  refine ⟨Nat.le_of_dvd lp bl,Nat.lt_of_lt_of_le (by omega : R < c) (Nat.le_of_dvd lp cl),bl,?_⟩
  intro f hf
  have div : b*f ∣ L := by
    rw [hl]
    rcases hf with rfl|rfl
    · exact dvd_mul_right ..
    · rw [Nat.mul_right_comm]; exact dvd_mul_right ..
  exact ⟨by omega,Nat.le_of_dvd lp (dvd_trans (dvd_mul_left ..) div),div⟩

private theorem sites (hb : 0 < b) (hr : 2 ≤ R) (hc : c = 2*R+1)
    (hl : L = b*c*(c+1)) (hd : 0 < d) (dh : d ≤ H)
    (sz : 2*(3*L^316)+1 ≤ T)
    (y : ℕ) (hy : y = L*d ∨ y = c*(L*d) ∨ y = (c+1)*(L*d) ∨ y = c*(L*d)^2) :
    ∃ Y r, Site b R L d Y r ∧ y = Y*d^r := by
  obtain ⟨_,big,div,fac⟩ := parameters hb hr hc hl
  have lp := Nat.zero_lt_of_lt big
  have cl := (fac c (Or.inl rfl)).2.1
  have plain : L ≤ L^3 := Nat.le_self_pow (by decide) _
  have simple (f : ℕ) (hf : f = c ∨ f = c+1) : Site b R L d (f*L) 1 := by
    obtain ⟨fp,fl,_⟩ := fac f hf
    have bound : f*L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ fl
    exact ⟨hb,lp,hd,dh,dvd_mul_of_dvd_right div _,big.trans_le (Nat.le_mul_of_pos_left _ fp),
      pup lp bound (by decide),by decide,by decide,sz⟩
  rcases hy with rfl|rfl|rfl|rfl
  · exact ⟨L,1,⟨hb,lp,hd,dh,div,big,plain,by decide,by decide,sz⟩,by rw [Nat.pow_one]⟩
  · exact ⟨_,_,simple _ (Or.inl rfl),by rw [Nat.pow_one,Nat.mul_assoc]⟩
  · exact ⟨_,_,simple _ (Or.inr rfl),by rw [Nat.pow_one,Nat.mul_assoc]⟩
  · have sz' : c*L^2 ≤ L^3 :=
      (Nat.mul_le_mul_right _ cl).trans_eq (Nat.pow_succ').symm
    have big' : R < c*L^2 :=
      big.trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
    exact ⟨c*L^2,2,⟨hb,lp,hd,dh,dvd_mul_of_dvd_right (dvd_pow div (by decide : 2 ≠ 0)) _,
      big',sz',by decide,le_rfl,sz⟩,by rw [Nat.mul_pow,Nat.mul_assoc]⟩

theorem layout (hb : 1 ≤ b) (hb' : b ≤ tower 249) (hr : 2 ≤ R) (hr' : R ≤ tower 249) :
    Layout (allPolys T) b R (radius (unitSize b R)) := by
  let L := unitSize b R
  have sz : 2*(3*L^316)+1 ≤ T := small_scale hb' hr'
  obtain ⟨bl,_,div,fac⟩ := parameters hb hr rfl (show L = b*(2*R+1)*(2*R+1+1) from rfl)
  have lh : L ≤ H := by
    have small : L ≤ L^316 := Nat.le_self_pow (by decide) _
    exact Nat.le_trans (by omega : L ≤ T) H_large
  constructor
  · exact interval_room (T_large.trans H_large) (bl.trans lh)
      ((fac _ (Or.inl rfl)).2.1.trans lh) (radius_bound lh)
  · intro d hd dh
    refine ⟨L*d,?_⟩
    dsimp only
    intro y hy
    obtain ⟨Y,r,h,rfl⟩ := sites hb hr rfl rfl hd dh sz y hy
    exact ⟨h.y_small,_,h.rows div fac h.small⟩

end TheoremB.Polys
