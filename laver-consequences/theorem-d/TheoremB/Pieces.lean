import TheoremB.Represent

/-! A monomial whose coefficient contains the factors b and Y, with degree
strictly larger than that of y = Y d^r. This makes the quotient by b times y integral. -/

namespace TheoremB.Polys
set_option exponentiation.threshold 400

variable {b Y R L d r i j k l p v f : ℕ}

def Piece (b Y L d r i j p : ℕ) :=
  ∃ a h : ℕ, 0 < a ∧ b*Y ∣ a ∧ a ≤ L^i ∧ r < h ∧ h ≤ j ∧ p = a*d^h

theorem Piece.weaken (h : Piece b Y L d r i j p) (hl : 0 < L) (ik : i ≤ k) (jl : j ≤ l) :
    Piece b Y L d r k l p := by
  obtain ⟨a,t,pos,div,bd,gt,le,rfl⟩ := h
  exact ⟨a,t,pos,div,bd.trans (Nat.pow_le_pow_right hl ik),gt,le.trans jl,rfl⟩

theorem Piece.mul (hp : Piece b Y L d r i j p) (hv : Piece b Y L d r k l v) :
    Piece b Y L d r (i+k) (j+l) (p*v) := by
  obtain ⟨a,t,pos,div,bd,gt,le,rfl⟩ := hp
  obtain ⟨c,u,pos',_,bd',_,le',rfl⟩ := hv
  exact ⟨a*c,t+u,Nat.mul_pos pos pos',dvd_mul_of_dvd_left div _,
    (Nat.mul_le_mul bd bd').trans_eq (Nat.pow_add ..).symm,by omega,by omega,
    by rw [Nat.pow_add]; ac_rfl⟩

theorem Piece.scale (hp : Piece b Y L d r i j p) (hf : 0 < f) (fl : f ≤ L) :
    Piece b Y L d r (i+1) j (f*p) := by
  obtain ⟨a,t,pos,div,bd,gt,le,rfl⟩ := hp
  exact ⟨f*a,t,Nat.mul_pos hf pos,dvd_mul_of_dvd_right div _,
    (Nat.mul_le_mul fl bd).trans_eq (Nat.pow_succ' ..).symm,gt,le,Nat.mul_assoc .. |>.symm⟩

theorem Piece.pow (hp : Piece b Y L d r i j p) (hk : 0 < k) :
    Piece b Y L d r (i*k) (j*k) (p^k) := by
  obtain ⟨a,t,pos,div,bd,gt,le,rfl⟩ := hp
  exact ⟨a^k,t*k,Nat.pow_pos pos,dvd_pow div hk.ne',
    (Nat.pow_le_pow_left bd k).trans_eq (Nat.pow_mul ..).symm,
    gt.trans_le (Nat.le_mul_of_pos_right _ hk),Nat.mul_le_mul_right _ le,
    by rw [Nat.mul_pow,Nat.pow_mul]⟩

theorem Piece.split (hp : Piece b Y L d r 316 180 p) :
    Split b d (L^316) (Y*d^r) p := by
  obtain ⟨a,t,pos,div,bd,gt,le,rfl⟩ := hp
  have d1 := dvd_trans (dvd_mul_right b Y) div
  refine ⟨repr_mono d1 bd (by omega) (by omega),?_⟩
  obtain ⟨u,rfl⟩ := div
  have h : b*u ≤ L^316 := by
    apply Nat.le_trans _ bd
    rw [Nat.mul_right_comm]
    have hy : 0 < Y := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at pos
    exact Nat.le_mul_of_pos_right _ hy
  refine ⟨b*u*d^(t-r),?_,dvd_mul_of_dvd_left (dvd_mul_right ..) _,
    repr_mono (dvd_mul_right ..) h (by omega) (by omega)⟩
  have e : d^t = d^r*d^(t-r) := by rw [← Nat.pow_add,Nat.add_sub_of_le gt.le]
  rw [e]; ac_rfl

structure Site (b R L d Y r : ℕ) : Prop where
  bp : 0 < b
  lp : 0 < L
  dp : 0 < d
  dh : d ≤ H
  yd : b ∣ Y
  yp : R < Y
  yl : Y ≤ L^3
  rp : 0 < r
  ru : r ≤ 2
  size : 2*(3*L^316)+1 ≤ T

theorem Site.square (h : Site b R L d Y r) (hf : 0 < f) (fl : f ≤ L) (div : b ∣ f) :
    Piece b Y L d r 7 4 (f*(Y*d^r)^2) := by
  have hy := Nat.zero_lt_of_lt h.yp
  have bd := Nat.mul_le_mul fl (Nat.pow_le_pow_left h.yl 2)
  have r1 := h.rp
  have r2 := h.ru
  refine ⟨f*Y^2,r*2,Nat.mul_pos hf (Nat.pow_pos hy),?_,?_,by omega,by omega,?_⟩
  · exact mul_dvd_mul div (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rw [← Nat.pow_mul,← Nat.pow_succ'] at bd; exact bd
  · rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]

end TheoremB.Polys
