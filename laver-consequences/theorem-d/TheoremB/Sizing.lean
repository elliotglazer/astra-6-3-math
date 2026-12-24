import TheoremB.Coloring

/-! Numerical room for the initial family and for the final translated interval. -/

namespace TheoremB.Polys
open Progression

set_option exponentiation.threshold 8320

variable {b c R x y u v i j L : ℕ}

def unitSize (b R : ℕ) := b * (2*R+1) * (2*R+1+1)

theorem H_large : T ≤ H := by
  have := P_min (List.replicate 200 T) 2 T
  rw [P,run_full] at this
  exact this

theorem pmul (h : u ≤ x^i) (g : v ≤ x^j) : u*v ≤ x^(i+j) :=
  (Nat.mul_le_mul h g).trans_eq (Nat.pow_add ..).symm

theorem pup (pos : 0 < x) (h : u ≤ x^i) (ij : i ≤ j) : u ≤ x^j :=
  h.trans (Nat.pow_le_pow_right pos ij)

private theorem scaling {a N t : ℕ} (large : 120 ≤ a) (e : N = 2^a) (f : t = 2^N)
    (hb : b ≤ N) (hr : R ≤ N) : 2*(3*unitSize b R^316)+1 ≤ t := by
  have en : a*2000 ≤ 2^a := by
    clear e f
    induction a, large using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
      rw [Nat.succ_mul,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add ih ((Nat.le_mul_of_pos_left _ (by omega : 0 < a)).trans ih)
  have h : N^2000 ≤ t := by
    rw [f,e,← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) en
  have g : 120 ≤ N := large.trans (by rw [e]; exact Nat.lt_two_pow_self.le)
  clear en large e f
  have p : 2*R+1+1 ≤ N^2 := by nlinarith
  have L : unitSize b R ≤ N^5 :=
    pmul (pmul (show b ≤ N^1 by simpa) (show 2*R+1 ≤ N^2 by omega)) p
  have l : unitSize b R^316 ≤ N^1580 :=
    (Nat.pow_le_pow_left L 316).trans_eq (Nat.pow_mul _ 5 316).symm
  have r : 7*N^1580 ≤ N^2000 :=
    pup (by omega) (pmul (show 7 ≤ N^1 by rw [Nat.pow_one]; omega) (le_refl (N^1580))) (by decide)
  have pos : 0 < N^1580 := Nat.pow_pos (by omega)
  exact Nat.le_trans (by omega) h

theorem small_scale (hb : b ≤ tower 249) (hr : R ≤ tower 249) :
    2*(3*unitSize b R^316)+1 ≤ T := by
  have aux (j : ℕ) (hj : 4 ≤ j) (hb : b ≤ tower (j+1)) (hr : R ≤ tower (j+1)) :
      2*(3*unitSize b R^316)+1 ≤ tower (j+1+1) :=
    scaling ((by decide : 120 ≤ tower 4).trans (tower_mono hj))
      (tower_succ j) (tower_succ (j+1)) hb hr
  unfold T
  exact (aux 248 (by decide) (hb.trans (tower_mono (by decide)))
    (hr.trans (tower_mono (by decide)))).trans (tower_mono (by decide))

private theorem room_poly {h X : ℕ} (hx : h+1 ≤ X) (large : 2 ≤ X)
    (hb : b ≤ h) (hc : c ≤ h) (hu : u ≤ X) :
    (b*(h+1+c*(u+1)+h)+1)*(u+1)^3 ≤ X^13 := by
  have bump {i a : ℕ} (ha : a ≤ X^i) : a+1 ≤ X^(i+1) :=
    Nat.lt_of_le_of_lt ha (Nat.pow_lt_pow_right large (Nat.lt_succ_self i))
  have add {i a b : ℕ} (ha : a ≤ X^i) (hb : b ≤ X^i) : a+b ≤ X^(i+1) := by
    rw [Nat.pow_succ]
    exact (by omega : a+b ≤ X^i*2).trans (Nat.mul_le_mul_left _ large)
  have h1 : h+1 ≤ X^1 := by rwa [Nat.pow_one]
  have h2 : h ≤ X^1 := (Nat.le_succ _).trans h1
  have hu' : u+1 ≤ X^2 := bump (show u ≤ X^1 by rwa [Nat.pow_one])
  have g := pmul (hc.trans h2) hu'
  have f := add (pup (by omega) h1 (by decide : 1 ≤ 3)) g
  have l := add f (pup (by omega) h2 (by decide : 1 ≤ 4))
  have left := bump (pmul (hb.trans h2) l)
  have right : (u+1)^3 ≤ X^6 :=
    (Nat.pow_le_pow_left hu' 3).trans_eq (Nat.pow_mul X 2 3).symm
  exact pmul left right

theorem interval_room {h : ℕ} (large : 600 ≤ h) (hb : b ≤ h) (hc : c ≤ h)
    (hu : u ≤ (h+1)^640) :
    (b*(h+1+c*(u+1)+h)+1)*(u+1)^3 ≤ E h := by
  have hx : h+1 ≤ (h+1)^640 := Nat.le_self_pow (by decide) _
  have big : 2 ≤ (h+1)^640 := (by omega : 2 ≤ h+1).trans hx
  have h2 : h*(640*13) ≤ (h+1)^1000 := by
    have l : 640*13 ≤ (h+1)^2 :=
      (by decide : 640*13 ≤ 100^2).trans (Nat.pow_le_pow_left (by omega) _)
    have hx' : h ≤ (h+1)^1 := by rw [Nat.pow_one]; omega
    exact pup (by omega) (pmul hx' l) (by decide)
  apply (room_poly hx big hb hc hu).trans
  rw [← Nat.pow_mul]
  apply (Nat.pow_le_pow_left (show h+1 ≤ 2^h from Nat.lt_two_pow_self) _).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) h2

def radius (L : ℕ) := (L*(H+1))^320

theorem radius_bound {h : ℕ} (hl : L ≤ h) : (L*(h+1))^320 ≤ (h+1)^640 := by
  have x : L*(h+1) ≤ (h+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (hl.trans (Nat.le_succ _))
  exact (Nat.pow_le_pow_left x 320).trans_eq (Nat.pow_mul _ 2 320).symm

theorem radius_fits {d a h : ℕ} (hL : 0 < L) (hd : d ≤ h) (ha : a ≤ L^316)
    (hi : i ≤ 180) : a*d^i ≤ (L*(h+1))^320 := by
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (pup hL ha (by decide))
    (pup (by omega) (Nat.pow_le_pow_left (hd.trans (Nat.le_succ _)) i) (by omega))

end TheoremB.Polys
