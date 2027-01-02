import LimitShelf

/-! G11. A congruence is determined by the first bit it can forget. -/
namespace Laver.Dynamics.Words
open PadicInt
noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

def Compatible (R : Setoid ℤ_[2]) : Prop :=
  ∀ ⦃a b x y⦄, R.r a b → R.r x y → R.r (star a x) (star b y)

private theorem cut_half (n : ℕ) :
    star (-((2^(n+1) : ℕ) : ℤ_[2])) ((2^n : ℕ) : ℤ_[2]) = -((2^n : ℕ) : ℤ_[2]) := by
  apply residue_ext
  intro k
  let m := max k (n+1)
  have hi : n+1 ≤ m := le_max_right ..
  have lo : k ≤ m := le_max_left ..
  have p := Nat.two_pow_pos n
  have sm : 2^n < 2^(n+1) := by rw [pow_succ]; omega
  have big : 2^(n+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) hi
  rw [← haar_rows.reduce lo, ← haar_rows.reduce lo (-_), star_res,
    last_res hi, residue_num, Nat.mod_eq_of_lt (sm.trans_le big), last_res (by omega : n ≤ m)]
  apply congrArg (· % 2^k)
  rw [final_value hi, Nat.mod_eq_of_lt sm, ite_eq_right p.ne', pow_succ]
  rw [pow_succ] at big
  omega

private theorem same {n : ℕ} {x y : ℤ_[2]} :
    residue n x = residue n y ↔ toZModPow n x = toZModPow n y :=
  (ZMod.val_injective _).eq_iff

private theorem shift {R : Setoid ℤ_[2]} (h : Compatible R) {x y} (r : R.r x y) (i : ℕ) :
    R.r (x+i) (y+i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← star_one, ← star_one]
    exact h ih (R.refl 1)

private theorem collapse {R : Setoid ℤ_[2]} (h : Compatible R) {x y} (r : R.r x y)
    {n : ℕ} (eq : residue n x = residue n y) (ne : residue (n+1) x ≠ residue (n+1) y) :
    R.r 0 (-((2^n : ℕ) : ℤ_[2])) := by
  let i := residue (n+1) (-x)
  have a : residue (n+1) (x+i) = residue (n+1) 0 := by
    have u : residue (n+1) (i : ℤ_[2]) = residue (n+1) (-x) := by
      rw [residue_num, Nat.mod_eq_of_lt (haar_rows.lt ..)]
    rw [same, map_add, same.mp u, map_neg, add_neg_cancel, map_zero]
  have low : residue n (y+i) = residue n 0 := by
    have e : residue n (y+i) = residue n (x+i) := by
      rw [same, map_add, map_add, same.mp eq]
    rw [e, ← haar_rows.reduce (Nat.le_succ n), a, haar_rows.reduce (Nat.le_succ n)]
  have diff : residue (n+1) (y+i) ≠ residue (n+1) 0 := by
    rw [← a, ne_eq, same, map_add, map_add, add_left_inj]
    exact fun u ↦ ne (same.mpr u.symm)
  have b : residue (n+1) (y+i) = residue (n+1) ((2^n : ℕ) : ℤ_[2]) := by
    rw [← haar_rows.reduce (Nat.le_succ n) (y+i)] at low
    simp only [residue, map_zero, ZMod.val_zero] at low diff
    have bound := haar_rows.lt (n+1) (y+i)
    rw [pow_succ] at bound
    rw [residue_num, Nat.mod_eq_of_lt (by rw [pow_succ]; have := Nat.two_pow_pos n; omega)]
    have div := Nat.dvd_of_mod_eq_zero low
    exact le_antisymm (by
      by_contra! gt
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) (Nat.dvd_sub div (dvd_refl _))
      omega) (Nat.le_of_dvd (Nat.pos_of_ne_zero diff) div)
  have u := h (R.refl (-((2^(n+1) : ℕ) : ℤ_[2]))) (shift h r i)
  have zero (a : ℤ_[2]) : star a 0 = 0 := by
    apply residue_ext
    intro m
    rw [star_res, show residue m 0 = 0 by simp [residue], table_col_zero]
  rwa [star_cut a, zero, star_cut b, cut_half] at u

theorem congruences (R : Setoid ℤ_[2]) :
    Compatible R ↔ (∀ x y, R.r x y ↔ x = y) ∨
      ∃ n, ∀ x y, R.r x y ↔ residue n x = residue n y := by
  classical
  constructor
  · intro h
    by_cases ex : ∃ n, ∃ x y, R.r x y ∧ residue n x ≠ residue n y
    · right
      obtain ⟨x,y,r,d⟩ := Nat.find_spec ex
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
        intro e
        rw [e, ← haar_rows.reduce (Nat.le_refl 0) x, ← haar_rows.reduce (Nat.le_refl 0) y] at d
        simp at d; omega)
      have first (u v) (s : R.r u v) : residue n u = residue n v :=
        Classical.byContradiction fun bad ↦ Nat.find_min ex (by omega : n < Nat.find ex) ⟨u,v,s,bad⟩
      rw [hn] at d
      have cut := collapse h r (first x y r) d
      have proj (z) : R.r z (star (-((2^n : ℕ) : ℤ_[2])) z) := by
        have eq : star 0 z = z := by
          apply residue_ext
          intro k
          rw [star_res, show residue k 0 = 0 by simp [residue], table_zero,
            Nat.mod_eq_of_lt (haar_rows.lt ..)]
        have v := h cut (R.refl z)
        rwa [eq] at v
      refine ⟨n,fun u v ↦ ⟨first u v, fun e ↦ ?_⟩⟩
      exact R.trans (proj u) (by rw [star_cut e]; exact R.symm (proj v))
    · left
      exact fun x y ↦ ⟨fun r ↦ residue_ext fun n ↦ Classical.byContradiction fun d ↦ ex ⟨n,x,y,r,d⟩,
        fun e ↦ e ▸ R.refl x⟩
  · rintro (eq|⟨n,eq⟩) a b x y hab hxy
    · rw [eq, (eq _ _).mp hab, (eq _ _).mp hxy]
    · rw [eq, star_res, star_res, (eq _ _).mp hab, (eq _ _).mp hxy]

end
end Laver.Dynamics.Words
