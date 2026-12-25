import FiniteStretches
import Jump

/-! Lemma 6. All actions are capped in finite tables. We use a common large
table for the three estimates and project to each of the stated lengths. -/

namespace Laver.Dynamics.Words
open Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

variable {m a s d X : Nat}

/-- The finite action used by the stretch construction agrees with the shelf action. -/
theorem action_agree (m a i : Nat) : J m a i = Laver.act m a i := by
  have agree (r : Nat) (hr : r ≤ m) : r ≤ J m a i ↔ r ≤ Laver.act m a i := by
    rw [le_act_iff tables m a i r hr, tables_agree, zero_iff, Laver.act, v_table hr]
  exact Nat.le_antisymm ((agree _ (FiniteTable.act_le ..)).mp (Nat.le_refl _))
    ((agree _ (Laver.act_le ..)).mpr (Nat.le_refl _))

/-- The left translation with index 2^d - 2 scales through the endpoint i = d. -/
theorem scaling (e : Nat) (hd : d = 2^(2^e)) (room : d*d < m) {i : Nat} (hi : i ≤ d) :
    Laver.act m (2^d-2) i = d*i := by
  subst d
  have width : 2 ≤ 2^(2^e) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq := Nat.mul_le_mul_left (2^(2^e)) width
  rw [Nat.mul_two] at sq
  rw [← action_agree, Nat.mul_comm _ i]
  exact native_stretch_actions ⟨_, rfl⟩ width (double_width_bridges e _ (by omega)) room hi

/-- Transport the finite segment 0,b,2b by a. Strict growth below the cap
forces the second gap to be at least as long as the first. -/
theorem double_gap {b : Nat} (dy : IsDyadic b) (visible : J m a (2*b) < m) :
    2 * J m a b ≤ J m a 0 + J m a (2*b) := by
  have room : 2*b < m := by
    apply Nat.lt_of_not_ge
    intro h
    have lo := le_act tables m a m (Nat.le_refl _)
    have mono := FiniteTable.act_mono tables m a h
    omega
  obtain ⟨k, rfl⟩ := dy
  have eq : 2^(k+1) = 2*2^k := Nat.pow_succ'
  obtain ⟨_, p, q⟩ := standard_segment tables m k (by rwa [eq])
  rw [eq] at q
  have left := act_application tables m a (2^(2^k)-1) 0
  have right := act_application tables m a (2^(2^k)-1) (2^k)
  rw [p] at left
  rw [q] at right
  have step := act_distance tables m ((tables m).mul a (2^(2^k)-1))
    (FiniteTable.act_mono tables m a (Nat.zero_le (2^k))) (right.symm ▸ visible)
  rw [left, right] at step
  omega

/-- Reverse an aligned mixed digit. The lower s bits of the acting row are ones. -/
theorem reverse_mixed (room : s+d ≤ m) (div : 2^s ∣ X)
    (mix : Mixed d (X / 2^s % 2^d)) :
    ∃ x, 0 < x ∧ x ≤ 2^d-2 ∧
      neg m (X+1) % 2^(s+d) = 2^s*x+(2^s-1) ∧ J m (neg m (X+1)) 0 < s+d := by
  let y := X / 2^s % 2^d
  obtain ⟨lo, hi⟩ := mix
  change 0 < y at lo
  change y+1 < 2^d at hi
  let x := 2^d-1-y
  have xx : x+y+1 = 2^d := by unfold x; omega
  have ps := Nat.two_pow_pos s
  have ld := Nat.mul_pos ps lo
  have high := Nat.mul_pos ps (show 0 < x by omega)
  have fit : 2^(s+d) = 2^s*x + 2^s*y + 2^s := by
    rw [Nat.pow_add, ← xx, Nat.mul_succ, Nat.mul_add]
  have low : X % 2^(s+d) = 2^s*y := by
    rw [Nat.pow_add, Nat.mod_mul, Nat.mod_eq_zero_of_dvd div, Nat.zero_add]
  have key : (X+1) % 2^(s+d) = 2^s*y+1 := by
    rw [Nat.add_mod, low, Nat.mod_eq_of_lt (by omega : 1 < 2^(s+d)),
      Nat.mod_eq_of_lt (by omega)]
  have word : neg m (X+1) % 2^(s+d) = 2^s*x+(2^s-1) := by
    rw [neg_project room, neg, key]
    split <;> omega
  exact ⟨x, by omega, by omega, word, act_zero_lt_of_residue tables _ _ _ room (by omega)⟩

/-- A visible action bound in a larger table tests the period at any smaller width. -/
theorem project_bound {n k : Nat} (fit : X < 2^n) (room : n ≤ m)
    (hit : n ≤ J m (neg m (X+1)) k) : ell X ≤ k := by
  have zero := (le_act_iff tables m _ k n room).mp hit
  rw [← (tables n).mul_mod_left (neg m (X+1)), neg_project room] at zero
  apply (spec X k).mp
  have small := Nat.lt_of_lt_of_le (mul_lt_left (Nat.zero_lt_succ X) (2^k))
    (show X+1 ≤ 2^n from fit)
  rwa [← Nat.mod_eq_of_lt small, mul_projects, finite_zero_iff]

/-- The three length bounds of Lemma 6, including the shifted endpoints. -/
theorem lemma6 (e : Nat) (hd : d = 2^(2^e)) (align : d ∣ s) (div : 2^s ∣ X)
    (mix : Mixed d (X / 2^s % 2^d)) :
    (X < 2^(s+d*d) → ell X ≤ d) ∧
    (X < 2^(s+2*(d*d)-d) → ell X ≤ 2*d) ∧
    (X < 2^(s+4*(d*d)-3*d) → ell X ≤ 4*d) := by
  let m := s+4*(d*d)+1
  let a := neg m (X+1)
  have width : 2 ≤ d := by
    rw [hd]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq := Nat.mul_le_mul_left d width
  rw [Nat.mul_two] at sq
  have room : s+d ≤ m := by unfold m; omega
  have dy : IsDyadic d := ⟨_,hd⟩
  have bridges : AllUpperBridges d := hd.symm ▸ double_width_bridges e
  obtain ⟨x, pos, hi, word, start⟩ := reverse_mixed room div mix
  change J m a 0 < s+d at start
  have first : s+d*d ≤ J m a d :=
    shifted_period_bound width dy align room (by unfold m; omega)
      (by unfold m; omega) (Nat.le_succ _) (bridges m (by unfold m; omega))
      a x pos hi word (by intro impossible; omega)
  have second : s+2*(d*d)-d ≤ J m a (2*d) := by
    by_cases vis : J m a (2*d) < m
    · have := double_gap dy vis
      omega
    · unfold m at *
      omega
  have third : s+4*(d*d)-3*d ≤ J m a (4*d) := by
    have dy2 : IsDyadic (2*d) := ⟨2^e+1, by rw [hd, Nat.pow_succ']⟩
    rw [show 4*d = 2*(2*d) by omega]
    by_cases vis : J m a (2*(2*d)) < m
    · have := double_gap dy2 vis
      omega
    · unfold m at *
      omega
  exact ⟨fun fit ↦ project_bound fit (by unfold m; omega) first,
    fun fit ↦ project_bound fit (by unfold m; omega) second,
    fun fit ↦ project_bound fit (by unfold m; omega) third⟩

theorem square_estimates (e : Nat) (hd : d = 2^(2^e)) : Square d ∧ DoubleSquare d := by
  constructor
  · intro s X ds div fit mix
    exact (lemma6 e hd ds div mix).1
      (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  · intro s X ds lo div fit mix
    exact (lemma6 e hd ds div mix).2.1
      (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Proposition 8 specialized to the paper's sequence, with denominators cleared.
The only remaining conditions on the parameters describe the proposed majorant. -/
theorem square_recurrence (e : Nat) (hd : d = 2^(2^e))
    {t : Nat} (len : d = 2*(t+1)) (U V G : Nat) (unit : U ≤ 2^d*V)
    (root : bad d*V*U + 2*2^d*V^2 ≤ U^2) (gap : G + 2^d*2*V^2 = U^2) :
    bad (d*d) * U * V^(2*t) * G ≤
    (2^d*2)^t * U * V^(2*t) * G + 2^(2*d)*(2^d*V)*U^(2*t)*U^2 := by
  obtain ⟨sq, big⟩ := square_estimates e hd
  exact proposition8 ⟨_,hd⟩ sq big len U V G unit root gap

theorem jump_count (e : Nat) (hd : d = 2^(2^e)) :
    count (fun w ↦ ell w ≠ ell (w % 2^d)) (2^(d*d)) ≤ 2^(d*d-d)*(bad d+2) := by
  apply one_jump ⟨_,hd⟩ (square_estimates e hd).1
  rw [hd]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)

end Laver.Dynamics.Words
