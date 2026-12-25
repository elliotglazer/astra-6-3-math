import Exceptional

namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono

private theorem offset_hit {m s d a y : Nat} (j : Nat) (hd : d = 2^(2^j))
    (mult : d ∣ s) (ds : d ≤ s) (span : s+d ≤ d*d) (cap : m ≤ d*d*d)
    (lo : 1 ≤ y) (hi : y ≤ 2^d-2) (word : a%2^(s+d) = 2^s*y+(2^s-1)) :
    table m a (2^d) = 0 := by
  have width : 2 ≤ d := hd ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos j)
  have cube := Nat.mul_le_mul_left (d*d) width
  rw [Nat.mul_two] at cube
  have room : d*d < d*d*d := by omega
  have sq : d*d = 2^(2^(j+1)) := by rw [hd, Nat.pow_succ 2 j, Nat.mul_two, Nat.pow_add]
  have big := Nat.mul_le_mul_left (d*d) (show d ≤ d*d by omega)
  have bridges : AllUpperBridges d := hd.symm ▸ double_width_bridges j
  rw [← project cap, ← tables_agree]
  suffices (tables (d*d*d)).mul a (2^d) = 0 by rw [this, Nat.zero_mod]
  rw [← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
  exact shifted_digit_bound ⟨_,hd⟩ mult width (by omega) ds (by omega) (by omega)
    (bridges _ (by omega)) (fun r z low high sig _ ↦
      mixed_cap (z := z) (j+1) sq (by omega) room big (by omega) (by omega)) a y lo hi word

theorem shifted_hit {d e : Nat} (j : Nat) (hd : d = 2^(2^j)) (lo : 256 ≤ e) (le : e ≤ d)
    (y : Nat) (pos : 1 ≤ y) (top : y ≤ 2^d-2) :
    table (256*(e*d)) (2^((e-1)*d)*y+2^((e-1)*d)-1) (2^d) = 0 := by
  let s := (e-1)*d
  have eq : s+d = e*d := by unfold s; rw [← Nat.succ_mul, show (e-1).succ = e by omega]
  have ds : d ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  have span := Nat.mul_le_mul_right d le
  have cap : 256*(e*d) ≤ d*d*d := by
    rw [Nat.mul_comm 256]
    exact Nat.mul_le_mul span (by omega)
  apply offset_hit j hd (Nat.dvd_mul_left d (e-1)) ds (by omega) cap pos top
  have p := Nat.two_pow_pos s
  have two : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ d)
  have lt := Nat.mul_lt_mul_of_pos_left (by omega : y+1 < 2^d) p
  rw [Nat.mul_succ, ← Nat.pow_add] at lt
  unfold s at lt p
  rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_assoc p]

theorem shifted_fill {d e : Nat} (j : Nat) (hd : d = 2^(2^j)) (lo : 256 ≤ e) (le : e ≤ d) :
    ∀ u, 1 ≤ u → u < 2^d → table (256*(e*d)) (2^((e-1)*d)-1) u = 2^((e-1)*d)*u := by
  have room : (e-1)*d+d ≤ 256*(e*d) := by
    rw [← Nat.succ_mul, show (e-1).succ = e by omega]
    omega
  have fill := low_fill_at (H := 0) ⟨_,hd⟩ (Nat.dvd_mul_left d (e-1)) room (Nat.dvd_zero _)
    (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) room)
  simp only [Nat.zero_add] at fill
  exact fill (shifted_hit j hd lo le)

theorem digit_cases {d e x : Nat} (fit : x < 2^(e*d)) :
    (∃ y, y < 2^e ∧ x = repeatBits d e y) ∨
    ∃ s, d ∣ s ∧ s+d ≤ e*d ∧ 1 ≤ x/2^s%2^d ∧ x/2^s%2^d ≤ 2^d-2 := by
  induction e generalizing x with
  | zero => simp at fit; simp [repeatBits,fit]
  | succ e ih =>
    rw [Nat.succ_mul, Nat.pow_add] at fit
    rw [Nat.succ_mul]
    have small := Nat.mod_lt x (Nat.two_pow_pos d)
    have div := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr fit
    rcases ih div with ⟨y, low, eq⟩ | ⟨s, mult, span, lo, hi⟩
    · have dec := Nat.mod_add_div x (2^d)
      rw [eq] at dec
      by_cases zero : x%2^d = 0
      · left
        refine ⟨2*y, by rw [Nat.pow_succ]; omega, ?_⟩
        rw [repeatBits, ite_eq_left (by omega), show 2*y/2 = y by omega]
        omega
      by_cases full : x%2^d = 2^d-1
      · left
        refine ⟨2*y+1, by rw [Nat.pow_succ]; omega, ?_⟩
        rw [repeatBits, ite_eq_right (by omega), show (2*y+1)/2 = y by omega]
        omega
      right
      exact ⟨0, Nat.dvd_zero _, by omega, by simp; omega, by simp; omega⟩
    · right
      refine ⟨d+s, Nat.dvd_add (Nat.dvd_refl _) mult, by omega, ?_⟩
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      exact ⟨lo, hi⟩

theorem mixed_cases {d e x : Nat} (j : Nat) (hd : d = 2^(2^j)) (lo : 256 ≤ e) (le : e ≤ d)
    (pos : 1 ≤ x) (upper : x ≤ 2^(e*d)-2) :
    table (256*(e*d)) x (2^(e*d-1)) = 0 ∨
    (∃ y, 1 ≤ y ∧ y ≤ 2^e-2 ∧ x = repeatBits d e y) ∨
    (∃ y, 1 ≤ y ∧ y ≤ 2^d-2 ∧ x = 2^((e-1)*d)*y) ∨ (x ≤ 2^d-2 ∧ 256*e > d) := by
  have span := Nat.mul_le_mul_right d le
  have cap : 256*(e*d) ≤ d*d*d := by
    rw [Nat.mul_comm 256]
    exact Nat.mul_le_mul span (by omega)
  have wide := Nat.mul_le_mul_right d (by omega : 2 ≤ e)
  rw [Nat.two_mul] at wide
  have fit : x < 2^(e*d) := by omega
  have weaken (r : Nat) (small : r < e*d) (hit : table (256*(e*d)) x (2^r) = 0) :
      table (256*(e*d)) x (2^(e*d-1)) = 0 := by
    rw [zero_iff] at hit ⊢
    exact Nat.dvd_trans hit (Nat.pow_dvd_pow 2 (by omega))
  rcases digit_cases fit with ⟨y, small, eq⟩ | ⟨s,mult,room,low,high⟩
  · right; left
    have nz : y ≠ 0 := by intro h; rw [h, repeatBits_zero] at eq; omega
    have last : y ≠ 2^e-1 := by intro h; rw [h, repeatBits_last] at eq; omega
    exact ⟨y, by omega, by omega, eq⟩
  by_cases zero : s = 0
  · subst s
    simp only [Nat.pow_zero, Nat.div_one] at low high
    by_cases bg : 2^d ≤ x
    · left
      apply weaken d (by omega)
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) span
      rw [← project cap, cube_guard j hd (cube_terminal j hd) x low high
        (by rw [Nat.mod_eq_of_lt (by omega)]; exact bg), Nat.zero_mod]
    by_cases scale : 256*e ≤ d
    · left
      apply weaken d (by omega)
      have limit := Nat.mul_le_mul_right d scale
      rw [Nat.mul_assoc] at limit
      have bridges : AllUpperBridges d := hd.symm ▸ double_width_bridges j
      rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)]
      exact shifted_period_bound (by omega : 2 ≤ d) ⟨_,hd⟩ (Nat.dvd_zero d)
        (by omega) (by omega) (Nat.le_refl _) (by omega) (bridges _ (by omega))
        x _ low high (by simp) (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at high
    exact Or.inr (Or.inr (Or.inr ⟨high, by omega⟩))
  have ds := Nat.le_of_dvd (by omega : 0 < s) mult
  have p := Nat.two_pow_pos s
  have word : fillLow x s % 2^(s+d) = 2^s*(x/2^s%2^d)+(2^s-1) := by
    have small := Nat.mod_lt (x/2^s) (Nat.two_pow_pos d)
    have lt := Nat.mul_le_mul_left (2^s) (show x/2^s%2^d+1 ≤ 2^d from small)
    rw [Nat.mul_succ, ← Nat.pow_add] at lt
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right s d)
    rw [fillLow, Nat.add_mod, Nat.pow_add, Nat.mul_mod_mul_left, ← Nat.pow_add,
      Nat.mod_eq_of_lt (by omega : 2^s-1 < 2^(s+d)), Nat.mod_eq_of_lt (by omega)]
  have hit := offset_hit j hd mult ds (by omega) cap low high word
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _)] at hit
  have restore := restore_tail_periods finite_restoration s d (by omega)
    ⟨d, ⟨_,hd⟩, Nat.le_refl _, mult⟩ (Nat.le_antisymm (FiniteTable.act_le ..) hit)
  by_cases short : s+d < e*d
  · left
    apply weaken (d+s) (by omega)
    rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _), restore.1]
    exact Nat.le_refl _
  by_cases nz : x%2^s ≠ 0
  · left
    apply weaken s (by omega)
    rw [← tables_agree, ← le_act_iff tables _ _ _ _ (Nat.le_refl _), restore.2 nz]
    exact Nat.le_refl _
  have small : x/2^s < 2^d := by
    rw [Nat.div_lt_iff_lt_mul p, ← Nat.pow_add, show d+s = e*d by omega]
    exact fit
  rw [Nat.mod_eq_of_lt small] at low high
  have eq : (e-1)*d = s := by rw [Nat.sub_mul, Nat.one_mul]; omega
  refine Or.inr (Or.inr (Or.inl ⟨_, low, high, ?_⟩))
  rw [eq]
  have := Nat.mod_add_div x (2^s)
  omega

end Laver.Dynamics.Diagonal
