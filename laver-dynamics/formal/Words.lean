import Minimum
import BackwardCompression

/-! Reversed binary words. The two external constructions of the tables agree by uniqueness. -/
namespace Laver.Dynamics.Words

open Gamma11 Gamma11.Backward

theorem tables_agree (s : Nat) : (tables s).mul = table s :=
  Spec.unique ⟨(tables s).mul_lt, (tables s).mul_mod_left, (tables s).mul_mod_right,
    (tables s).mul_one, (tables s).mul_distrib⟩

noncomputable def ell (w : Nat) : Nat :=
  Classical.choose (has_period_exp (Nat.zero_lt_succ w))

theorem spec (w : Nat) : PeriodExp (w+1) (ell w) :=
  Classical.choose_spec (has_period_exp (Nat.zero_lt_succ w))

theorem ell_eq {w r : Nat} (h : PeriodExp (w+1) r) : ell w = r :=
  Nat.le_antisymm ((spec w r).mp ((h r).mpr (Nat.le_refl _)))
    ((h _).mp ((spec w _).mpr (Nat.le_refl _)))

/-- Includes the all-ones word at width m, whose reversed row index wraps to zero. -/
theorem actual {w m : Nat} (hw : w < 2^m) :
    rowPeriod m (2^m-1-w) = 2^(ell w) := by
  have hn : neg m (w+1) = 2^m-1-w := by
    by_cases he : w+1 = 2^m
    · rw [he, (neg_eq_zero_iff _ _).mpr (Nat.mod_self _)]
      omega
    rw [neg_small (Nat.zero_lt_succ _) (by omega : w+1 < 2^m)]
    omega
  obtain ⟨r, _, hr⟩ := rowPeriod_power m (2^m-1-w)
  suffices PeriodExp (w+1) r by rw [hr, ell_eq this]
  intro q
  have fit := Nat.lt_of_lt_of_le (mul_lt_left (Nat.zero_lt_succ w) (2^q))
    (show w+1 ≤ 2^m by omega)
  rw [← Nat.mod_eq_of_lt fit, mul_projects, finite_zero_iff, tables_agree, hn, zero_iff,
    hr, Nat.pow_dvd_pow_iff_le_right (by decide)]

theorem width {w m : Nat} (hw : w < 2^m) : ell w ≤ m :=
  (spec w m).mp (zero_at_width (Nat.zero_lt_succ w) hw)

theorem ell_prefix (w m : Nat) : ell (w % 2^m) ≤ ell w := by
  apply (spec _ _).mp
  have fit := Nat.lt_of_lt_of_le (mul_lt_left (Nat.zero_lt_succ (w % 2^m)) (2^ell w))
    (show w % 2^m + 1 ≤ 2^m from Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [← Nat.mod_eq_of_lt fit, mul_projects, finite]
  have ne : neg m (w % 2^m + 1) = neg m (w+1) := by simp only [neg, Nat.mod_add_mod]
  rw [ne, ← finite, ← mul_projects, (spec w _).mpr (Nat.le_refl _), Nat.zero_mod]

noncomputable def T (d y r : Nat) := ell ((2^r-1)*2^d + y)

theorem block {d s X y : Nat} (dy : IsDyadic d) (align : d ∣ s)
    (high : 2^(s+d) ∣ X) (low : y < 2^d) (bound : ell X ≤ d) :
    ell (X+2^s*y) = T d y (ell X) := by
  apply ell_eq
  intro q
  have eq := compression_from_full_digit finite_full_digit dy align high low (spec X) bound q
  rw [eq, ← show (2^(ell X)-1)*2^d = 2^(ell X+d)-2^d by
    rw [Nat.sub_mul, Nat.one_mul, Nat.pow_add]]
  exact spec _ q

theorem small {d y r : Nat} (dy : IsDyadic d) (gap : y+1 < 2^d) (bound : r ≤ d) :
    T d y r ≤ d := by
  apply (spec _ d).mp
  have eq := mixed_model dy bound gap
  rw [show (2^r-1)*2^d = 2^(r+d)-2^d by rw [Nat.sub_mul, Nat.one_mul, Nat.pow_add]]
  exact eq

theorem full (d r : Nat) : T d (2^d-1) r = r+d := by
  apply ell_eq
  intro q
  have eq : (2^r-1)*2^d + (2^d-1) + 1 = 2^(r+d) := by
    rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.pow_add, Nat.sub_mul,
      Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))]
  rw [eq, power_row, ← Nat.dvd_iff_mod_eq_zero, Nat.pow_dvd_pow_iff_le_right (by decide)]

theorem T_mono {d y r t : Nat} (hy : y < 2^d) (le : r ≤ t) : T d y r ≤ T d y t := by
  have bound : (2^r-1)*2^d + y < 2^(r+d) := by
    have hp := Nat.two_pow_pos r
    rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
    have h := Nat.le_mul_of_pos_left (2^d) hp
    omega
  have shift : (2^t-1)*2^d + y =
      2^(r+d)*(2^(t-r)-1) + ((2^r-1)*2^d + y) := by
    have h : 2^t-1 = (2^(t-r)-1)*2^r+(2^r-1) := by
      rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel le, Nat.one_mul]
      have := Nat.pow_le_pow_right (by decide : 0<2) le
      have := Nat.two_pow_pos r
      omega
    rw [h, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_comm _ (2^(r+d)), Nat.add_assoc]
  have e := ell_prefix ((2^t-1)*2^d + y) (r+d)
  conv at e => lhs; rw [shift, Nat.mul_add_mod, Nat.mod_eq_of_lt bound]
  exact e

theorem ell_zero : ell 0 = 0 := Nat.eq_zero_of_le_zero (width (m := 0) (by decide))

theorem run {s d r : Nat} (dy : IsDyadic d) (hd : d ∣ s) (hr : r ≤ d) :
    ell ((2^r-1)*2^s) = r := by
  have hy : 2^r-1 < 2^d :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos r) (by decide))
      (Nat.pow_le_pow_right (by decide) hr)
  have eq := block dy hd (Nat.dvd_zero _) hy (by rw [ell_zero]; omega)
  rw [Nat.zero_add, Nat.mul_comm, ell_zero] at eq
  have h := full r 0
  simp only [T, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add] at eq h
  exact eq.trans h

theorem update_bound {s d X y : Nat} (dy : IsDyadic d) (hd : d ∣ s)
    (div : 2^(s+d) ∣ X) (hy : y < 2^d) (hx : ell X ≤ d) :
    ell (X+2^s*y) ≤ 2*d := by
  rw [block dy hd div hy hx]
  by_cases he : y+1 = 2^d
  · rw [show y = 2^d-1 by omega, full]; omega
  have := small dy (by omega : y+1 < 2^d) hx
  omega

/-- Any two aligned high parts with the same bounded exponent accept every suffix alike. -/
theorem same_tail {s d X Y : Nat} (dy : IsDyadic d) (hd : d ∣ s)
    (dx : 2^s ∣ X) (dy' : 2^s ∣ Y) (hx : ell X ≤ d) (eq : ell X = ell Y)
    {z : Nat} (hz : z < 2^s) : ell (X+z) = ell (Y+z) := by
  induction s using Nat.strongRecOn generalizing d X Y z with
  | ind s ih =>
    by_cases zero : s = 0
    · subst s
      have : z = 0 := by simp at hz; omega
      simpa [this] using eq
    obtain ⟨i, rfl⟩ := dy
    obtain ⟨u, hu⟩ := hd
    obtain ⟨l, t, ht⟩ := odd_factor (k := u) (by
      apply Nat.pos_of_ne_zero; intro e; rw [e, Nat.mul_zero] at hu; contradiction)
    let b := 2^(i+l)
    let a := (2*b)*t
    have bp : 0 < b := Nat.two_pow_pos _
    have hsplit : s = a+b := by
      rw [hu, ht, ← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      simp only [a, b, Nat.mul_comm 2]
    have bal : b ∣ a := Nat.dvd_trans (Nat.dvd_mul_left b 2) (Nat.dvd_mul_right _ _)
    have mag : 2^i ≤ b := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
    rw [hsplit] at dx dy' hz
    let y := z / 2^a
    have cut : y < 2^b := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr
      (by rw [Nat.mul_comm, ← Nat.pow_add]; exact hz)
    have db : IsDyadic b := ⟨i+l, rfl⟩
    have ux := block db bal dx cut (Nat.le_trans hx mag)
    have uy := block db bal dy' cut (by omega)
    have val : ell (X+2^a*y) = ell (Y+2^a*y) := by rw [ux, uy, eq]
    have div (Z : Nat) (h : 2^(a+b) ∣ Z) : 2^a ∣ Z+2^a*y :=
      Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right ..)) h)
        (Nat.dvd_mul_right _ _)
    have he := ih a (by omega) (d := 2*b)
      ⟨1+(i+l), by rw [Nat.pow_add, Nat.pow_one]⟩ (Nat.dvd_mul_right _ _)
      (div X dx) (div Y dy') (update_bound db bal dx cut (by omega)) val
      (Nat.mod_lt z (Nat.two_pow_pos a))
    simpa only [y, Nat.add_assoc, Nat.div_add_mod] using he

theorem replace_high {s d X z : Nat} (dy : IsDyadic d) (hd : d ∣ s)
    (dx : 2^s ∣ X) (hx : ell X ≤ d) (hz : z < 2^s) :
    ell (X+z) = ell ((2^(ell X)-1)*2^s+z) :=
  same_tail dy hd dx (Nat.dvd_mul_left _ _) hx (run dy hd hx).symm hz

end Laver.Dynamics.Words
