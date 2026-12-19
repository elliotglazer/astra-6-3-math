import Counts

/-! Count the possible disagreements between two extreme inputs to a reset.
Each step consumes two more blocks. The first mixed test lets us shorten
both prefixes for every possible suffix. -/
namespace Laver.Dynamics.Words
open Gamma11 Classical

variable {d s X Y z : Nat}

theorem fit_run {r : Nat} (bound : s+r ≤ d*d) (hz : z < 2^s) :
    (2^r-1)*2^s+z < 2^(d*d) := by
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
  rw [Nat.add_comm s r, Nat.pow_add, Nat.sub_mul, Nat.one_mul]
  have := Nat.le_mul_of_pos_left (2^s) (Nat.two_pow_pos r)
  omega

theorem after_hit (dy : IsDyadic d) (sq : Square d) (big : DoubleSquare d)
    (cut : 2*d ∣ s) (lo : d ≤ s) (hi : s+2*d ≤ d*d)
    (dx : 2^s ∣ X) (dy' : 2^s ∣ Y)
    (fx : X < 2^(2*(d*d))) (fy : Y < 2^(2*(d*d)))
    (mx : Mixed d (X / 2^s % 2^d)) (my : Mixed d (Y / 2^s % 2^d))
    {k : Nat} (sk : s = d*k) :
    count (fun w => ell (X+w) ≠ ell (Y+w)) (2^s) ≤ Acount d k := by
  have ds := Nat.dvd_trans (Nat.dvd_mul_left d 2) cut
  have ex := big s X ds lo dx fx mx
  have ey := big s Y ds lo dy' fy my
  have dy2 : IsDyadic (2*d) := by
    obtain ⟨i, hi'⟩ := dy
    exact ⟨i+1, by rw [hi', Nat.pow_succ']⟩
  unfold Acount
  rw [← Nat.pow_mul, ← sk]
  apply mono
  intro w hw ne
  rw [replace_high dy2 cut dx ex hw, replace_high dy2 cut dy' ey hw] at ne
  have ax := fit_run (r := ell X) (d := d) (by omega) hw
  have ay := fit_run (r := ell Y) (d := d) (by omega) hw
  have h := @no_pair 0 d k ((2^ell X-1)*2^s) ((2^ell Y-1)*2^s) 0 w dy sq
    (Nat.dvd_zero _) (by rw [Nat.zero_add, ← sk]; exact Nat.dvd_mul_left _ _)
    (by rw [Nat.zero_add, ← sk]; exact Nat.dvd_mul_left _ _) (by rwa [← sk]) (by decide)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero] at h
  exact h ax ay ne

/-- B₀ pays for the last two untested blocks. At each step we overcount
the hit contribution by allowing every possible pair of high blocks. -/
noncomputable def budget (d : Nat) : Nat → Nat
  | 0 => 2^(2*d)
  | t+1 => 2^(2*d)*Acount d (2*(t+1)) + (2^d*2)*budget d t

theorem misses (d : Nat) : count (fun i => ¬Mixed d (i % 2^d)) (2^(2*d)) ≤ 2^d*2 := by
  rw [Nat.two_mul, Nat.pow_add]
  refine Nat.le_trans ?_ (Nat.mul_le_mul (count_le (fun _ => True) (2^d)) (homogeneous d))
  apply product_le
  intro i _ j hj
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact fun h => ⟨trivial, h⟩

theorem stop_count (dy : IsDyadic d) (sq : Square d) (big : DoubleSquare d)
    (t : Nat) (len : s = 2*d*(t+1)) (hi : s ≤ d*d)
    (dx : 2^s ∣ X) (dy' : 2^s ∣ Y)
    (fx : X + 2^s ≤ 2^(2*(d*d))) (fy : Y + 2^s ≤ 2^(2*(d*d))) :
    count (fun w => ell (X+w) ≠ ell (Y+w)) (2^s) ≤ budget d t := by
  induction t generalizing s X Y with
  | zero =>
    rw [len, Nat.mul_one, budget]
    exact count_le _ _
  | succ t ih =>
    let a := 2*d*(t+1)
    have split : s = a+2*d := by rw [len, Nat.mul_succ]
    have lo : d ≤ a := Nat.le_trans (by omega : d ≤ 2*d)
      (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
    rw [split, Nat.pow_add] at fx fy ⊢
    rw [split] at dx dy'
    rw [budget]
    refine Nat.le_trans (grid (q := fun i => ¬ Mixed d (i % 2^d))
      (a := Acount d (2*(t+1))) (b := budget d t) ?_)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (misses d)) _)
    intro i h
    have div (B : Nat) (db : 2^(a+2*d) ∣ B) : 2^a ∣ B+2^a*i :=
      Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_add_right ..)) db)
        (Nat.dvd_mul_right _ _)
    have fit := Nat.mul_le_mul_left (2^a) h
    rw [Nat.mul_succ] at fit
    have bx : X+2^a*i+2^a ≤ 2^(2*(d*d)) := by omega
    have by' : Y+2^a*i+2^a ≤ 2^(2*(d*d)) := by omega
    simp only [← Nat.add_assoc]
    split
    · exact Nat.le_trans (ih rfl (by omega) (div X dx) (div Y dy') bx by')
        (Nat.le_add_left ..)
    next hit =>
      have mix (B : Nat) (db : 2^(a+2*d) ∣ B) :
          Mixed d ((B+2^a*i) / 2^a % 2^d) := by
        have e := low_digit db h
        rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : d ≤ 2*d)), e]
        exact Classical.byContradiction hit
      exact after_hit dy sq big (Nat.dvd_mul_right _ _) lo (by omega) (div X dx)
        (div Y dy') (by have := Nat.two_pow_pos a; omega)
        (by have := Nat.two_pow_pos a; omega) (mix X dx) (mix Y dy')
        (by ac_rfl)

theorem passing_to_square (dy : IsDyadic d) (sq : Square d) (big : DoubleSquare d)
    {t : Nat} (len : d = 2*(t+1)) : bad (d*d) ≤ budget d t := by
  have e : d*d = 2*d*(t+1) := by rw [len]; ac_rfl
  have pos := Nat.two_pow_pos (d*d)
  have high : (2^(d*d)-1)*2^(d*d)+2^(d*d) = 2^(2*(d*d)) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, ← Nat.pow_add, Nat.two_mul]
  have h := stop_count dy sq big t e (Nat.le_refl _) (Nat.dvd_zero _)
    (Nat.dvd_mul_left _ (2^(d*d)-1)) (by omega) (Nat.le_of_eq high)
  unfold bad
  change count (fun w => T (d*d) w 0 ≠ T (d*d) w (d*d)) _ ≤ _
  simpa only [T, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add] using h



/-- Sum the geometric majorant. G is the positive gap U² - 2·2^d·V². -/
theorem geometric (d U V G : Nat) (unit : U ≤ 2^d*V)
    (root : bad d*V*U + 2*2^d*V^2 ≤ U^2) (gap : G + 2^d*2*V^2 = U^2) (t : Nat) :
    budget d t * U * V^(2*t) * G ≤
    (2^d*2)^t * U * V^(2*t) * G + 2^(2*d)*(2^d*V)*U^(2*t)*U^2 := by
  induction t with
  | zero =>
    simp only [budget, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    refine Nat.le_trans ?_ (Nat.le_add_left ..)
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul unit (by omega))
  | succ t ih =>
    let C := 2^d*2
    let N := 2^(2*d)
    let P := N*(2^d*V)*U^(2*(t+1))
    have hit := Nat.mul_le_mul_right G (Nat.mul_le_mul_left N
      (avoid_bound d U V unit root (2*(t+1))))
    have miss := Nat.mul_le_mul_right (C*V^2) ih
    rw [Nat.add_mul] at miss
    calc
      _ = N*(Acount d (2*(t+1))*V^(2*(t+1))*U)*G +
          budget d t*U*V^(2*t)*G*(C*V^2) := by
        rw [budget, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_succ, Nat.pow_add]
        unfold N C
        ac_rfl
      _ ≤ _ := Nat.add_le_add hit miss
      _ = C^(t+1)*U*V^(2*(t+1))*G + P*(G + C*V^2) := by
        unfold P N C
        rw [Nat.mul_add (2^(2*d)*(2^d*V)*_), Nat.pow_succ _ t, Nat.mul_succ 2 t,
          Nat.pow_add V (2*t) 2, Nat.pow_add U (2*t) 2]
        ac_rfl
      _ = _ := by rw [show G + C*V^2 = U^2 from gap]

/-- Proposition 8 with u = U/(2^d V), ε = 2/2^d and t = d/2 - 1.
Divide by 2^(d*d) U V^(2*t) G to obtain ε^t + u^(2*t-1)/(1-ε/u²)
as the upper bound on the failure probability. -/
theorem proposition8 (dy : IsDyadic d) (sq : Square d) (big : DoubleSquare d)
    {t : Nat} (len : d = 2*(t+1)) (U V G : Nat) (unit : U ≤ 2^d*V)
    (root : bad d*V*U + 2*2^d*V^2 ≤ U^2) (gap : G + 2^d*2*V^2 = U^2) :
    bad (d*d) * U * V^(2*t) * G ≤
    (2^d*2)^t * U * V^(2*t) * G + 2^(2*d)*(2^d*V)*U^(2*t)*U^2 :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (passing_to_square dy sq big len))))
    (geometric d U V G unit root gap t)

end Laver.Dynamics.Words
