import Period32.ThirtyOne

/-! Critical indices for the competing pairs across lengths.
All actions are capped at the exponent d of the current table. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable

/-- The first zero test for the exchange of R and L at a word of value w. -/
def defect (w : LDTerm) := app (app w gen) w

/-- Last exponent at which the term vanishes, capped at d. -/
def cut (d : Nat) (a : LDTerm) := signature d (val d a)

variable {d e n : Nat} {a b : LDTerm}

theorem cut_le (d : Nat) (a : LDTerm) : cut d a ≤ d := signature_le ..

theorem cut_zero (le : e ≤ d) : e ≤ cut d a ↔ val e a = 0 := by
  rw [cut,le_signature _ _ _ le,show val d a % 2^e = val e a from tableEval_project tables le _]

theorem cut_live (le : e ≤ d) : cut d a < e ↔ val e a ≠ 0 :=
  lt_iff_not_ge.trans (not_congr (cut_zero le))


theorem cut_app (d : Nat) (a b : LDTerm) :
    cut d (app a b) = act tables d (val d a) (cut d b) := signature_mul ..

theorem cut_left (d : Nat) (a : LDTerm) :
    cut d (app gen a) = act tables d 1 (cut d a) := by
  change signature d ((tables d).mul (1%2^d) (val d a)) = _
  rw [mul_mod_left,signature_mul]
  rfl

theorem cut_comb (fit : a.depth ≤ n) :
    act tables d (val d a) (cut d (comb n)) = cut d (comb (n+1)) := by
  rw [← cut_app]
  exact congrArg (signature d) (actComb fit)

theorem nextCut (live : Live n d) : cut d (comb n) < cut d (comb (n+1)) := by
  rw [← cut_comb (comb_depth n).le]
  exact signature_lt_act tables d _ ((cut_live le_rfl).mpr live)

private theorem translate (d : Nat) (w : LDTerm) (i : Nat) :
    act tables d (val d (app w gen)) (act tables d (val d w) i) =
    act tables d (val d w) (act tables d 1 i) := by
  change act tables d ((tables d).mul (val d w) (1%2^d)) _ = _
  rw [mul_mod_right,act_application]

/-- The successor of u_(n+1) sends the critical index of u_n to that of u_(n+2). -/
theorem skipCut (live : Live n d) :
    act tables d (val d (app (comb (n+1)) gen)) (cut d (comb n)) =
      cut d (comb (n+2)) := by
  have h := translate d (comb (n+1)) (cut d (comb n))
  rw [fixes_below_signature tables d _ _ (nextCut live),← cut_left,
    show app gen (comb n) = comb (n+1) from rfl,cut_comb (comb_depth (n+1)).le] at h
  exact h

theorem defectLive (nz : val d (defect (comb (n+1))) ≠ 0) :
    Live (n+2) d := by
  have alive : Live (n+1) d := by
    intro z
    apply nz
    change (tables d).mul _ (val d (comb (n+1))) = 0
    rw [z,mul_zero]
  have vis := (cut_live le_rfl).mpr nz
  rw [defect,cut_app] at vis
  rw [Live,← cut_live (le_refl d),← skipCut alive.down]
  exact lt_of_le_of_lt (act_mono tables d _ (nextCut alive.down).le) vis

/-- The key strict inequality. Let w = 1*z and k = w*1. Below the cut of
k*w the rows k*1 and k*k agree. At the cut of w this reads the earlier
defect 1*((z*1)*z). The cut of w*w maps to the new defect under k*1. -/
theorem transferGap (nz : val d (defect (comb (n+1))) ≠ 0)
    {i : Nat} (lo : i < cut d (comb (n+2))) :
    act tables d (val d (app gen (app (comb n) gen))) i + (cut d (comb (n+2))-i) ≤
      cut d (defect (comb (n+1))) := by
  let w := val d (comb (n+1))
  let k := (tables d).mul w 1
  let s := cut d (comb (n+1))
  let u := cut d (comb (n+2))
  let r := cut d (defect (comb (n+1)))
  have visible : r < d := (cut_live le_rfl).mpr nz
  have rk : act tables d k s = r := by
    unfold r defect
    rw [cut_app]
    change _ = act tables d ((tables d).mul w (1%2^d)) s
    rw [mul_mod_right]
  have jump : act tables d k (cut d (comb n)) = u := by
    have h := skipCut (defectLive nz).down.down
    change act tables d ((tables d).mul w (1%2^d)) _ = _ at h
    rwa [mul_mod_right] at h
  have endRow : act tables d ((tables d).mul k 1) u = r := by
    rw [← jump,act_application,← cut_left]
    exact rk
  have below : act tables d ((tables d).mul k 1) i < r := by
    rw [← endRow]
    exact act_strict_below_cap tables d _ _ _ lo (by rwa [endRow])
  have same : congruent d r ((tables d).mul k 1) ((tables d).mul k k) := by
    rw [← rk]
    exact congruent_transport tables d (congruent_symm (app_critical tables d w 1)) k
  have square : (tables d).mul k k = val d (app gen (app (comb n) gen)) := by
    change _ = (tables d).mul (1%2^d) ((tables d).mul (val d (comb n)) (1%2^d))
    rw [mul_distrib _ (1%2^d) (val d (comb n)) (1%2^d)]
    change (tables d).mul ((tables d).mul w 1) ((tables d).mul w 1) =
      (tables d).mul w ((tables d).mul (1%2^d) (1%2^d))
    rw [← mul_distrib,mul_mod_left,mul_mod_right]
  have gap := act_distance tables d ((tables d).mul k 1) lo.le (by rwa [endRow])
  rw [endRow,congruent_read tables d same below,square] at gap
  exact gap

/-- The previous defect, translated by one left step, is visible
strictly before the current one. -/
theorem defectGap (nz : val d (defect (comb (n+1))) ≠ 0) :
    cut d (app gen (defect (comb n))) + (cut d (comb (n+2)) - cut d (comb (n+1))) ≤
    cut d (defect (comb (n+1))) := by
  have gap := transferGap nz (nextCut (defectLive nz).down)
  have eq : cut d (app gen (defect (comb n))) =
      act tables d (val d (app gen (app (comb n) gen))) (cut d (comb (n+1))) := by
    rw [defect,cut_left,cut_app]
    have h := act_application tables d 1 (val d (app (comb n) gen)) (cut d (comb n))
    rw [← cut_left] at h
    change _ = act tables d ((tables d).mul (1%2^d) (val d (app (comb n) gen))) _
    rw [mul_mod_left]
    exact h.symm
  exact eq.symm ▸ gap

theorem lowerDefect (nz : val d (defect (comb (n+1))) ≠ 0) :
    val (d-1) (app gen (defect (comb n))) ≠ 0 := by
  have gap := defectGap nz
  have lt := nextCut (defectLive nz).down
  change cut d (comb (n+1)) < cut d (comb (n+2)) at lt
  have vis := (cut_live le_rfl).mpr nz
  exact (cut_live (Nat.sub_le d 1)).mp (by omega)

end Period32.Power.Spine
