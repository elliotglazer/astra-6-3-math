import TheoremD.Budget

/-! The scale actor of Goucher's Scale.lean with the additional live inequalities.
The row is evaluated in the original table, even when used at the lower order. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower

variable {A : BinaryFamily} {m : Nat}

def scale (A : BinaryFamily) (m : Nat) : Nat :=
  let mul := (A m).mul
  mul (mul (mul (promoter A m) (mul 11 2)) 8) 1

def ceiling (A : BinaryFamily) (m : Nat) := act A m (scale A m) (theta A m 7)

structure ScaleData (A : BinaryFamily) (m : Nat) : Prop where
  zero : act A m (scale A m) 0 = 1
  one : act A m (scale A m) 1 = 2
  two : act A m 9 3 < act A m (scale A m) 2
  below : ceiling A m < m - 1

theorem scaleData (hm : PeriodAtLeast32 (A m)) : ScaleData A m := by
  have h := higherData A m hm
  have l := liftRows hm
  have u := upperWindowData A m hm
  let f := act A m
  let μ := f 7 2
  let ν := f 9 3
  let S := promoter A m
  let π := (A m).mul 11 2
  let F := (A m).mul S π
  let B := (A m).mul F 8
  have nine : 9 ≤ μ := h.mu_lower
  have step : f 2 1 = 2 := by
    simpa only [l.j0, l.j1] using next_small A m 1 0 l.large (by decide)
  have p4 : f π 4 = μ := (application_at A m 11 2 h.k1 step).trans h.k2
  have pμ : f π μ = theta A m 5 :=
    application_at A m 11 2 h.k2
      (act_from_low A m 2 2 304 4 l.large (LowProducts.v2_4 (A 9)) (by decide) (by decide))
  have fix4 : f S 4 = 4 := fixes_below_signature A m S 4
    (by rw [show signature m S = μ from u.S_signature]; omega)
  have fs : signature m F = 4 := by
    unfold F π
    rw [signature_mul, signature_mul, signature_from_nine m 2 1 l.large (by decide)
      (by decide), h.k1]
    exact fix4
  have f4 : f F 4 = ν := (application_at A m S π fix4 p4).trans u.S_first
  have f3 : f F 3 = 3 := fixes_below_signature A m F _ (by omega)
  have bs : signature m B = 3 := by
    unfold B
    rw [signature_mul, signature_from_nine m 8 3 l.large (by decide) (by decide)]
    exact f3
  have b3 : f B 3 = ν := (application_at A m F 8 f3 l.a83).trans f4
  have fixed (i) (hi : i < 3) := fixes_below_signature A m B i (by omega)
  have five : theta A m 5 < ν := h.five_lt_six.trans (h.six_lt_seven.trans u.c_nu)
  have mid : μ < ν := h.mu_lt_five.trans five
  have sv : f S ν < m := u.S_next.trans_lt (h.eight_lt_upper.trans h.upper_below)
  have fv : f F ν < m :=
    (application_at A m S π u.S_first pμ).trans_lt
      ((act_strict_below_cap A m S _ _ five sv).trans sv)
  have bv : f B ν < m :=
    (application_at A m F 8 f4 h.p84).trans_lt
      ((act_strict_below_cap A m F _ _ mid fv).trans fv)
  have r2 : f (scale A m) 2 = f B 4 := application_at A m B 1 (fixed 2 (by decide)) l.j2
  have four := (act_mono A m B (by omega : 4 ≤ ν)).trans_lt bv
  have j3 := act_from_low A m 1 3 256 8 l.large (LowProducts.v1_8 (A 9)) (by decide) (by decide)
  have rv : f (scale A m) ν < m :=
    (application_at A m B 1 b3 j3).trans_lt
      ((act_strict_below_cap A m B 8 ν (by omega) bv).trans bv)
  have low : ceiling A m < f (scale A m) ν :=
    act_strict_below_cap A m _ _ _ u.c_nu rv
  exact ⟨(application_at A m B 1 (fixed 0 (by decide)) l.j0).trans (fixed 1 (by decide)),
    (application_at A m B 1 (fixed 1 (by decide)) l.j1).trans (fixed 2 (by decide)),
    b3.symm.trans_lt ((act_strict_below_cap A m B _ _ (by decide : 3 < 4) four).trans_eq r2.symm),
    by omega⟩

end TheoremD
