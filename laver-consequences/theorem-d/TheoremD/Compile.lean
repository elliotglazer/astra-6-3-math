import TheoremD.Client
import Q5Bounds.Q5.Lower.Frontend.GenericZFDCPositive
import Q5Bounds.Q5.Lower.LeastWitness

/-! Uniform compilation at the larger allowance. Only the source deduction
remains as a parameter here. The root module instantiates it with bounded_reflection. -/

namespace TheoremD
open Q5Bounds Q5 Q5.Lower FiniteTable
open Q5Bounds.Frontend.Source.Forcing.Realize.Critical
open LaverWA0

abbrev Reflection :=
  Frontend.Source.Deduction context conclusion (2^256 + 101) (2^256 + 101)

variable {m i L : Nat}

set_option exponentiation.threshold 512 in
theorem compile (valid : Reflection) (hm : PeriodAtLeast32 (tables m))
    (seed : Seed tables m (theta tables m 7) (bill L)) (fits : allowance ≤ L) :
    WitnessBound ZFCsuperhuge (ceiling tables m) L := by
  have small : 2^256 + 101 + 5 ≤ allowance := by decide
  have setup : 5960 ≤ allowance := by decide
  obtain ⟨script, paid⟩ := boundedScript (small.trans fits) (setup.trans fits) valid
  intro p hp
  exact fromScript hm seed
    ⟨MoveDynamicNumericalExit.translatedArithmetic _
        (MatrixEval.shape MatrixEval.reject).arithmetic,
      MatrixEval.answers MatrixEval.reject_safe⟩ (install L) script paid hp

theorem fromSeed (valid : Reflection) (hm : PeriodAtLeast32 (tables m))
    (seed : Seed tables m (theta tables m 7) (bill (max allowance (second i)))) :
    WitnessBound ZFCsuperhuge (ceiling tables m) (second i) := by
  intro p hp D charge
  exact compile valid hm seed (le_max_left ..) hp D (charge.trans (le_max_right ..))

theorem ofReflection (valid : Reflection) (hm : PeriodAtLeast32 (tables m))
    (hi : eligible basicLength i) :
    WitnessBound ZFCsuperhuge (ceiling tables m) (second i) := by
  intro p hp
  exact fromSeed (i := i) valid hm (plainSeed (i := i) hm hi) hp

theorem advertisedRange : eligible basicLength 2047 := by
  have aux (x : Nat) (h : 2048 ≤ x) : eligible x 2047 := by
    unfold eligible
    have := stretch (by omega : 20 ≤ x)
    omega
  exact aux _ basic_large

theorem ceiling_pos (hm : PeriodAtLeast32 (tables m)) : 0 < ceiling tables m := by
  have hl : 4 < theta tables m 7 :=
    (fanSeed tables m hm).points.strict (i := 3) (j := 7) (by decide) (by decide)
  have sm : theta tables m 7 < m := (fanSeed tables m hm).points.below (i := 7) (by decide)
  exact lt_of_lt_of_le ((by decide : 0 < 4).trans hl) (le_act _ _ _ _ sm.le)

end TheoremD
