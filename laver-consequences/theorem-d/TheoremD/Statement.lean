import TheoremD.Compile

/-! Statements at the first crossing, keeping the proof of reflection explicit. -/

namespace TheoremD
open Q5Bounds Q5 Q5.Lower

/-- Existence for every request is separate from the least-witness maximum. -/
def Bound (order i : Nat) : Prop :=
  ceiling tables order < order - 1 ∧
  WitnessBound ZFCsuperhuge (ceiling tables order) (second i) ∧
  maxLeastWitness ZFCsuperhuge (second i) < ceiling tables order

theorem collect {m i} (hm : FiniteTable.PeriodAtLeast32 (tables m))
    (w : WitnessBound ZFCsuperhuge (ceiling tables m) (second i)) : Bound m i :=
  ⟨(scaleData hm).below, @w, WitnessBound.leastWitnesses_lt (@w) (ceiling_pos hm)⟩

theorem atCrossing (valid : Reflection) (h : ∃ d, 32 ≤ period d 1)
    {i : Nat} (hi : eligible basicLength i) : Bound (q5 h) i := by
  apply collect (firstTable h)
  intro p hp
  exact ofReflection valid (firstTable h) hi hp

theorem advertised (valid : Reflection) (h : ∃ d, 32 ≤ period d 1) :
    Bound (q5 h) 2047 :=
  atCrossing valid h advertisedRange

end TheoremD
