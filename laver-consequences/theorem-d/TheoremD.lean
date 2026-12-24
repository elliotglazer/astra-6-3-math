import TheoremD.Comparison
import TheoremD.Statement
import Q5Bounds.Q5.Lower

/-! Theorem D with Goucher's reflection deduction supplied. -/

namespace TheoremD
open Q5Bounds Q5 Q5.Lower

/-- The charge is two successors above Goucher's fastEpsilon, evaluated at 2047.
All witnesses are strictly below the explicit smaller order. -/
theorem theoremD (h : ∃ d, 32 ≤ period d 1) :
    ceiling tables (q5 h) < q5 h - 1 ∧
    WitnessBound ZFCsuperhuge (ceiling tables (q5 h)) (second 2047) ∧
    maxLeastWitness ZFCsuperhuge (second 2047) < ceiling tables (q5 h) :=
  advertised bounded_reflection h

/-- The entire range in the first part of Theorem D. -/
theorem theoremD_range (h : ∃ d, 32 ≤ period d 1) {i : Nat} (hi : eligible basicLength i) :
    Bound (q5 h) i :=
  atCrossing bounded_reflection h hi

end TheoremD
