import TheoremD.Statement
import TheoremD.Extension

namespace TheoremD.Long
open Q5Bounds Q5 Q5.Lower

theorem atCrossing (valid : Reflection) (h : ∃ d, 32 ≤ period d 1)
    {i : Nat} (hi : eligible (extendedLength 256) i) : Bound (q5 h) i := by
  apply collect (firstTable h)
  intro p hp
  exact ofReflection valid (firstTable h) hi hp

end TheoremD.Long
