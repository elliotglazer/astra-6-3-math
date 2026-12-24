import TheoremD
import TheoremD.ExtendedStatement

namespace TheoremD
open Q5Bounds Q5

/-- The optional longer range. The low configuration is proved by the imported bridge. -/
theorem theoremD_extended (h : ∃ d, 32 ≤ period d 1) {i : Nat}
    (hi : eligible (Long.extendedLength 256) i) : Bound (q5 h) i :=
  Long.atCrossing bounded_reflection h hi

end TheoremD
