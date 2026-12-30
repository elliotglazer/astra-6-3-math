import TheoremE.Bound
import TheoremE.Seed
import TheoremE.Catalogue
import TheoremE.Termination
import TheoremE.Charge

/-! Theorem E for a supplied primitive recursive coding. A catalogue gives the
syntax test and timed simulators. No global termination hypothesis is used to
extract the adaptive bound from a sufficiently short proof of the generated request. -/

namespace TheoremE
open Q5Bounds Q5 Q5.Lower TheoremD LaverWA0

variable (d : Catalogue)

/-- A single explicit matrix, independent of both the table and the client's choices. -/
def matrix : Matrix := certificate d.encoding (Machine.start 120)

theorem matrix_bounded : RawEndpoint.Bounded (matrix d) :=
  bounded d.encoding (Machine.start 120)

theorem matrix_correct :
    (∃ w, witnessed (matrix d) w) ↔ ∃ r s v, d.book.Sweep seed r s v :=
  certificate_iff d.encoding (Machine.start 120)

/-- Semantic existence is separate from a proof in the specified calculus. -/
theorem standard (sound : d.book.Sound) : ∃ w, witnessed (matrix d) w :=
  (matrix_correct d).mpr (sound.sweep _)

variable (h : ∃ m, 32 ≤ period m 1) (proof : Request ZFCsuperhuge (matrix d))

theorem theoremE_original (cost : proofSize proof ≤ seed) :
    ∃ r s v, Result d.book (q5 h) r s v ∧ v+2 < q5 h :=
  original d.encoding (Machine.start 120) h proof cost

theorem theoremE (cost : proofSize proof ≤ second 2047) :
    ∃ r s v, Result d.book (q5 h) r s v ∧ v+2 < ceiling tables (q5 h) :=
  improved d.encoding (Machine.start 120) h proof cost

theorem theoremE_byHeight (depth : Charge.height proof ≤ seed)
    (localCost : Charge.width proof ≤ seed) :
    ∃ r s v, Result d.book (q5 h) r s v ∧ v+2 < ceiling tables (q5 h) :=
  theoremE d h proof (Charge.fits proof depth localCost)

end TheoremE
