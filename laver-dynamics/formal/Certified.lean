import LastMixed
import LastRows
import CarryCheck

/-! The level-257 computation closes the unshifted estimates and the
positive-offset 16-bit bound throughout the stated range of caps. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono

theorem thirteen_product : table 257 13 3 = 65534 := by
  obtain ⟨a,b⟩ := four_carries (Nat.le_refl _) Cert.GuardRows.guards
  exact thirteen_of_carries (Nat.le_refl _) a b

variable {t s : Nat}

theorem rank_256 (room : 257 ≤ t) (cap : t ≤ 256^256)
    (x : Nat) (lo : 1 ≤ x%2^256) (hi : x%2^256 ≤ 2^256-3) : table t x (2^256) = 0 :=
  long_rank room cap thirteen_product x lo hi

theorem jump_256 (room : 257 ≤ t) (cap : t ≤ 256^256)
    (z : Nat) (lo : 2 ≤ signature t z) (hi : signature t z < 256)
    (hit : 256 ≤ act t z (signature t z)) : act t z 256 = t :=
  long_jump room cap thirteen_product z lo hi hit

theorem offset_16 (room : 257 ≤ t) (cap : t ≤ 256^256)
    (mult : 16 ∣ s) (ds : 16 ≤ s) (span : s+16 ≤ 256) (a y : Nat)
    (lo : 1 ≤ y) (hi : y ≤ 65534) (word : a%2^(s+16) = 2^s*y+(2^s-1)) :
    table t a (2^16) = 0 :=
  last_offset room cap thirteen_product mult ds span a y lo hi word

/-- Transport the edge 1 → 4 → 16 through row 13. No value for 13*14
at the large cap is required. -/
theorem rank_thirteen (room : 257 ≤ t) (cap : t ≤ 256^256) :
    table t 13 (2^16) = 0 := by
  obtain ⟨_,a,b,_⟩ := thirteen_hits room thirteen_product
  have sig : signature t 14 = 1 := dyadic_tail_signature t 4 1 (by decide) (by omega)
  have z : signature t (table t 13 14) = 4 := by
    rw [← tables_agree,signature_mul,sig,action_agree,a]
  have h := act_intertwine t 13 14 1
  rw [a,scaling 1 (d := 4) rfl (by omega) (by decide),b] at h
  have jump := jump_256 room cap (table t 13 14) (by omega) (by omega)
    (by rw [z,h]; exact Nat.le_refl _)
  have step := act_intertwine t 13 14 4
  rw [b,jump,scaling 1 (d := 4) rfl (by omega) (by decide)] at step
  rw [← at_least (Nat.le_refl _),← step]
  exact Nat.le_refl _

end Laver.Dynamics.Diagonal
