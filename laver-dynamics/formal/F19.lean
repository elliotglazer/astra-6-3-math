import Aligned

/-! The successor diagonal, the next hit and the delayed drop. -/
namespace Laver.Dynamics.Diagonal

set_option exponentiation.threshold 2048

def Old (t : Nat) : Prop :=
  ∀ j, j < 2^256 → table t (2^256-3) j = pi 256 256 j

def Doubled (t : Nat) : Prop :=
  rowPeriod (t+1) (2^256-3) = 2^257 ∧
    ∀ j, j < 2^256 → table (t+1) (2^256-3) j = pi 256 256 j ∧
      table (t+1) (2^256-3) (j+2^256) = pi 256 256 j + 2^t

private theorem digit_eq {p k t u : Nat} (cap : p^(k+1) = t) (prev : p^k = u) :
    digit p k = 2^t-2^u := by rw [digit,cap,prev]

theorem half_entry {t u : Nat} (cap : 256^256 = t) (prev : 256^255 = u)
    (old : Old t) : table t (2^256-3) (2^255) = 2^t-2^u := by
  rw [old _ (by decide), single (by decide)]
  exact digit_eq cap prev

/-- All carries have been reduced to the one-level lemma, with no extra
hypothesis on the period of the old diagonal or any successor entry. -/
theorem f19 {t u : Nat} (cap : 256^256 = t) (prev : 256^255 = u)
    (old : Old t) (lift : OneLevel 256 t u) :
    Doubled t ∧ act (t+1) (2^256-3) 256 = t := by
  have lo := preserved (k := 255) (by decide) cap prev small_survives old lift
  have lt : u < t := by
    rw [← prev, ← cap]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have early : 256 ≤ t := by
    rw [← cap]
    exact Nat.pow_le_pow_right (by decide : 0 < 256) (by decide : 1 ≤ 256)
  have h := half_entry cap prev old
  have per := (old_rank lt early h).1
  have e := lo (2^255) (by decide)
  rw [← old _ (by decide), h] at e
  have both := doubled_row lt (by omega) per e
  refine ⟨⟨both.1,fun j hj ↦ ?_⟩, (low_lift_iff lt (by omega) h).mpr e⟩
  rw [← old _ hj]
  exact both.2 j hj

theorem cap_eq : 256^256 = 2^2048 := (Nat.pow_mul 2 8 256).symm

theorem g23_of_carries (old : Old (2^2048)) (lift : OneLevel 256 (2^2048) (256^255)) :
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 :=
  g23 (f19 cap_eq rfl old lift).2

end Laver.Dynamics.Diagonal
