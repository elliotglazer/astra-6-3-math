import SquareInputs

/-!
Finite carry at an aligned cut. Project to the actual value of the action,
restore the lower digits at that level, then read the result back upstairs.
This replaces the use of unbounded first-row periods in ShiftedBoundary.
-/
namespace Gamma11
open LaverLowerBounds LaverLowerBounds.FiniteTable Backward

theorem shifted_action_bound {a s w : Nat}
    (dyadic : IsDyadic w) (multiple : w ∣ s) (aligned : 2^s ∣ a) (m : Nat) :
    act tables m (a+2^s-1) w ≤ act tables m a (s+w) := by
  let u := act tables m (a+2^s-1) w
  have cap : u ≤ m := act_le ..
  by_cases room : s ≤ u
  · have atCut : act tables u (fillLow a s) w = u := by
      have pos := Nat.two_pow_pos s
      rw [fillLow, Nat.mul_div_cancel' aligned, show a+(2^s-1) = a+2^s-1 by omega,
        act_at_smaller_degree tables cap]
      exact Nat.min_self _
    have restored := restore_tail finite_restoration s w room
      ⟨w, dyadic, Nat.le_refl _, multiple⟩ atCut
    rw [Nat.add_comm, act_at_smaller_degree tables cap] at restored
    exact Nat.le_trans (Nat.le_of_eq restored.symm) (Nat.min_le_right ..)
  · exact Nat.le_trans (le_act tables m a u cap) (act_mono tables m a (by omega))

/-- A cleared block acts additively while each intermediate row passes the period test. -/
theorem guarded_shift_multiplication {m a s w : Nat} (dyadic : IsDyadic w)
    (multiple : w ∣ s) (aligned : 2^(s+w) ∣ a)
    (i : Nat) (guard : ∀ j, 2 ≤ j → j ≤ i+1 → act tables m (a+2^s*j-1) w = m) :
    (tables m).mul (a+2^s-1) (i+1) = (a+2^s*(i+1)) % 2^m := by
  have pos := Nat.two_pow_pos s
  have next : a+2^s-1+1 = a+2^s := by omega
  induction i with
  | zero => rw [(tables m).mul_one, next, Nat.mul_one]
  | succ i ih =>
    let K := a+2^s*(i+1)
    have div : 2^s ∣ K := Nat.dvd_add
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right s w)) aligned) (Nat.dvd_mul_right ..)
    have plus : K+2^s = a+2^s*(i+1+1) := by rw [Nat.mul_succ, Nat.add_assoc]
    have hit := guard (i+1+1) (by omega) (Nat.le_refl _)
    rw [← plus] at hit
    have high := shifted_action_bound dyadic multiple div m
    rw [hit] at high
    have period := (le_act_iff tables m K (s+w) m (Nat.le_refl _)).mp high
    have zero := (le_act_iff tables m (K+2^s-1) w m (Nat.le_refl _)).mp (Nat.le_of_eq hit.symm)
    have carry := finite_block_of_restore finite_restoration dyadic multiple div
      ((canonical_mul m _ _).symm.trans zero)
    rw [(tables m).row_recurrence _ (i+1), ih (fun j lo hi ↦ guard j lo (by omega)),
      (tables m).mul_mod_left, next, add_period_background aligned period, carry, plus]

end Gamma11
