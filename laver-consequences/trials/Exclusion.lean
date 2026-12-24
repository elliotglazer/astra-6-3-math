import LocalTrial
import Finite

/-! A PA derivability result. The length is one fixed *standard* integer.
No standard-length extraction from a proof in a large-cardinal theory is assumed
to have been formalized. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (PA BForm)

def Certificate (p : BForm 2) (n : Nat) :=
  ∀ (M : Type) [Ops M] [IsPA M], ∀ η : Fin 33 → M, Trial.Realizes η (num n) →
    ∀ x, Trial.Fits η x → ∃ y, lt y (η 26) ∧ result p x y

/-- No hit beyond the finite orbit and no truth premise are needed for the tail. -/
theorem tail {p : BForm 2} {n h : Nat} {u : Nat → Nat}
    (pos : 0 < n) (big : 5 < h) (len : n ≤ h) (a : Seed (depth n h) u)
    (certificate : Certificate p n) :
    PA (comparison (bound h (u (depth n h))) p) := by
  apply completeness
  intro M _ _
  apply (comparison_iff ..).mpr
  exact fun _ hk _ ht ↦ payoff pos big len a (certificate M) hk ht

#print axioms tail


/-- The finite version requires one large standard hit, in addition to an upper orbit.
Truth only has to be checked before the cutoff. -/
theorem finite {p : BForm 2} {n h s c : Nat} {u : Nat → Nat}
    (pos : 0 < n) (big : 5 < h) (len : n ≤ h) (a : Seed (depth n h) u)
    (certificate : Certificate p n)
    (hs : 1 ≤ s) (large : 2^(bound h (u (depth n h))) ≤ Laver.period s)
    (before : ∀ k, c ≤ k → k < bound h (u (depth n h)) → TrueAt p k) :
    PA (comparison c p) := by
  apply completeness
  intro M _ _
  apply (comparison_iff c p).mpr
  intro k low t ht x hx
  by_cases e : lt k (num (bound h (u (depth n h))))
  · obtain ⟨i,hi,rfl⟩ := lt_num_iff.mp e
    have little : c ≤ i := by
      rcases low with b|b
      · exact Nat.le_of_lt (num_lt.mp b)
      · exact Nat.le_of_eq (num_inj.mp b)
    exact initial (before i little hi) hs
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi)) large) ht hx
  · exact payoff pos big len a (certificate M) (le_of_not_lt e) ht x hx

theorem seed (ltables : Laver.LT) (r : Nat) : ∃ u, Seed r u := by
  let next (i : Nat) := (ltables (i+1)).choose - 1
  let u := Nat.rec (motive := fun _ ↦ Nat) 0 (fun _ v ↦ next v)
  refine ⟨u,rfl,?_⟩
  intro i _
  have h := (ltables (u i + 1)).choose_spec
  change _ ≤ Laver.period ((ltables (u i + 1)).choose - 1 + 1)
  rw [Nat.sub_add_cancel h.1]
  exact h.2

/-- External LT supplies only finitely many standard tests. The conclusion is
derivability in plain PA. -/
theorem exclusion {p : BForm 2} {n c : Nat} (ltables : Laver.LT) (pos : 0 < n)
    (certificate : Certificate p n) (truth : ∀ k, c ≤ k → TrueAt p k) :
    PA (comparison c p) := by
  let h := max 6 n
  obtain ⟨u,a⟩ := seed ltables (depth n h)
  obtain ⟨s,hs,large⟩ := ltables (bound h (u (depth n h)))
  exact finite pos (by omega) (Nat.le_max_right 6 n) a certificate hs large
    (fun k hk _ ↦ truth k hk)

#print axioms finite
#print axioms seed
#print axioms exclusion
end LTF.GROWTH.LocalTrial
