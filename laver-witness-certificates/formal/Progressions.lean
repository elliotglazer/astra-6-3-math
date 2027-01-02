import Certificates

/-! Find the required residue in any odd-step progression, including
progressions beginning at label 1. -/

open Laver Laver.Dynamics.Atoms

namespace Witness

theorem odd_residue (k a d : Nat) (odd : d % 2 = 1) :
    ∃ j < 2^k, 2^k ∣ a + d*j := by
  induction k with
  | zero => exact ⟨0,by decide,Nat.one_dvd _⟩
  | succ k ih =>
    obtain ⟨j,hj,t,e⟩ := ih
    rw [Nat.pow_succ]
    by_cases even : 2 ∣ t
    · exact ⟨j,by omega,by rw [e]; exact Nat.mul_dvd_mul_left _ even⟩
    refine ⟨j+2^k,by omega,?_⟩
    rw [Nat.mul_add, ← Nat.add_assoc, e, Nat.mul_comm d, ← Nat.mul_add]
    exact Nat.mul_dvd_mul_left _ (by omega)

theorem good_block {k m a d : Nat} (big : 1 < a) (odd : d % 2 = 1)
    (block : ∀ i, i < 2^k → Atom m (a+d*i)) :
    ∃ t < m, First k t := by
  obtain ⟨j,hj,div⟩ := odd_residue k (a-1) d odd
  apply atom_certificate (by omega) div
  rw [show a-1+d*j+1 = a+d*j by omega]
  exact block j hj

theorem odd_progression {k m a d : Nat} (pos : 0 < a) (odd : d % 2 = 1)
    (progression : ∀ i, i < 2^k+1 → Atom m (a+d*i)) :
    ∃ t < m, First k t := by
  apply good_block (by omega : 1 < a+d) odd
  intro j hj
  have h := progression (j+1) (by omega)
  rw [Nat.mul_succ] at h
  rwa [show a+d+d*j = a+(d*j+d) by omega]

theorem thirty_three_odd {m a d : Nat} (pos : 0 < a) (odd : d % 2 = 1)
    (progression : ∀ i, i < 33 → Atom m (a+d*i)) :
    ∃ t < m, First 5 t :=
  odd_progression pos odd progression


open Classical

noncomputable def missing (m a d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => missing m a d n + if Atom m (a+d*n) then 0 else 1

theorem missing_mono {m a d i j : Nat} (le : i ≤ j) :
    missing m a d i ≤ missing m a d j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · rw [missing]
      exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    rw [show i = j+1 by omega]
    exact Nat.le_refl _

theorem robust {k m a d N : Nat} (big : 1 < a) (odd : d % 2 = 1)
    (few : missing m a d N < N / 2^k) : ∃ t < m, First k t := by
  apply Classical.byContradiction
  intro none
  have lower (b : Nat) : b ≤ missing m a d (b*2^k) := by
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      by_cases h : b+1 ≤ missing m a d ((b+1)*2^k)
      · exact h
      apply False.elim
      apply none
      apply good_block (by omega : 1 < a+d*(b*2^k)) odd
      intro i hi
      let j := b*2^k+i
      have lo := missing_mono (m := m) (a := a) (d := d) (by unfold j; omega : b*2^k ≤ j)
      have up := missing_mono (m := m) (a := a) (d := d)
        (by unfold j; rw [Nat.succ_mul]; omega : j+1 ≤ (b+1)*2^k)
      rw [missing] at up
      rw [Nat.add_assoc, ← Nat.mul_add]
      change Atom m (a+d*j)
      split at up
      · assumption
      omega
  exact Nat.not_le_of_lt few (Nat.le_trans (lower _) (missing_mono (Nat.div_mul_le_self _ _)))

end Witness
