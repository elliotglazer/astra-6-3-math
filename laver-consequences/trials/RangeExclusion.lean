import RangeCutoff

/-! For a prescribed cutoff only the finite initial segment remains.
At a standard index a standard hit bounds the possible least hit, even
when the model under consideration has nonstandard table levels. -/
namespace LTF.GROWTH.LocalTrial.Trace.Tape
open scoped LTF.HUGE.Finite
open LTF.A.Model
open Laver.Arith (PA Term)
variable {q : WitnessBlock 1} {t : Term 1} {c K s : Nat}

/-- It suffices to verify the missing indices at standard levels up to s. -/
theorem rangeFinite (tail : PA (rangeClaim K q t)) (hs : 1 ≤ s)
    (test : 2^K ≤ Laver.period s)
    (before : ∀ k, c ≤ k → k < K → ∀ u, 1 ≤ u → u ≤ s → 2^k ≤ Laver.period u →
      ∃ z : Nat, z+1 < u ∧ q.Covers (val (ext k Fin.elim0) t) z) :
    PA (rangeClaim c q t) := by
  apply completeness
  intro M _ _
  apply (rangeClaim_iff ..).mpr
  intro k low v hit
  by_cases small : lt k (num K)
  · obtain ⟨i,hi,rfl⟩ := lt_num_iff.mp small
    have ci : c ≤ i := by
      rcases low with lt | eq
      · exact Nat.le_of_lt (num_lt.mp lt)
      · exact Nat.le_of_eq (num_inj.mp eq)
    have use (u : Nat) (pos : 1 ≤ u) (upper : u ≤ s) (period : 2^i ≤ Laver.period u)
        (fits : le (num u) v) :
        ∃ z, lt (S z) v ∧ q.Covers (val (ext (num i) Fin.elim0) t) z := by
      obtain ⟨z,hz,yes⟩ := before i ci hi u pos upper period
      refine ⟨num z,lt_of_lt_of_le (by rw [← numeral]; exact num_lt.mpr hz) fits,?_⟩
      apply (q.intervalAt t _ _).mp
      apply result_num (p := q.interval t) (x := i) (y := z)
      apply (Laver.Arith.BForm.toForm_correct ..).mp
      exact (HUGE.Finite.standardSat (ext z (ext i Fin.elim0)) (q.interval t).toForm).mp
        ((q.intervalAt t (ext i Fin.elim0) z).mpr yes)
    by_cases short : lt v (num s)
    · obtain ⟨u,hu,rfl⟩ := lt_num_iff.mp short
      exact use u (standard hit).1 (Nat.le_of_lt hu) (standard hit).2 (le_refl _)
    · exact use s hs (Nat.le_refl _) (Nat.le_trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi)) test) (le_of_not_lt short)
  · exact (rangeClaim_iff ..).mp (sound tail _) k (le_of_not_lt small) v hit

theorem rangeComplete (h : HugeProof q) (ltables : Laver.LT) (t : Term 1) (c : Nat) :
    PA (rangeClaim c q t) ↔ (rangeClaim c q t).eval Fin.elim0 := by
  constructor
  · exact fun d ↦ (HUGE.Finite.standardSat _ _).mp (sound d _)
  intro truth
  have trueAt := (rangeClaim_iff (M := Nat) c q t).mp
    ((HUGE.Finite.standardSat _ _).mpr truth)
  obtain ⟨s,hs,hit⟩ := ltables (rangeCutoff h ltables t)
  apply rangeFinite (rangeCutoffPA h ltables t) hs hit
  intro k low _ u pos _ period
  exact trueAt k (Nat.lt_or_eq_of_le low) u (LocalTrial.ground pos period)

#print axioms rangeFinite
#print axioms rangeComplete
end LTF.GROWTH.LocalTrial.Trace.Tape
