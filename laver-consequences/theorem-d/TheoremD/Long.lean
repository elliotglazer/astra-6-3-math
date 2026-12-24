import TheoremD.Budget
import ProofLength.LongLine

/-! Optional longer start. Import hzyhhzy's bridge on the very same family,
then double the iteration count by transporting a prefix and both auxiliary rows. -/

namespace TheoremD.Long
open Q5Bounds FiniteTable Q5.Lower
open LaverLowerBounds.FiniteTable.ProofSize

variable {A : BinaryFamily} {m r a b u v t n : Nat}

def family (A : BinaryFamily) : LaverLowerBounds.FiniteTable.BinaryFamily :=
  fun i ↦ ⟨(A i).positive, (A i).op, (A i).left_distrib, (A i).right_one⟩

theorem sig_eq (m x : Nat) : LaverLowerBounds.FiniteTable.signature m x = signature m x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [LaverLowerBounds.FiniteTable.signature, signature, ih]

theorem act_eq (A : BinaryFamily) (m e i : Nat) :
    LaverLowerBounds.FiniteTable.act (family A) m e i = act A m e i :=
  sig_eq m ((A m).mul e (2^i))

theorem convertLine (h : LaverLowerBounds.FiniteTable.Lined (family A) m r n a b) :
    Lined A m r n a b := by
  induction h with
  | nil h => exact .nil h
  | cons e sig u v lt _ ih =>
    exact .cons e ((sig_eq ..).symm.trans sig) ((act_eq ..).symm.trans u)
      ((act_eq ..).symm.trans v) lt ih

theorem splitLast (line : Lined A m r (n+1) a b) :
    ∃ x e, Lined A m r n a x ∧ signature m e = r ∧ act A m e r = x ∧ act A m e x = b := by
  induction n generalizing a with
  | zero =>
    cases line with
    | cons e sig ea eb lt tail =>
      cases tail with
      | nil h => exact ⟨_, e, .nil (lt.trans h), sig, ea, eb⟩
  | succ n ih =>
    cases line with
    | cons e sig ea eb lt tail =>
      obtain ⟨x, f, part, hf, fx, fb⟩ := ih tail
      exact ⟨x, f, .cons e sig ea eb lt part, hf, fx, fb⟩

theorem doubled {g K} (low : 1 < a) (ab : a < b) (bu : b < u)
    (g0 : act A m g 0 = 1) (g1 : act A m g 1 = a) (ga : act A m g a = b)
    (k0 : act A m K 0 = a) (k1 : act A m K 1 = b) (ka : act A m K a = u)
    (start : Lined A m 0 t 1 a) (high : Lined A m a n u v) :
    Lined A m 0 (block^[2^n] t) 1 v := by
  induction n generalizing a b u v g K t with
  | zero =>
    cases high with
    | nil cap =>
      have im := start.map K (ka.trans_lt cap)
      rw [k0,k1,ka] at im
      exact growAlong start g0 g1 ga low ab im
  | succ n ih =>
    obtain ⟨x, e, part, sig, ea, ex⟩ := splitLast high
    have firstHalf := ih low ab bu g0 g1 ga k0 k1 ka start part
    have fix (i) (hi : i < a) := fixes_below_signature A m e i (sig ▸ hi)
    have h0 := fix 0 (by omega)
    have h1 := fix 1 low
    have endpt := ex.trans_lt high.endpoints.2
    have secondHalf := part.map e endpt
    rw [ea,ex] at secondHalf
    have ux := part.endpoints.1
    have xb := ea.symm.trans_lt (act_strict_below_cap A m e _ _ ab
      ((act_mono A m e (bu.le.trans ux)).trans_lt endpt))
    have step := act_strict_below_cap A m e _ _ bu ((act_mono A m e ux).trans_lt endpt)
    rw [Nat.pow_succ, Nat.mul_two, Function.iterate_add_apply]
    exact ih (by omega) xb step
      ((application_at A m e g h0 g0).trans h1) ((application_at A m e g h1 g1).trans ea)
      (application_at A m e g ea ga) ((application_at A m e K h0 k0).trans ea)
      (application_at A m e K h1 k1) (application_at A m e K ea ka) firstHalf secondHalf

theorem iter_eq (n x : Nat) : iterLine n x = grow^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterLine, ih, Function.iterate_succ_apply]; rfl

def extendedLength (k : Nat) := block^[2^(grow^[k] 8 - 8)] 8

private theorem castLength {k l} (count : 8+k = iterLine n 8)
    (result : Lined A m 0 (block^[2^k] 8) 1 l) :
    Lined A m 0 (extendedLength n) 1 l := by
  unfold extendedLength
  rw [iter_eq] at count
  rw [show grow^[n] 8 - 8 = k by omega]
  exact result

theorem longLine (hm : PeriodAtLeast32 (A m)) :
    ∃ z, Lined A m 0 (extendedLength 256) 1 z ∧ z < theta A m 5 := by
  have nine := (liftRows hm).large
  have live : theta A m 5 < m := (fanSeed A m hm).points.below (i := 5) (by decide)
  have bound := xi_below_theta (family A) m nine ((act_eq ..).trans_lt live)
  obtain ⟨less, ⟨w⟩⟩ := makeBridge (family A) m nine (Or.inr (bound.trans
    ((act_eq ..).trans_lt live)))
  obtain ⟨k, line, count⟩ := bridgeLine w
  have top : rho (family A) m < theta A m 5 := less.trans (bound.trans_eq (act_eq ..))
  have start : Lined A m 0 8 1 w.a := by
    rw [w.ga, act_eq]
    exact TheoremD.eight hm
  have result := doubled (by have := w.lo; omega : 1 < w.a) (w.ad.trans w.db) (w.bc.trans w.cu)
    ((act_eq ..).symm.trans w.g0) ((act_eq ..).symm.trans w.g1) ((act_eq ..).symm.trans w.ga')
    ((act_eq ..).symm.trans w.k0) ((act_eq ..).symm.trans w.k1) ((act_eq ..).symm.trans w.ka)
    start (convertLine line)
  exact ⟨_, castLength count result, top⟩

end TheoremD.Long
