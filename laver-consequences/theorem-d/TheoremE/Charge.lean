import TheoremD.Comparison
import Q5Bounds.Q5.Lower.Request

/-! Sufficient size tests for the expanded Hilbert tree. The height counts nodes
on a branch. The width here is the largest charge of a single node, including its
context and all rule-specific annotations. -/

namespace TheoremE.Charge
open Q5Bounds.Q5.Lower Hierarchy
open TheoremD TheoremD.Comparison
open LaverWA0 WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {T : Theory lang} {F : SortContext lang} {p : OpenFormula lang F}

def height {F : SortContext lang} {p : OpenFormula lang F} (d : HilbertDerivation T F p) : Nat :=
  match d with
  | .logical_axiom _ | .theory_axiom _ => 1
  | .modus_ponens a b => max (height a) (height b) + 1
  | .forall_generalization a | .free_strengthening a | .free_substitution _ a => height a + 1

def width {F : SortContext lang} {p : OpenFormula lang F} (d : HilbertDerivation T F p) : Nat :=
  let base := F.length + formulaSize p + 1
  match d with
  | .logical_axiom a => base + annotationSize a
  | .theory_axiom _ => base
  | .modus_ponens a b => max base (max (width a) (width b))
  | .forall_generalization a | .free_strengthening a => max base (width a)
  | .free_substitution θ a => max (base + substitutionSize θ) (width a)

theorem tree (d : HilbertDerivation T F p) (W : Nat) (fits : width d ≤ W) :
    proofSize d + W ≤ 2^height d * W := by
  induction d with
  | logical_axiom | theory_axiom =>
    rw [width] at fits
    rw [proofSize, height, Nat.pow_one]
    dsimp only at fits ⊢
    omega
  | modus_ponens a b ha hb =>
    rw [width] at fits
    dsimp only at fits
    have lift {i : Nat} (h : i ≤ max (height a) (height b)) :
        2^i * W ≤ 2^max (height a) (height b) * W :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
    have := (ha (by omega)).trans (lift (le_max_left ..))
    have := (hb (by omega)).trans (lift (le_max_right ..))
    rw [proofSize,height,Nat.pow_succ',Nat.mul_assoc]
    omega
  | forall_generalization a ih | free_strengthening a ih =>
    rw [width] at fits
    dsimp only at fits
    have := ih (by omega)
    rw [proofSize,height,Nat.pow_succ',Nat.mul_assoc]
    omega

  | free_substitution _ a ih =>
    have aux {f g l c w z t : Nat} (h : max (f+g+1+l) c ≤ w)
        (i : z+w ≤ t) : f+g+1+(l+z)+w ≤ 2*t := by omega
    rw [width] at fits
    dsimp only at fits
    rw [proofSize,height,Nat.pow_succ',Nat.mul_assoc]
    exact aux fits (ih (by omega))

theorem double (x : Nat) : 2*x ≤ level 0 x := by
  have aux (n a : Nat) : Nat.succ^[n] a = a+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  change 2*x ≤ Nat.succ^[x+1] x
  rw [aux]
  omega

theorem exp (n : Nat) (pos : 1 ≤ n) : 2^n ≤ fastEpsilon n := by
  have aux (k : Nat) : 2^k ≤ (level 0)^[k] n := by
    induction k with
    | zero => exact pos
    | succ k ih =>
      rw [Nat.pow_succ', Function.iterate_succ_apply']
      exact (Nat.mul_le_mul_left _ ih).trans (double _)
  have h := iter_le (dom 1) (step_ok 0) (step_ok 0) ((dom 2).refl (step_ok 0))
    (Nat.succ_le_succ pos) Nat.succ succ_ok n trivial
  rw [← level_eq]
  exact ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans
    (aux (n+1))).trans (Nat.le_trans h (level_le n pos))

theorem twoSteps (n : Nat) (pos : 1 ≤ n) :
    fastEpsilon (fastEpsilon n) ≤ first n := by
  cases n with
  | zero => cases pos
  | succ n => exact iterate_le epsilon_gt n (fastEpsilon (fastEpsilon (n+1)))

theorem room (a b : Nat) (lo : 1 ≤ a) (ab : a ≤ b) :
    2^fastEpsilon a * fastEpsilon a ≤ second b := by
  have pos := epsilon_gt a
  have pos' := epsilon_gt b
  have mono := epsilon_mono ab
  have dbl : 2 * fastEpsilon a ≤ fastEpsilon (fastEpsilon b) := by
    rw [← level_eq (fastEpsilon b)]
    exact (Nat.mul_le_mul_left 2 mono).trans
      ((double _).trans (level_le _ (Nat.zero_le _)))
  have upper := twoSteps b (lo.trans ab)
  have hi := epsilon_gt (fastEpsilon b)
  have grow (n : Nat) : n < first n :=
    (epsilon_gt n).trans_le (iterate_le epsilon_gt n (fastEpsilon n))
  calc
    _ ≤ 2^fastEpsilon a * 2^fastEpsilon a :=
      Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
    _ = 2^(2*fastEpsilon a) := by rw [Nat.two_mul, Nat.pow_add]
    _ ≤ 2^first b := Nat.pow_le_pow_right (by decide) (dbl.trans upper)
    _ ≤ fastEpsilon (first b) := exp _ (by omega)
    _ ≤ first (first b) := iterate_le epsilon_gt _ _
    _ ≤ second b := by
      cases b with
      | zero => omega
      | succ k => exact iterate_le grow k (first (first (k+1)))

theorem fits (d : HilbertDerivation T F p) (h : height d ≤ fastEpsilon 120)
    (w : width d ≤ fastEpsilon 120) : proofSize d ≤ second 2047 :=
  (Nat.le_add_right _ _).trans ((tree d _ w).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)).trans
      (room 120 2047 (by decide) (by decide))))

end TheoremE.Charge
