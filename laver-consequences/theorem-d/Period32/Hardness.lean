import Period32.Syntax
import TheoremD
import TheoremE.Charge

/-! The lower bound is for a specified translation of a fixed sentence.
We separately charge double-negation elimination and expansion of shared lines. -/
namespace Period32
open Q5Bounds Q5 Q5.Lower Hierarchy TheoremD TheoremD.Comparison
open TheoremE.Charge
open LaverWA0 RawEndpoint WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)

abbrev Hit := ∃ d, 32 ≤ period d 1
abbrev crossing : Sentence lang := translation (.existsE N matrix)
abbrev barrier : Sentence lang := crossing.neg

theorem barrier_iff : (∀ w, ¬ witnessed matrix w) ↔ ∀ d, period d 1 < 32 := by
  rw [← not_exists,exact_iff,not_exists]
  simp only [not_le]

theorem sixteen : (∀ w, ¬ witnessed matrix w) ↔ ∀ d, period d 1 ≤ 16 := by
  rw [barrier_iff]
  refine ⟨fun h d ↦ ?_,fun h d ↦ (h d).trans_lt (by decide)⟩
  obtain ⟨k,_,eq⟩ := FiniteTable.period_is_power_two tables d 1 _ (period_spec d 1)
  have lt := h d
  rw [eq] at lt ⊢
  have le : k ≤ 4 := Nat.le_of_not_gt fun big ↦
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ k from big)) lt
  exact Nat.pow_le_pow_right (by decide : 0 < 2) le

theorem identity_iff : (∀ w, ¬ witnessed matrix w) ↔
    ∀ s, ∀ t : FiniteTable s, t.mul 1 16 = 0 := by
  rw [barrier_iff]
  constructor
  · intro small s t
    obtain ⟨d,_,rfl⟩ := Cyclic.binary t
    exact Classical.byContradiction fun ne ↦ Nat.not_lt_of_ge ((single t).mp ne) (small d)
  · intro all d
    exact Nat.lt_of_not_ge fun hit ↦ (single (tables d)).mpr hit (all _ _)

theorem leastSize (h : Hit) {w : Nat} (hw : witnessed matrix w) : 2^q5 h ≤ w := by
  obtain ⟨d,le,hit⟩ := read hw
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt fun lt ↦
    Nat.not_lt_of_ge hit ((q5_spec h).2 d lt))) le

theorem least (h : Hit) {w : Nat} (hw : witnessed matrix w) : q5 h ≤ w :=
  Nat.lt_two_pow_self.le.trans (leastSize h hw)

variable {T : Theory lang} {p : Sentence lang}

/-- Refute the negation of the translated existential, using the primitive
negation connective in the Hilbert language. -/
def eliminate (d : HilbertDerivation T [] p.neg.neg) : HilbertDerivation T [] p :=
  .modus_ponens (.modus_ponens d (.logical_axiom (.explosion p.neg p)))
    (.logical_axiom (.classical p))

theorem charge (d : HilbertDerivation T [] p.neg.neg) :
    proofSize (eliminate d) = proofSize d + 9*formulaSize p + 14 := by
  simp only [eliminate,proofSize,annotationSize,formulaSize,List.length_nil]
  omega

theorem cost (d : HilbertDerivation T [] p.neg.neg) :
    proofSize (eliminate d) ≤ 10 * proofSize d := by
  have h := conclusionCost d
  simp only [formulaSize,List.length_nil] at h
  rw [charge]
  omega

private theorem iter_mono {f : Nat → Nat} (mono : Monotone f) (n : Nat) :
    Monotone (f^[n]) := by
  induction n with
  | zero => exact fun _ _ h ↦ h
  | succ n ih => exact fun _ _ h ↦ ih (mono h)

private theorem first_mono : Monotone first := by
  intro a b le
  have step : ∀ j k, j ≤ k → fastEpsilon^[j] b ≤ fastEpsilon^[k] b := by
    intro j k hj
    induction hj with
    | refl => exact le_rfl
    | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (epsilon_gt _).le
  exact (iter_mono (f := fastEpsilon) (fun _ _ h ↦ epsilon_mono h) (a+1) le).trans
    (step _ _ (Nat.succ_le_succ le))

private theorem ample (x : Nat) (lo : 4 ≤ x) : 10 * (2^x * x) ≤ first x := by
  have grow : 2*x+4 ≤ 2^x := by
    induction lo with
    | refl => decide
    | @step n _ ih => rw [Nat.pow_succ]; omega
  have a := exp x (by omega)
  calc
    _ ≤ 2^4 * (2^x * 2^x) := Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    _ = 2^(2*x+4) := by rw [Nat.two_mul,Nat.pow_add,Nat.pow_add,Nat.mul_comm]
    _ ≤ 2^fastEpsilon x := Nat.pow_le_pow_right (by decide) (grow.trans a)
    _ ≤ fastEpsilon (fastEpsilon x) := exp _ (by omega)
    _ ≤ first x := twoSteps _ (by omega)

/-- A single increment of the index pays for both tree expansion and
the fixed logical overhead. No large value is evaluated. -/
theorem margin (i : Nat) (lo : 4 ≤ i) :
    10 * (2^second i * second i) ≤ second (i+1) := by
  have small : i < second i := (epsilon_gt i).trans (larger le_rfl (by omega))
  have le : second i ≤ first^[i+1] (i+1) := iter_mono first_mono _ (Nat.le_succ i)
  refine (ample _ (lo.trans small.le)).trans ((first_mono le).trans ?_)
  exact le_of_eq (Function.iterate_succ_apply' first (i+1) (i+1)).symm

theorem direct (h : Hit) {i : Nat} (b : Bound (q5 h) i)
    (d : Request ZFCsuperhuge matrix) : second i < proofSize d := by
  apply Nat.lt_of_not_ge
  intro small
  have lt := WitnessBound.lower (@b.2.1) bounded d small (fun _ ↦ least h)
  exact Nat.not_lt_of_ge (Nat.sub_le _ _) (lt.trans b.1)

/-- Every subtheory is measured by the same proof syntax. -/
theorem hard (h : Hit) {i : Nat} (lo : 4 ≤ i) (b : Bound (q5 h) (i+1))
    (sub : ∀ s, T s → ZFCsuperhuge s) (d : HilbertDerivation T [] barrier.neg) :
    2^second i * second i < proofSize d ∧
      (second i < height d ∨ second i < width d) := by
  have high := direct h b (extendProof sub (eliminate d))
  rw [proofSize_extend] at high
  have gt := (margin i lo).trans_lt (high.trans_le (cost d))
  have big : 2^second i * second i < proofSize d := by omega
  refine ⟨big,?_⟩
  by_cases w : width d ≤ second i
  · refine Or.inl (Nat.lt_of_not_ge fun small ↦ ?_)
    exact Nat.not_lt_of_ge (((Nat.le_add_right _ _).trans (tree d _ w)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))) big
  · exact Or.inr (Nat.lt_of_not_ge w)

theorem range : eligible basicLength (2047+1) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_trans (by decide : 12 ≤ 2048) basic_large)
  unfold eligible
  omega

theorem refutation (h : Hit) (d : HilbertDerivation ZFCsuperhuge [] barrier.neg) :
    2^second 2047 * second 2047 < proofSize d ∧
      (second 2047 < height d ∨ second 2047 < width d) :=
  hard h (by decide) (theoremD_range h range) (fun _ a ↦ a) d

end Period32
