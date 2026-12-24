import Period32.Direct
import Period32.Expansion

/-! Two distinct uses of Theorem D. The grid gives an unconditional
finite identity. The witness theorem controls proofs of a counterexample. -/
namespace Period32
open Power Q5Bounds Q5 Q5.Lower TheoremD
open LaverWA0 RawEndpoint WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)

namespace Power

theorem iterated (h : Unbounded) {n m : Nat} (test : Certificate (n+3) m) :
    2^((threshold h)^[n] 1) ≤ m :=
  generalLower _ (threshold_iff h) ((certificate_iff ..).mp test)

private theorem paid (n : Nat) : n ≤ bill n := by
  have exp (a : Nat) : a ≤ expand a :=
    Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have poly (a : Nat) : a ≤ 10^12 * (a+100)^10 := by
    have h : a+100 ≤ (a+100)^10 := Nat.le_self_pow (by decide) _
    exact (Nat.le_add_right _ _).trans
      (h.trans (Nat.le_mul_of_pos_left _ (by decide)))
  exact ((exp n).trans ((poly _).trans (exp _))).trans
    (Nat.le_trans (Nat.le_succ _) ((Nat.le_add_right _ _).trans (Nat.le_succ _)))

theorem numerical (h : Hit) {i : Nat} (hi : eligible basicLength i) :
    second i < q5 h := by
  obtain ⟨_,g,_⟩ := plainSeed (firstTable h) hi
  exact ((le_max_right ..).trans ((paid _).trans (g.index_le le_rfl))).trans_lt g.cap

/-- A universal finite identity. No existence of any crossing is assumed. -/
theorem finiteLaw {i m : Nat} (hi : eligible basicLength i) (small : m ≤ 2^second i)
    (op : Fin m → Fin m → Fin m) (x : Fin m) (ld : LD op)
    (inj : Function.Injective (fun y ↦ op y x)) :
    op (op x (op x (op x (op x x)))) x = x := by
  apply Classical.byContradiction
  intro ne
  have ok : Fits 7 m := ⟨op,x,ld,inj,(detects ld inj).mpr ne⟩
  have h := exists_iff.mp ⟨m,ok⟩
  have le := (minSeven h).2 m ok
  exact Nat.not_le_of_gt (numerical h hi)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le.trans small))

local notation "topIndex" => (2^basicLength - 2)

private theorem endEligible (n : Nat) : eligible n (2^n - 2) := Nat.le_refl _

theorem eligibleTop : eligible basicLength topIndex := endEligible basicLength

theorem finiteLawTop {m : Nat} (small : m ≤ 2^second topIndex)
    (op : Fin m → Fin m → Fin m) (x : Fin m) (ld : LD op)
    (inj : Function.Injective (fun y ↦ op y x)) :
    op (op x (op x (op x (op x x)))) x = x :=
  finiteLaw eligibleTop small op x ld inj

end Power

namespace Direct

abbrev denial : Sentence lang := (translation (.existsE N matrix)).neg

theorem leastSize (h : Hit) {w : Nat} (ok : witnessed matrix w) : 2^q5 h ≤ w := by
  obtain ⟨m,le,fit⟩ := read ok
  exact ((minSeven h).2 _ fit).trans le

theorem existence (h : Hit) {i : Nat} (hi : eligible basicLength i)
    (d : Request ZFCsuperhuge matrix) : second i < proofSize d := by
  apply Nat.lt_of_not_ge
  intro short
  have b := theoremD_range h hi
  obtain ⟨w,lt,hw⟩ := b.2.1 bounded d short
  exact Nat.not_lt_of_ge (Nat.lt_two_pow_self.le.trans (leastSize h hw))
    ((lt.trans b.1).trans_le (Nat.sub_le _ _))

theorem refute (h : Hit) {i : Nat} (lo : 4 ≤ i) (hi : eligible basicLength (i+1))
    (d : HilbertDerivation ZFCsuperhuge [] denial.neg) :
    2^second i * second i < proofSize d := by
  have big := (margin i lo).trans_lt ((existence h hi (eliminate d)).trans_le (cost d))
  omega

theorem consistency (h : Hit) {i : Nat} (lo : 16 ≤ i) (hi : eligible basicLength (i+1))
    (d : HilbertDerivation (Deduction.plus ZFCsuperhuge denial) [] .falsum) :
    second i < proofSize d := by
  apply Nat.lt_of_not_ge
  intro short
  obtain ⟨w,lt,hw⟩ := extractD h lo hi bounded d short
  exact Nat.not_lt_of_ge (Nat.lt_two_pow_self.le.trans (leastSize h hw))
    ((lt.trans (theoremD_range h hi).1).trans_le (Nat.sub_le _ _))

theorem seven (test : ∃ m, Certificate 7 m) :
    (∃ w, witnessed matrix w) ∧
    (∀ d : Request ZFCsuperhuge matrix, second (2^basicLength - 2) < proofSize d) ∧
    (∀ d : HilbertDerivation ZFCsuperhuge [] denial.neg,
      2^second 2047 * second 2047 < proofSize d) ∧
    (∀ d : HilbertDerivation (Deduction.plus ZFCsuperhuge denial) [] .falsum,
      second 2048 < proofSize d) := by
  simp only [certificate_iff] at test
  have h := exists_iff.mp test
  exact ⟨exact_iff.mpr test,existence h eligibleTop,
    refute h (by decide) range,consistency h (by decide) range2049⟩

end Direct
end Period32
