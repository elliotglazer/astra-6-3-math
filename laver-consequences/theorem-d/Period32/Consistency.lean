import Period32.Deduction
import Period32.Hardness

/-! A finite consistency consequence of the witness theorem. -/
namespace Period32
open Deduction Q5Bounds Q5 Q5.Lower Hierarchy TheoremD TheoremD.Comparison
open TheoremE.Charge
open LaverWA0 RawEndpoint WholenessProof YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1IntrinsicQuantified (N)

variable {T : Theory lang} {S M : Nat}

/-- A uniform charge for the deduction theorem and classical elimination. -/
def overhead (S : Nat) := 10 * (S * (128*(S+1)) + 3*S + 10)

private theorem room (lo : 16 ≤ S) :
    S * (128*(S+1)) + 3*S + 10 ≤ 2^S * S := by
  have exp : 128*(S+1)+16 ≤ 2^S := by
    induction lo with
    | refl => decide
    | @step n _ ih => rw [Nat.pow_succ]; omega
  have := Nat.mul_le_mul_right S exp
  rw [Nat.add_mul, Nat.mul_comm (128*(S+1))] at this
  omega

private theorem discharge {p : Sentence lang} (ha : formulaSize p.neg ≤ S)
    (d : HilbertDerivation (plus T p.neg) [] .falsum) (hd : proofSize d ≤ S) :
    ∃ e : HilbertDerivation T [] p, proofSize e ≤ overhead S := by
  obtain ⟨u,hu⟩ := deduct ha d hd
  let v : HilbertDerivation T [] p.neg.neg :=
    .modus_ponens u (.logical_axiom (.negation_intro p.neg))
  refine ⟨eliminate v,(cost v).trans (Nat.mul_le_mul_left 10 ?_)⟩
  have le := hu.trans (Nat.mul_le_mul_right _ hd)
  simp only [v,Closed.empty,proofSize,annotationSize,List.length_nil,formulaSize] at *
  omega

private theorem pure (lo : 16 ≤ S) (b : WitnessBound T M (overhead S))
    (d : HilbertDerivation T [] .falsum) (hd : proofSize d ≤ S) : False := by
  let e : Request T .falsum := .modus_ponens d (.logical_axiom (.falsum_elimination _))
  have eq : formulaSize (translation (.existsE N .falsum)) = 128 := by rfl
  have small : proofSize e ≤ overhead S := by
    unfold overhead
    simp only [e,proofSize,annotationSize,List.length_nil,formulaSize,eq]
    omega
  obtain ⟨_,_,bad⟩ := b .bot e small
  exact bad

/-- A short contradiction from the universal denial of a bounded test
forces a small positive example. No assumption on the size of the test. -/
theorem extract {p : Matrix} (hp : Bounded p) (lo : 16 ≤ S)
    (b : WitnessBound T M (overhead S))
    (d : HilbertDerivation (plus T (translation (.existsE N p)).neg) [] .falsum)
    (hd : proofSize d ≤ S) : ∃ n, n < M ∧ witnessed p n := by
  by_cases small : formulaSize (translation (.existsE N p)).neg ≤ S
  · obtain ⟨e,he⟩ := discharge small d hd
    exact b hp e he
  · obtain ⟨e,he⟩ := erase d (hd.trans_lt (Nat.lt_of_not_ge small))
    exact (pure lo (@b) e (he.le.trans hd)).elim

/-- Uniformly in the index, the small-witness conclusion holds even when
one supplies a contradiction in the extended theory instead of a proof
in the original theory. -/
theorem extractD (h : Hit) {i : Nat} (lo : 16 ≤ i) (hi : eligible basicLength (i+1))
    {p : Matrix} (hp : Bounded p)
    (d : HilbertDerivation (plus ZFCsuperhuge (translation (.existsE N p)).neg) [] .falsum)
    (hd : proofSize d ≤ second i) : ∃ n, n < ceiling tables (q5 h) ∧ witnessed p n := by
  have big : i < second i := (epsilon_gt i).trans (larger le_rfl (by omega))
  have b := theoremD_range h hi
  have paid : overhead (second i) ≤ second (i+1) :=
    (Nat.mul_le_mul_left 10 (room (lo.trans big.le))).trans (margin i (by omega))
  exact extract hp (lo.trans big.le) (WitnessBound.mono (@b.2.1) le_rfl paid) d hd

theorem finiteConsistency (h : Hit) {i : Nat} (lo : 16 ≤ i) (hi : eligible basicLength (i+1))
    (sub : ∀ s, T s → ZFCsuperhuge s) (d : HilbertDerivation (plus T barrier) [] .falsum) :
    second i < proofSize d := by
  apply Nat.lt_of_not_ge
  intro short
  have incl : ∀ s, plus T barrier s → plus ZFCsuperhuge barrier s :=
    fun s a ↦ Or.imp_left (sub s) a
  obtain ⟨n,lt,hw⟩ := extractD h lo hi bounded (extendProof incl d)
    (by rw [proofSize_extend]; exact short)
  have early := lt.trans (theoremD_range h hi).1
  exact Nat.not_lt_of_ge (least h hw) (early.trans_le (Nat.sub_le _ _))

theorem range2049 : eligible basicLength (2048+1) := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_trans (by decide : 12 ≤ 2048) basic_large)
  unfold eligible
  omega

theorem dimensions {i : Nat} (lo : 4 ≤ i) (d : HilbertDerivation T [] .falsum)
    (big : second (i+1) < proofSize d) : second i < height d ∨ second i < width d := by
  by_cases w : width d ≤ second i
  · refine Or.inl (Nat.lt_of_not_ge fun small ↦ ?_)
    have le : proofSize d ≤ 2^second i * second i :=
      ((Nat.le_add_right _ _).trans (tree d _ w)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))
    have gap := margin i lo
    omega
  · exact Or.inr (Nat.lt_of_not_ge w)

theorem contradiction (h : Hit)
    (d : HilbertDerivation (plus ZFCsuperhuge barrier) [] .falsum) :
    second 2048 < proofSize d ∧ (second 2047 < height d ∨ second 2047 < width d) := by
  have big := finiteConsistency h (by decide) range2049 (fun _ a ↦ a) d
  exact ⟨big,dimensions (i:=2047) (by decide) d big⟩

end Period32
