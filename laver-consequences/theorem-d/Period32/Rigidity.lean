import Period32.Iterations

/-! Which cardinalities support a test? What can a smallest one look like? -/
namespace Period32.Power
open Q5Bounds LDTerm

variable {m k : Nat} {op : Fin m → Fin m → Fin m} {x : Fin m}

namespace Padding

/-- Add a two-sided absorbing element. The old generator stays in the old part. -/
def add (op : Fin m → Fin m → Fin m) (i j : Fin (m+1)) : Fin (m+1) :=
  Fin.cases 0 (fun a ↦ Fin.cases 0 (fun b ↦ (op a b).succ) j) i

theorem dist (ld : LD op) : LD (add op) := by
  intro i j l
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases l using Fin.cases <;>
    simp only [add,Fin.cases_zero,Fin.cases_succ]
  exact congrArg Fin.succ (ld ..)

theorem inj (hi : Function.Injective (fun i ↦ op i x)) :
    Function.Injective (fun i ↦ add op i x.succ) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [add,Fin.cases_zero,Fin.cases_succ] at eq
  · rfl
  · exact (Fin.succ_ne_zero _ eq.symm).elim
  · exact (Fin.succ_ne_zero _ eq).elim
  · exact congrArg Fin.succ (hi (Fin.succ_injective m eq))

theorem eval (a : LDTerm) : a.eval (add op) x.succ = (a.eval op x).succ := by
  induction a with
  | gen => rfl
  | app a b ha hb =>
    rw [LDTerm.eval,ha,hb]
    simp only [LDTerm.eval,add,Fin.cases_succ]

theorem next (h : Fits k m) : Fits k (m+1) := by
  obtain ⟨f,z,ld,hi,test⟩ := h
  refine ⟨add f,z.succ,dist ld,inj hi,?_⟩
  intro a b fit eq
  rw [eval,eval] at eq
  exact test a b fit (Fin.succ_injective m eq)

end Padding

theorem Fits.enlarge {s : Nat} (h : Fits k m) (le : m ≤ s) : Fits k s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Padding.next ih

theorem sizes {n : Nat} (le : n ≤ 10) :
    Fits (n+3) m ↔ ∃ d, Chain n d ∧ 2^d ≤ m := by
  refine ⟨chainOfTest,?_⟩
  rintro ⟨d,p,lo⟩
  exact (p.minimum le).1.enlarge lo

/-- A minimum test at any length consists of one cycle. An isomorphism
from the canonical table exists and carries 1 to the distinguished point. -/
theorem rigid (min : Minimum k m) (ld : LD op)
    (hi : Function.Injective (fun y ↦ op y x)) (test : Tests op x k) :
    ∃ d, m = 2^d ∧ ∃ e : Fin (2^d) ≃ Fin m, e ((tables d).numeral 1) = x ∧
      ∀ a b, e ((tables d).op a b) = op (e a) (e b) := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make (returns hi)
  obtain ⟨t,act⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  let f : Fin (2^d) → Fin m := fun i ↦ c i.val
  have inj : Function.Injective f := fun i j eq ↦ Fin.ext (cyc.inj _ _ i.isLt j.isLt eq)
  have le := min.2 _ (standardFits ((cycleTests ld cyc).mp test))
  have ge : 2^d ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have eq := Nat.le_antisymm le ge
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin,Fintype.card_fin,eq]⟩
  refine ⟨d,eq,Equiv.ofBijective f bij,cyc.reduce 1,?_⟩
  intro a b
  have e := act a.val b.val
  rw [t.mul_unique (tables d),FiniteTable.mul,FiniteTable.numeral_val,FiniteTable.numeral_val] at e
  exact e

end Period32.Power
