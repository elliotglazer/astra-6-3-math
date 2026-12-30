import TraceSegments
import LTF.DESCENT.TrialPrograms
import LTF.TOP3.WireRoom
import LTF.B.Compute
import LTF.TOP2.LanguageSeparation

/-! Standard instances of both schemes are paid at standard addresses.
We use Hu's numerical compiler correctness to verify the source programs. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial LTF.B.HeadCheck
open LTF.B (Fm ZAx Valid)
open LTF.B.Raw.ZACode
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop}

theorem checked {a : B.Raw.A} {q z : Nat} (h : a.run (B.cons z q) = 1) :
    program a (num q : M) (num z) := by
  unfold program
  rw [← numCons]
  exact (satGraph Fin.elim0 a (.num (B.cons z q)) (.num 1)).mp
    (sound (a.ground h) Fin.elim0)

theorem fixedCheck (z : ZAx) :
    program (B.Raw.ZACode.fixed z) (num z.form.code : M) (num z.code) :=
  checked ((fixed_iff ..).mpr ⟨rfl,rfl⟩)

def Required (z : ZAx) : Prop :=
  match z with
  | .empty | .pair | .union | .infinity | .sep _ | .repl _ => True
  | _ => False

theorem fires (z : ZAx) (ok : Required z) : Source (num z.form.code : M) (num z.code) := by
  cases z with
  | empty => exact .inl (fixedCheck .empty)
  | pair => exact .inr (.inl (fixedCheck .pair))
  | union => exact .inr (.inr (.inr (.inl (fixedCheck .union))))
  | infinity => exact .inr (.inr (.inl (fixedCheck .infinity)))
  | sep f => exact .inr (.inr (.inr (.inr (.inl (checked ((sep_iff ..).mpr ⟨f,rfl,rfl⟩))))))
  | repl f => exact .inr (.inr (.inr (.inr (.inr (checked ((repl_iff ..).mpr ⟨f,rfl,rfl⟩))))))
  | _ => exact False.elim ok

def RootTests (k : M) (V : M → Prop) :=
  ∀ q z e, Source q z → lt (TOP3.Wire.price q (one 7 z)) k → lt (pair q e) k → V (pair q e)

theorem Scored.axioms (d : Scored k V) (r : RootTests k V) (z : ZAx) (ok : Required z) :
    Valid d.mem z.form := by
  apply d.valid
  intro e
  apply r _ _ _ (fires z ok) _ (small d.high _ _)
  unfold TOP3.Wire.price TOP3.Wire.amount one S
  simp only [← numCons,← num_pow,← num_mul,← num_add]
  exact d.high _

open LTF.B.ZFHelpers
variable {X : Type} {R : X → X → Prop}

def Presented (R : X → X → Prop) (P : X → Prop) :=
  ∃ (f : Fm) (σ : Nat → X), ∀ x, P x ↔ Fm.Holds R (Fm.setAt σ 0 x) f

theorem slices (sep : ∀ f, Valid R (ZAx.sep f).form)
    {P : X → Prop} (p : Presented R P) : G.Slice R P := by
  obtain ⟨f,σ,h⟩ := p
  intro a
  obtain ⟨b,hb⟩ := TOP2.separate (sep f) σ a
  exact ⟨b,fun x ↦ (hb x).trans (and_congr Iff.rfl (h x).symm)⟩

#print axioms Scored.axioms
#print axioms slices
end LTF.GROWTH.LocalTrial.Trace
