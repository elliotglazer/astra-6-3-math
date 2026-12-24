import TraceWorld
import LTF.TOPJOIN.Track

/-! The common motion on the same quotient is elementary for all ordinary
formulas, including those with parameters. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial LTF.B.HeadCheck
open LTF.TOPJOIN (MapsAt shift Marks)
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop}

theorem map_get (e : List Nat) (i : Nat) :
    get (e.map move) i = move (get e i) ∨ (get e i = 1 ∧ get (e.map move) i = 1) := by
  induction e generalizing i with
  | nil => exact .inr ⟨rfl,rfl⟩
  | cons a e ih =>
    cases i with
    | zero => exact .inl rfl
    | succ i => exact ih i

namespace Scored
variable (d : Scored k V) (m : MapsAt k V)

include d m in
theorem transfer (f : B.Fm) (e : List Nat) : sees V f e ↔ sees V f (e.map move) :=
  m.2 _ _ _ (mapped e) (small d.high _ _) (small d.high _ _)

include d m in
theorem moves (x y : Nat) : d.cls x = d.cls y ↔ d.cls (move x) = d.cls (move y) := by
  have h := (d.truth (.eq 0 1) [x,y]).symm.trans
    ((d.transfer m (.eq 0 1) [x,y]).trans (d.truth _ _))
  exact h

def jump (x : d.World) : d.World :=
  Quotient.lift (fun i ↦ d.cls (move i))
    (fun i j h ↦ (d.moves m i j).mp (d.eq_cls.mpr h)) x

theorem jump_cls (x : Nat) : d.jump m (d.cls x) = d.cls (move x) := rfl

theorem fixed : d.jump m (d.cls 1) = d.cls 1 := by
  rw [d.jump_cls,d.eq_cls,move,numCons]
  apply m.1
  rw [shift,← numCons]
  exact addr d.high _ _ _

theorem onList (e : List Nat) : d.env (e.map move) = d.jump m ∘ d.env e := by
  funext i
  simp only [Function.comp_apply,env,d.jump_cls]
  rcases map_get e i with h|⟨a,b⟩
  · rw [h]
  · rw [a,b]
    exact (d.fixed m).symm

theorem elementary (f : B.Fm) (σ : Nat → d.World) :
    B.Fm.Holds d.mem σ f ↔ B.Fm.Holds d.mem (d.jump m ∘ σ) f := by
  obtain ⟨e,h⟩ := d.realize f σ
  have g := (d.truth f e).symm.trans ((d.transfer m f e).trans (d.truth _ _))
  rw [d.onList m] at g
  exact (B.Fm.holds_congr f h).symm.trans
    (g.trans (B.Fm.holds_congr f (fun i hi ↦ congrArg (d.jump m) (h i hi))))

theorem inj {x y : d.World} (h : d.jump m x = d.jump m y) : x = y := by
  obtain ⟨a,rfl⟩ := d.rep x
  obtain ⟨b,rfl⟩ := d.rep y
  exact (d.moves m a b).mpr h

theorem climbs {D : M} (marks : Marks D k V) :
    d.mem (d.cls (B.cons 2 0)) (d.jump marks.1 (d.cls (B.cons 2 0))) := by
  rw [d.jump_cls,d.mem_cls,move,numCons,numCons,numCons]
  apply marks.2.2.2.2.1.1
  unfold TOPJOIN.shift TOPJOIN.first
  simp only [← numCons]
  exact addr d.high _ _ _

#print axioms elementary
#print axioms climbs
end Scored
end LTF.GROWTH.LocalTrial.Trace
