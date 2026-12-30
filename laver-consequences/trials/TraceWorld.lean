import ReadTrace

/-! Ordinary first-order semantics on the quotient of standard names.
No definability of the external truth predicate is assumed. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop}

def takeNames (σ : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => σ 0 :: takeNames (fun i ↦ σ (i+1)) n

theorem take_get (σ : Nat → Nat) (n i : Nat) (h : i < n) :
    get (takeNames σ n) i = σ i := by
  induction n generalizing σ i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (Nat.lt_of_succ_lt_succ h)

namespace Scored
variable (d : Scored k V)

def eqv : Setoid Nat := ⟨fun x y ↦ E V (num x) (num y),d.equiv⟩
def World := Quotient d.eqv
def cls (i : Nat) : d.World := Quotient.mk d.eqv i
def mem (x y : d.World) : Prop :=
  Quotient.lift₂ (fun i j ↦ R V (num i) (num j))
    (fun _ _ _ _ h g ↦ propext (d.congr h g)) x y

theorem rep (x : d.World) : ∃ i, d.cls i = x := Quotient.exists_rep x

theorem eq_cls {i j : Nat} : d.cls i = d.cls j ↔ E V (num i) (num j) :=
  ⟨Quotient.exact,fun h ↦ @Quotient.sound _ d.eqv i j h⟩

theorem mem_cls (i j : Nat) : d.mem (d.cls i) (d.cls j) ↔ R V (num i) (num j) := Iff.rfl

def env (e : List Nat) (i : Nat) := d.cls (get e i)

theorem env_write (e : List Nat) (i x : Nat) :
    d.env (write x e i) = B.Fm.setAt (d.env e) i (d.cls x) := by
  funext j
  simp only [env,get_write,B.Fm.setAt]
  split <;> rfl

include d in
theorem truth (f : B.Fm) (e : List Nat) :
    sees V f e ↔ B.Fm.Holds d.mem (d.env e) f := by
  induction f generalizing e with
  | eq i j =>
    exact (d.obs 0 i j e d.diagram.2.1).trans d.eq_cls.symm
  | mem i j => exact d.obs 1 i j e d.diagram.2.2.1
  | neg f ih => exact (d.flip f e).trans (not_congr (ih _))
  | imp f g ih jh => exact (d.imp f g e).trans (imp_congr (ih _) (jh _))
  | all i f ih =>
    rw [d.all,B.Fm.Holds]
    constructor
    · intro ok x
      obtain ⟨j,rfl⟩ := d.rep x
      rw [← d.env_write]
      exact (ih _).mp (ok _)
    intro ok j
    rw [ih,d.env_write]
    exact ok _

theorem realize (f : B.Fm) (σ : Nat → d.World) :
    ∃ e, ∀ i, f.free i = true → d.env e i = σ i := by
  let names := fun i ↦ (d.rep (σ i)).choose
  refine ⟨takeNames names (f.bound id),?_⟩
  intro i hi
  unfold env
  rw [take_get names _ i (B.Fm.lt_bound id hi)]
  exact (d.rep _).choose_spec

theorem valid (f : B.Fm) (ok : ∀ e, sees V f e) : B.Valid d.mem f := by
  intro σ
  obtain ⟨e,h⟩ := d.realize f σ
  exact (B.Fm.holds_congr f h).mp ((d.truth f e).mp (ok e))

#print axioms truth
#print axioms valid
end Scored
end LTF.GROWTH.LocalTrial.Trace
