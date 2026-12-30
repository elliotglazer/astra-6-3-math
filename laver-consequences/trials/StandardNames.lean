import Uniform
import LTF.H6.Assignment
import LTF.B.Sound

/-! Finite external assignments of standard names in an arbitrary PA model.
The updates must agree at every model index, even above the standard cut. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.H6.Diagonal LTF.H6.Assignment
open LTF.B.HeadCheck (numCons)
variable {M : Type} [Ops M] [IsPA M]

def code : List Nat → Nat
  | [] => 0
  | a :: e => B.cons a (code e)

def get : List Nat → Nat → Nat
  | [], _ => 1
  | a :: _, 0 => a
  | _ :: e, i+1 => get e i

def write (x : Nat) : List Nat → Nat → List Nat
  | [], 0 => [x]
  | _ :: e, 0 => x :: e
  | [], i+1 => 1 :: write x [] i
  | a :: e, i+1 => a :: write x e i

theorem read (e : List Nat) (i : Nat) :
    Lookup (num (code e) : M) (num i) (num (get e i)) := by
  induction e generalizing i with
  | nil => exact nilValue _
  | cons a e ih =>
    rw [code,numCons]
    cases i with
    | zero => exact LTF.H6.Assignment.first _ _
    | succ i =>
      rw [numeral,LTF.H6.Assignment.tail]
      exact ih i

theorem extend {v u i x a : M} (h : Change v i x u) :
    Change (pair a v) (S i) x (pair a u) := by
  refine ⟨(LTF.H6.Assignment.tail ..).mpr h.1,?_⟩
  intro j ne y hy
  rcases zero_or_succ j with rfl|⟨j,rfl⟩
  · rw [unique hy (LTF.H6.Assignment.first _ _)]
    exact LTF.H6.Assignment.first _ _
  rw [LTF.H6.Assignment.tail] at hy ⊢
  exact h.2 j (fun e ↦ ne (congrArg S e)) y hy

theorem overwrite {v a x : M} :
    Change (pair a v) (num 0) x (pair x v) := by
  refine ⟨LTF.H6.Assignment.first _ _,?_⟩
  intro j ne y hy
  rcases zero_or_succ j with z|⟨j,rfl⟩
  · exact (ne z).elim
  rwa [LTF.H6.Assignment.tail,← LTF.H6.Assignment.tail a]

theorem update (e : List Nat) (i x : Nat) :
    Change (num (code e) : M) (num i) (num x) (num (code (write x e i))) := by
  induction i generalizing e with
  | zero =>
    cases e with
    | nil =>
      rw [write,code,code,numCons]
      refine ⟨LTF.H6.Assignment.first _ _,?_⟩
      intro j ne y hy
      rcases zero_or_succ j with z|⟨j,rfl⟩
      · exact (ne z).elim
      rw [LTF.H6.Assignment.tail,unique hy (nilValue _)]
      exact nilValue _
    | cons a e =>
      rw [write,code,code,numCons,numCons]
      exact overwrite
  | succ i ih =>
    rw [numeral]
    cases e with
    | cons a e =>
      rw [write,code,code,numCons,numCons]
      exact extend (ih e)
    | nil =>
      rw [write,code,code,numCons]
      have f := extend (a := (num 1 : M)) (ih [])
      refine ⟨f.1,fun j ne y hy ↦ f.2 j ne y ?_⟩
      rw [unique hy (nilValue _)]
      rcases zero_or_succ j with rfl|⟨j,rfl⟩
      · exact LTF.H6.Assignment.first _ _
      rw [LTF.H6.Assignment.tail]
      exact nilValue _

theorem get_write (e : List Nat) (i x j : Nat) :
    get (write x e i) j = if j = i then x else get e j := by
  induction i generalizing e j with
  | zero => cases e <;> cases j <;> simp [write,get]
  | succ i ih => cases e <;> cases j <;> simp [write,get,ih]

def move (x : Nat) := B.cons 1 x

theorem mapped (e : List Nat) (j y : M) (h : Lookup (num (code e)) j y) :
    Lookup (num (code (e.map move))) j (pair (num 1) y) ∨
      (y = num 1 ∧ Lookup (num (code (e.map move))) j (num 1)) := by
  induction e generalizing j with
  | nil => exact .inr ⟨unique h (nilValue _),nilValue _⟩
  | cons a e ih =>
    rw [code,numCons] at h
    rw [List.map_cons,code,numCons]
    rcases zero_or_succ j with rfl|⟨j,rfl⟩
    · rw [unique h (LTF.H6.Assignment.first _ _),move,numCons]
      exact .inl (LTF.H6.Assignment.first _ _)
    rw [LTF.H6.Assignment.tail] at h
    rw [LTF.H6.Assignment.tail,LTF.H6.Assignment.tail]
    exact ih j h

#print axioms update
#print axioms mapped
end LTF.GROWTH.LocalTrial.Trace
