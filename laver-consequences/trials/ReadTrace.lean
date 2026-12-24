import StandardNames
import LTF.DESCENT.TrialAtoms

/-! Read an external structure from one internally finite scored diagram.
Only the labels of ordinary natural numbers are used. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial
open LTF.B.HeadCheck (numCons)
open LTF.H6.Diagonal (atom)
open LTF.LA2.Checker (quant arrow opposite)
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop}

structure Scored (k : M) (V : M → Prop) : Prop where
  high : Infinite k
  diagram : Diagram k V

def sees (V : M → Prop) (f : B.Fm) (e : List Nat) :=
  V (pair (num f.code) (num (code e)))

theorem addr (h : Infinite k) (tag i j : Nat) :
    lt (address tag (num i) (num j)) k := by
  unfold address atom
  simp only [← numCons]
  exact h _

theorem small (h : Infinite k) (q e : Nat) :
    lt (pair (num q) (num e)) k := by
  rw [← numCons]
  exact h _

theorem pairCode (a i j : Nat) :
    (num (B.node a [i,j]) : M) = atom a (num i) (num j) := by
  simp only [B.node,B.encList,id_eq,numCons]
  rfl

theorem negCode (f : B.Fm) :
    (num (B.Fm.neg f).code : M) = opposite (num f.code) := by
  simp only [B.Fm.code,B.node,B.encList,id_eq,numCons]
  rfl

namespace Scored
variable (d : Scored k V)
include d

theorem equiv : Equivalence (fun i j : Nat ↦ E V (num i) (num j)) := by
  obtain ⟨_,_,_,ref,swap,trans,_⟩ := d.diagram
  exact ⟨fun i ↦ ref _ (addr d.high 0 i i),
    fun {i j} ↦ swap _ _ (addr d.high 0 i j) (addr d.high 0 j i),
    fun {i j l} ↦ trans _ _ _ (addr d.high 0 i j) (addr d.high 0 j l) (addr d.high 0 i l)⟩

theorem congr {i j a b : Nat} (hi : E V (num i) (num a)) (hj : E V (num j) (num b)) :
    R V (num i) (num j) ↔ R V (num a) (num b) := by
  obtain ⟨_,_,_,_,_,_,left,right⟩ := d.diagram
  have f (i j z : Nat) := left _ _ _ (addr d.high 0 i j) (addr d.high 1 i z) (addr d.high 1 j z)
  have g (i j z : Nat) := right _ _ _ (addr d.high 0 i j) (addr d.high 1 z i) (addr d.high 1 z j)
  exact ⟨fun h ↦ g j b a hj (f i a j hi h),
    fun h ↦ f a i j (d.equiv.symm hi) (g b j a (d.equiv.symm hj) h)⟩

theorem obs (a i j : Nat) (e : List Nat) (test : Observed a k V) :
    V (pair (num (B.node a [i,j])) (num (code e))) ↔
      V (address a (num (get e i)) (num (get e j))) := by
  have lo := small d.high (B.node a [i,j]) (code e)
  rw [pairCode] at lo ⊢
  exact test _ _ _ _ _ (read e i) (read e j) lo (addr d.high _ _ _)

theorem flip (f : B.Fm) (e : List Nat) : sees V (.neg f) e ↔ ¬ sees V f e := by
  have lo := small d.high (B.Fm.neg f).code (code e)
  unfold sees
  rw [negCode] at lo ⊢
  exact d.diagram.1.1 _ _ lo (small d.high _ _)

theorem imp (f g : B.Fm) (e : List Nat) :
    sees V (.imp f g) e ↔ (sees V f e → sees V g e) := by
  have lo := small d.high (B.Fm.imp f g).code (code e)
  unfold sees
  rw [B.Fm.code,pairCode] at lo ⊢
  exact d.diagram.1.2.1 (num f.code) (num g.code) _ lo (small d.high _ _) (small d.high _ _)

theorem all (f : B.Fm) (e : List Nat) (i : Nat) :
    sees V (.all i f) e ↔ ∀ x, sees V f (write x e i) := by
  let a := B.cons (B.Fm.all i f).code (code e)
  let freshName := B.cons 0 (a+1)
  have fr : fresh (pair (quant (num i) (num f.code)) (num (code e))) = (num freshName : M) := by
    unfold fresh freshName a
    rw [numCons,numeral,numCons,B.Fm.code,pairCode]
    rfl
  have lo := small d.high (B.Fm.all i f).code (code e)
  unfold sees
  rw [B.Fm.code,pairCode] at lo ⊢
  constructor
  · intro yes x
    exact d.diagram.1.2.2.1 (num i) (num f.code) _ _ _ lo (small d.high _ _) (update e i x) yes
  intro yes
  apply Classical.byContradiction
  intro miss
  have h := d.diagram.1.2.2.2 (num i) (num f.code) _ _ lo
    (small d.high f.code (code (write freshName e i)))
  rw [fr] at h
  exact h (update e i freshName) miss (yes freshName)

#print axioms equiv
#print axioms all
end Scored
end LTF.GROWTH.LocalTrial.Trace
