import TheoremE.Machine
import Q5Bounds.Q5.Lower.Cantor

/-! A logical relation between the evaluator and the finite types of q5_bounds.
The proof works uniformly in the tower height. -/

namespace TheoremE.Machine
open Q5Bounds.Q5.Lower.Hierarchy

def Real : (i : Nat) → Nat → Obj i → Prop
  | 0, code, x => code = x
  | i+1, code, f => ∀ a x, Real i a x →
      ∃ b, Real i b (f x) ∧ ∀ k, Run (call code a k) (ret b k)

variable {i a f e : Nat} {F : Obj (i+1)} {x : Obj i}

theorem repeatReal (hf : Real (i+1) f F) (hx : Real i a x) (n : Nat) :
    ∃ b, Real i b ((F : Obj i → Obj i)^[n] x) ∧ ∀ k, Run (times f n a k) (ret b k) := by
  induction n generalizing a x with
  | zero => exact ⟨a,hx,fun k ↦ single (.done ..)⟩
  | succ n ih =>
    obtain ⟨y,hy,run⟩ := hf _ _ hx
    obtain ⟨z,hz,tail⟩ := ih hy
    exact ⟨z,hz,fun k ↦ chain (single (.more ..)) (chain (run (repeatAt f n k))
      (chain (single (.count ..)) (tail k)))⟩

def Family (i e : Nat) (H : Nat → Obj (i+1)) :=
  ∀ n a x, Real i a x → ∃ b, Real i b (H n x) ∧ ∀ k, Run (select e n a k) (ret b k)

theorem diagReal {H : Nat → Obj (i+1)} (h : Family i e H) :
    Real (i+1) (diagonal i e) (diag i H) := by
  induction i generalizing e with
  | zero =>
    intro a x hx
    change a = x at hx
    subst a
    obtain ⟨b,hb,run⟩ := h x x x rfl
    exact ⟨b,hb,fun k ↦ chain (single (.base ..)) (run k)⟩
  | succ i ih =>
    intro a x hx
    have fam : Family i (feed e a) (fun n ↦ H n x) := by
      intro n d y hy
      obtain ⟨g,hg,run⟩ := h n _ _ hx
      obtain ⟨z,hz,step⟩ := hg d y hy
      exact ⟨z,hz,fun k ↦ chain (single (.feedArg ..)) (chain (run (applyTo d k))
        (chain (single (.resume ..)) (step k)))⟩
    exact ⟨_,ih fam,fun k ↦ single (.arg ..)⟩

theorem stepReal (i : Nat) : Real (i+2) (op i) (step i) := by
  intro f F hf
  have fam : Family i (power f) (fun n ↦ (F : Obj i → Obj i)^[n+1]) := by
    intro n a x hx
    obtain ⟨b,hb,run⟩ := repeatReal hf hx (n+1)
    exact ⟨b,hb,fun k ↦ chain (single (.pow ..)) (run k)⟩
  exact ⟨_,diagReal fam,fun k ↦ single (.openOp ..)⟩

theorem succReal : Real 1 0 Nat.succ := by
  intro a x h
  change a = x at h
  subst a
  exact ⟨Nat.succ x,rfl,fun k ↦ single (.inc ..)⟩

def stack (n : Nat) : Nat → Nat
  | 0 => applyTo 0 (applyTo n 0)
  | i+1 => applyTo (op i) (stack n i)

theorem cascadeReal {G : Obj (i+2)} (h : Real (i+2) f G) (n : Nat) :
    Run (ret f (stack n i)) (ret (cascade i G n) 0) := by
  induction i generalizing f with
  | zero =>
    obtain ⟨g,hg,run⟩ := h _ _ succReal
    obtain ⟨z,hz,last⟩ := hg n n rfl
    change z = cascade 0 G n at hz
    subst z
    exact chain (single (.resume ..)) (chain (run _) (chain (single (.resume ..)) (last 0)))
  | succ i ih =>
    obtain ⟨g,hg,run⟩ := h _ _ (stepReal i)
    exact chain (single (.resume ..)) (chain (run _) (ih hg))

theorem epsilonRun (n : Nat) : Run (ret (op n) (stack n n)) (ret (fastEpsilon n) 0) := by
  rw [← level_eq]
  exact cascadeReal (stepReal n) n

end TheoremE.Machine
