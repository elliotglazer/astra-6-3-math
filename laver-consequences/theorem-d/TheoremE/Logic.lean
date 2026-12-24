import Q5Bounds.Q5.Lower.MatrixEvalRows
import Q5Bounds.Q5.Lower.Request
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Compile positive existential arithmetic with bounded universals into
Goucher's bounded syntax. One outer witness bounds all existential choices.
Eventual completeness allows different subcomputations to share that witness. -/

namespace TheoremE
open Q5Bounds.Q5.Lower MatrixEval LaverWA0
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig fullModel)
open Item1IntrinsicQuantified (N)

variable {Γ : Type} {B : SortContext sig}

structure Scope (Γ : Type) (B : SortContext sig) where
  env : Γ → Nat → Assignment B
  cap : Arg B
  value : ∀ g w, readArg cap (env g w) = w

def Scope.push (s : Scope Γ B) : Scope (Γ × Nat) (N :: B) where
  env g w := bind (s.env g.1 w) g.2
  cap := shift s.cap
  value _ _ := (shift_value ..).trans (s.value _ _)

structure Num (s : Scope Γ B) (f : Γ → Nat) where
  expr : Arg B
  eval : ∀ g w, readArg expr (s.env g w) = f g

structure Check (s : Scope Γ B) (P : Γ → Prop) where
  form : Formula sig B []
  bounded : RawEndpoint.Bounded form
  sound : ∀ g w, form.satisfies (s.env g w) → P g
  complete : ∀ g, P g → ∃ k, ∀ w ≥ k, form.satisfies (s.env g w)

variable {s : Scope Γ B} {f g : Γ → Nat} {P Q : Γ → Prop}

def Num.up (a : Num s f) : Num s.push (fun z ↦ f z.1) :=
  ⟨shift a.expr, fun _ _ ↦ (shift_value ..).trans (a.eval _ _)⟩

def here (s : Scope Γ B) : Num s.push Prod.snd :=
  ⟨.bvar .here, fun _ _ ↦ rfl⟩

def suc (a : Arg B) : Arg B := .app (σ := sig) .succ (.cons a .nil)

def lit (s : Scope Γ B) : (n : Nat) → Num s (fun _ ↦ n)
  | 0 => ⟨.app (σ := sig) .zero .nil, fun _ _ ↦ rfl⟩
  | n+1 => ⟨suc (lit s n).expr, fun a w ↦ congrArg Nat.succ ((lit s n).eval a w)⟩

def Num.add (a : Num s f) (b : Num s g) : Num s (fun z ↦ f z + g z) :=
  ⟨.app (σ := sig) .add (.cons a.expr (.cons b.expr .nil)),
   fun z w ↦ congrArg₂ Nat.add (a.eval z w) (b.eval z w)⟩

def Num.mul (a : Num s f) (b : Num s g) : Num s (fun z ↦ f z * g z) :=
  ⟨.app (σ := sig) .mul (.cons a.expr (.cons b.expr .nil)),
   fun z w ↦ congrArg₂ Nat.mul (a.eval z w) (b.eval z w)⟩

def Num.eq (a : Num s f) (b : Num s g) : Check s (fun z ↦ f z = g z) := by
  refine ⟨_, .eq a.expr b.expr, ?_, ?_⟩
  · intro z w h
    exact (a.eval z w).symm.trans (Eq.trans h (b.eval z w))
  · intro z h
    exact ⟨0, fun w _ ↦ (a.eval z w).trans (h.trans (b.eval z w).symm)⟩

def Num.lt (a : Num s f) (b : Num s g) : Check s (fun z ↦ f z < g z) := by
  refine ⟨_, .less a.expr b.expr, ?_, ?_⟩
  · intro z w h
    simpa only [a.eval, b.eval] using (less_iff ..).mp h
  · intro z h
    refine ⟨0, fun w _ ↦ (less_iff ..).mpr ?_⟩
    simpa only [a.eval, b.eval]

def Check.and (p : Check s P) (q : Check s Q) : Check s (fun z ↦ P z ∧ Q z) := by
  refine ⟨_, .and p.bounded q.bounded, fun z w h ↦ ⟨p.sound z w h.1, q.sound z w h.2⟩, ?_⟩
  intro z h
  obtain ⟨u,a⟩ := p.complete z h.1
  obtain ⟨v,b⟩ := q.complete z h.2
  exact ⟨max u v, fun w hw ↦ ⟨a w (by omega), b w (by omega)⟩⟩

def Check.or (p : Check s P) (q : Check s Q) : Check s (fun z ↦ P z ∨ Q z) := by
  refine ⟨_, .or p.bounded q.bounded, fun z w h ↦ Or.imp (p.sound z w) (q.sound z w) h, ?_⟩
  intro z h
  rcases h with h | h
  · obtain ⟨k,hk⟩ := p.complete z h
    exact ⟨k, fun w hw ↦ Or.inl (hk w hw)⟩
  · obtain ⟨k,hk⟩ := q.complete z h
    exact ⟨k, fun w hw ↦ Or.inr (hk w hw)⟩

def Check.rest (p : Check s P) (h : ∀ z, P z ↔ Q z) : Check s Q :=
  ⟨p.form, p.bounded, fun z w hw ↦ (h z).mp (p.sound z w hw),
    fun z hz ↦ p.complete z ((h z).mpr hz)⟩

variable {R : Γ × Nat → Prop}

def someVal (p : Check s.push R) : Check s (fun z ↦ ∃ i, R (z,i)) := by
  refine ⟨_, .exLt (suc s.cap) p.bounded, ?_, ?_⟩
  · intro z w h
    obtain ⟨x,_,hx⟩ := h
    exact ⟨x, p.sound (z,x) w hx⟩
  · rintro z ⟨x,hx⟩
    obtain ⟨k,hk⟩ := p.complete (z,x) hx
    refine ⟨max k x, fun w hw ↦ ⟨x,(limit_iff ..).mpr ?_,hk w (by omega)⟩⟩
    change x < readArg s.cap (s.env z w) + 1
    rw [s.value]
    omega

theorem common {V : Nat → Nat → Prop} (n : Nat)
    (h : ∀ i < n, ∃ k, ∀ w ≥ k, V i w) :
    ∃ k, ∀ w ≥ k, ∀ i < n, V i w := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ h ↦ False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨u,a⟩ := ih fun i hi ↦ h i (by omega)
    obtain ⟨v,b⟩ := h n (by omega)
    refine ⟨max u v, ?_⟩
    intro w hw i hi
    by_cases eq : i = n
    · exact eq.symm ▸ b w (by omega)
    · exact a w (by omega) i (by omega)

def allBelow (a : Num s f) (p : Check s.push R) :
    Check s (fun z ↦ ∀ i < f z, R (z,i)) := by
  refine ⟨_, .allLt a.expr p.bounded, ?_, ?_⟩
  · intro z w h i hi
    apply p.sound (z,i) w
    apply h i
    exact (limit_iff ..).mpr (by rw [a.eval]; exact hi)
  · intro z h
    obtain ⟨k,hk⟩ := common (V := fun i w ↦ p.form.satisfies (s.push.env (z,i) w))
      (f z) (fun i hi ↦ p.complete (z,i) (h i hi))
    refine ⟨k, fun w hw i hi ↦ hk w hw i ?_⟩
    simpa only [a.eval] using (limit_iff ..).mp hi

end TheoremE
