import Free
import LTF.A.ArithmeticNum

/-! Łoś's theorem for the arithmetic syntax used in B. Hu's formalization. -/
namespace TrialLimit.Ultra
open LTF.A.Model
open Laver.Arith (Term Form)
variable (U : Ultra) {P Q : Event} {p q : Prop}

theorem always (h : ∀ i, P i) : U.big P := U.laws.tails _ ⟨0,fun i _ ↦ h i⟩

theorem congruence (h : U.big (fun i ↦ P i ↔ Q i)) : U.big P ↔ U.big Q :=
  ⟨fun e ↦ U.laws.up (U.laws.both h e) (fun _ k ↦ k.1.mp k.2),
   fun e ↦ U.laws.up (U.laws.both h e) (fun _ k ↦ k.1.mpr k.2)⟩

theorem conj (a : p ↔ U.big P) (b : q ↔ U.big Q) :
    p ∧ q ↔ U.big (fun i ↦ P i ∧ Q i) :=
  ⟨fun h ↦ U.laws.both (a.mp h.1) (b.mp h.2),fun h ↦
    ⟨a.mpr (U.laws.up h fun _ e ↦ e.1),b.mpr (U.laws.up h fun _ e ↦ e.2)⟩⟩

theorem neg (a : p ↔ U.big P) : ¬ p ↔ U.big (fun i ↦ ¬ P i) :=
  ⟨fun h ↦ U.decide P (fun k ↦ h (a.mpr k)),fun h v ↦
    U.laws.proper (U.laws.up (U.laws.both h (a.mp v)) fun _ e ↦ e.1 e.2)⟩

theorem imp (a : p ↔ U.big P) (b : q ↔ U.big Q) :
    (p → q) ↔ U.big (fun i ↦ P i → Q i) := by
  constructor
  · intro g
    by_cases e : p
    · exact U.laws.up (b.mp (g e)) fun _ v _ ↦ v
    · exact U.laws.up ((U.neg a).mp e) fun _ v h ↦ (v h).elim
  · exact fun h v ↦ b.mpr (U.laws.up (U.laws.both h (a.mp v)) fun _ e ↦ e.1 e.2)

theorem disj (a : p ↔ U.big P) (b : q ↔ U.big Q) :
    p ∨ q ↔ U.big (fun i ↦ P i ∨ Q i) := by
  constructor
  · rintro (h|h)
    · exact U.laws.up (a.mp h) fun _ v ↦ .inl v
    · exact U.laws.up (b.mp h) fun _ v ↦ .inr v
  · intro h
    by_cases e : p
    · exact .inl e
    exact .inr (b.mpr (U.laws.up (U.laws.both h ((U.neg a).mp e))
      fun _ v ↦ v.1.resolve_left v.2))

variable {A : Nat → Type} {n : Nat}

def same (A : Nat → Type) : Setoid (∀ i, A i) where
  r x y := U.big (fun i ↦ x i = y i)
  iseqv := ⟨fun _ ↦ U.always (fun _ ↦ rfl),
    fun h ↦ U.laws.up h fun _ e ↦ e.symm,
    fun h k ↦ U.laws.up (U.laws.both h k) fun _ e ↦ e.1.trans e.2⟩

def Domain (A : Nat → Type) := Quotient (U.same A)
def cls (a : ∀ i, A i) : U.Domain A := Quotient.mk _ a

theorem eqv (x y : ∀ i, A i) :
    U.cls x = U.cls y ↔ U.big (fun i ↦ x i = y i) :=
  ⟨Quotient.exact,fun h ↦ @Quotient.sound _ (U.same A) x y h⟩

theorem onto (x : U.Domain A) : ∃ a, U.cls a = x := Quotient.exists_rep x

def op (f : ∀ i, A i → A i → A i) (x y : U.Domain A) : U.Domain A :=
  Quotient.liftOn₂ x y (fun a b ↦ U.cls fun i ↦ f i (a i) (b i)) (by
    intro a b c d ac bd
    apply (U.eqv _ _).mpr
    exact U.laws.up (U.laws.both ac bd) fun i e ↦ congr (congrArg (f i) e.1) e.2)

def rel (f : ∀ i, A i → A i → Prop) (x y : U.Domain A) : Prop :=
  Quotient.liftOn₂ x y (fun a b ↦ U.big fun i ↦ f i (a i) (b i)) (by
    intro a b c d ac bd
    apply propext
    apply U.congruence
    exact U.laws.up (U.laws.both ac bd) fun i e ↦ Iff.of_eq (congr (congrArg (f i) e.1) e.2))

variable [∀ i, Ops (A i)]

instance ops : Ops (U.Domain A) where
  num n := U.cls fun i ↦ (num n : A i)
  add := U.op fun _ ↦ add
  mul := U.op fun _ ↦ mul
  pow := U.op fun _ ↦ pow
  lt := U.rel fun _ ↦ lt

theorem ex {F : U.Domain A → Prop} {G : ∀ i, A i → Prop}
    (h : ∀ a : ∀ i, A i, F (U.cls a) ↔ U.big (fun i ↦ G i (a i))) :
    (∃ x, F x) ↔ U.big (fun i ↦ ∃ x, G i x) := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨a,rfl⟩ := U.onto x
    exact U.laws.up ((h a).mp e) fun _ g ↦ ⟨_,g⟩
  · classical
    intro e
    let a (i : Nat) : A i := if z : ∃ x, G i x then z.choose else num 0
    refine ⟨_,(h a).mpr (U.laws.up e ?_)⟩
    intro i z
    simpa only [a,dite_eq_left z] using z.choose_spec

theorem all {F : U.Domain A → Prop} {G : ∀ i, A i → Prop}
    (h : ∀ a : ∀ i, A i, F (U.cls a) ↔ U.big (fun i ↦ G i (a i))) :
    (∀ x, F x) ↔ U.big (fun i ↦ ∀ x, G i x) := by
  simpa using U.neg (U.ex (F := fun x ↦ ¬ F x) (G := fun i x ↦ ¬ G i x)
    (fun a ↦ U.neg (h a)))

def env (ρ : ∀ i, Fin n → A i) (j : Fin n) := U.cls (fun i ↦ ρ i j)

omit [∀ i, Ops (A i)] in
theorem env_ext (ρ : ∀ i, Fin n → A i) (x : ∀ i, A i) :
    ext (U.cls x) (U.env ρ) = U.env (fun i ↦ ext (x i) (ρ i)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem value (ρ : ∀ i, Fin n → A i) (t : Term n) :
    val (U.env ρ) t = U.cls (fun i ↦ val (ρ i) t) := by
  induction t with
  | var | num => rfl
  | add a b h k | mul a b h k | pow a b h k => rw [val,h,k]; rfl

theorem los (ρ : ∀ i, Fin n → A i) (p : Form n) :
    sat (U.env ρ) p ↔ U.big (fun i ↦ sat (ρ i) p) := by
  induction p with
  | eq a b =>
    rw [sat,U.value,U.value]
    exact U.eqv _ _
  | lt a b => rw [sat,U.value,U.value]; rfl
  | neg _ ih => exact U.neg (ih ρ)
  | imp _ _ ih jh => exact U.imp (ih ρ) (jh ρ)
  | all _ ih =>
    simp only [sat]
    apply U.all
    intro a
    rw [U.env_ext]
    exact ih _

instance pa [∀ i, IsPA (A i)] : IsPA (U.Domain A) where
  ax := by
    intro n p h ρ
    let r (i : Nat) (j : Fin n) : A i := (U.onto (ρ j)).choose i
    have e : ρ = U.env r := funext fun j ↦ (U.onto (ρ j)).choose_spec.symm
    rw [e,U.los]
    exact U.always fun _ ↦ IsPA.ax h _

#print axioms los
#print axioms pa
end TrialLimit.Ultra
