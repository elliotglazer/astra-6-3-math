import TheoremE.Logic

/-! Bounded verification of any finite chain in a representable binary relation.
The two parameters of Gödel's beta function are existentially quantified separately. -/

namespace TheoremE
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)

abbrev Relation := Nat → Nat → Prop

inductive Loop (R : Relation) : Nat → Nat → Nat → Prop
  | nil (x : Nat) : Loop R 0 x x
  | step {n x y z} : R x y → Loop R n y z → Loop R (n+1) x z

variable {R : Relation} {n x y : Nat}

theorem Loop.trace (run : Loop R n x y) :
    ∃ f : Nat → Nat, f 0 = x ∧ f n = y ∧ ∀ i < n, R (f i) (f (i+1)) := by
  induction run with
  | nil x => exact ⟨fun _ ↦ x,rfl,rfl,fun _ h ↦ False.elim (by omega)⟩
  | @step n x y z h _ ih =>
    obtain ⟨f,hf,hz,steps⟩ := ih
    refine ⟨fun i ↦ match i with | 0 => x | j+1 => f j,rfl,hz,?_⟩
    rintro (_ | i) hi
    · exact (show R x (f 0) by rwa [hf])
    · exact steps i (by omega)

theorem loopOf (f : Nat → Nat) (n : Nat) (steps : ∀ i < n, R (f i) (f (i+1))) :
    Loop R n (f 0) (f n) := by
  induction n generalizing f with
  | zero => exact .nil _
  | succ n ih =>
    exact .step (steps 0 (by omega)) (ih (fun i ↦ f (i+1)) (fun i hi ↦ steps (i+1) (by omega)))

def digit (a b i : Nat) := a % ((i+1)*b+1)

theorem digit_eq {a b i x : Nat} :
    digit a b i = x ↔ ∃ q, x < (i+1)*b+1 ∧ x + ((i+1)*b+1)*q = a := by
  unfold digit
  constructor
  · rintro rfl
    exact ⟨_,Nat.mod_lt _ (by omega),Nat.mod_add_div ..⟩
  · rintro ⟨q,h,rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem loop_iff :
    Loop R n x y ↔ ∃ a b, digit a b 0 = x ∧ digit a b n = y ∧
      ∀ i < n, ∃ u v, digit a b i = u ∧ digit a b (i+1) = v ∧ R u v := by
  constructor
  · intro h
    obtain ⟨f,hx,hy,steps⟩ := h.trace
    let l := List.ofFn (fun i : Fin (n+1) ↦ f i)
    let code := Nat.unbeta l
    have read (i : Nat) (hi : i ≤ n) :
        digit code.unpair.1 code.unpair.2 i = f i := by
      have lt : i < l.length := by simpa only [l,List.length_ofFn] using Nat.lt_succ_of_le hi
      exact (Nat.beta_unbeta_coe l ⟨i,lt⟩).trans (by
        change l[i] = f i
        simp only [l,List.getElem_ofFn])
    exact ⟨_,_,(read 0 (by omega)).trans hx,(read n le_rfl).trans hy,
      fun i hi ↦ ⟨_,_,read i hi.le,read (i+1) hi,steps i hi⟩⟩
  · rintro ⟨a,b,hx,hy,h⟩
    rw [← hx, ← hy]
    apply loopOf
    intro i hi
    obtain ⟨u,v,rfl,rfl,step⟩ := h i hi
    exact step

variable {Γ : Type} {B : SortContext sig} {s : Scope Γ B}
variable {fa fb fi fx fy fn : Γ → Nat}

def readDigit (a : Num s fa) (b : Num s fb) (i : Num s fi) (x : Num s fx) :
    Check s (fun z ↦ digit (fa z) (fb z) (fi z) = fx z) := by
  let m := ((i.add (lit s 1)).mul b).add (lit s 1)
  exact (someVal ((x.up.lt m.up).and
    ((x.up.add (m.up.mul (here s))).eq a.up))).rest
      (fun z ↦ (digit_eq (a := fa z) (b := fb z) (i := fi z) (x := fx z)).symm)

/-- Syntax for the relation, uniform over input terms and contexts. -/
abbrev Represents (R : Relation) :=
  ∀ {Γ : Type} {B : SortContext sig} {s : Scope Γ B} {u v : Γ → Nat},
    Num s u → Num s v → Check s (fun g ↦ R (u g) (v g))

def iterate (step : Represents R) (n : Num s fn) (x : Num s fx) (y : Num s fy) :
    Check s (fun z ↦ Loop R (fn z) (fx z) (fy z)) := by
  let a := here s
  let b := here s.push
  let i := here s.push.push
  let u := here s.push.push.push
  let v := here s.push.push.push.push
  let left := readDigit a.up b (lit _ 0) x.up.up
  let right := readDigit a.up b n.up.up y.up.up
  let readU := readDigit a.up.up.up.up b.up.up.up i.up.up u.up
  let readV := readDigit a.up.up.up.up b.up.up.up ((i.add (lit _ 1)).up.up) v
  let moves := allBelow n.up.up
    (someVal (someVal (readU.and (readV.and (step u.up v)))))
  exact (someVal (someVal (left.and (right.and moves)))).rest
    (fun z ↦ (loop_iff (R := R) (n := fn z) (x := fx z) (y := fy z)).symm)

end TheoremE
