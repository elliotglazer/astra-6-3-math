import Shorten
import Transfer
import LTF.SUPPLY.NumericTrial

/-! Uniform standard lengths from trials in the nonstandard cut. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
open Laver.Arith (BForm PA push empty)
open TrialLimit
variable {p : BForm 2} {M : Type} [Ops M] [IsPA M]

def Reaches (p : BForm 2) (x : M) (η : Fin 33 → M) :=
  ∃ y, lt y (η 26) ∧ result p x y

def Total (p : BForm 2) := ∀ x, ∃ y, p.eval (push y (push x empty))

theorem total_of_truth {c : Nat} (ltables : Laver.LT) (truth : ∀ k, c ≤ k → TrueAt p k) :
    Total p := by
  intro x
  obtain ⟨t,ht,q⟩ := ltables (max c x)
  obtain ⟨y,_,v⟩ := truth _ (Nat.le_max_left c x) t ht q x (Nat.le_max_right c x)
  exact ⟨y,v⟩

theorem level {η : Fin 33 → M} {l : M} (h : Trial.Realizes η l) : lt l (η 26) := by
  obtain ⟨_,_,lh,_,_,_,last,_,orbit,_⟩ := h
  have e := SUPPLY.Numeric.indexBound (η 27) (η 26) (η 28) (η 27) (η 21)
    orbit.1 (le_refl _) last
  exact lt_of_le_of_lt (le_trans lh e) last.1

theorem input_large (total : Total p) {η : Fin 33 → M} {l x : M}
    (hi : Infinite l) (ok : Trial.Realizes η l) (miss : ¬ Reaches p x η) : Infinite x := by
  apply infinite_of_missing
  rintro i rfl
  obtain ⟨y,h⟩ := total i
  exact miss ⟨num y,lt_trans (hi y) (level ok),result_num h⟩

/-- With full = true only trials whose height equals their length are required. -/
def Uniform (p : BForm 2) (full : Bool) (n : Nat) :=
  ∀ (A : Type) [Ops A] [IsPA A] (l : A), le (num n) l →
    ∀ (η : Fin 33 → A), Trial.Realizes η l → (full = true → η 27 = l) →
      ∀ x, Trial.Fits η x → Reaches p x η

def AtInfinity (p : BForm 2) (full : Bool) :=
  ∀ (A : Type) [Ops A] [IsPA A] (l : A), Infinite l →
    ∀ (η : Fin 33 → A), Trial.Realizes η l → (full = true → η 27 = l) →
      ∀ x, Trial.Fits η x → Reaches p x η

private structure Example (p : BForm 2) (full : Bool) (n : Nat) where
  A : Type
  ops : Ops A
  law : @IsPA A ops
  len : A
  data : Fin 33 → A
  x : A
  bad : letI := ops
        le (num n) len ∧ Trial.Realizes data len ∧ (full = true → data 27 = len) ∧
          Trial.Fits data x ∧ ¬ Reaches p x data

private theorem counter {full : Bool} {n : Nat} (fail : ¬ Uniform p full n) :
    Nonempty (Example p full n) := by
  apply Classical.byContradiction
  intro none
  apply fail
  intro A ops pa l low e ok eq x fits
  apply Classical.byContradiction
  exact fun no ↦ none ⟨⟨A,ops,pa,l,e,x,low,ok,eq,fits,no⟩⟩

/-- The factors may have different underlying PA models. -/
theorem uniform_iff (full : Bool) :
    (∃ n, 0 < n ∧ Uniform p full n) ↔ AtInfinity p full := by
  constructor
  · rintro ⟨n,_,g⟩ A _ _ l hi
    exact g A l (le_of_lt (hi n))
  intro test
  apply Classical.byContradiction
  intro fail
  have bad (i : Nat) : Nonempty (Example p full (i+1)) :=
    counter (fun h ↦ fail ⟨i+1,Nat.zero_lt_succ _,h⟩)
  let b (i : Nat) := Classical.choice (bad i)
  let A (i : Nat) := (b i).A
  letI ops : ∀ i, Ops (A i) := fun i ↦ (b i).ops
  letI laws : ∀ i, IsPA (A i) := fun i ↦ (b i).law
  let l : ∀ i, A i := fun i ↦ (b i).len
  let e : ∀ i, Fin 33 → A i := fun i ↦ (b i).data
  let x : ∀ i, A i := fun i ↦ (b i).x
  obtain ⟨U⟩ := free
  have high : Infinite (U.cls l) := by
    intro n
    change U.big (fun i ↦ lt (num n) (l i))
    exact U.laws.tails _ ⟨n,fun i h ↦ lt_of_lt_of_le (num_lt.mpr (Nat.lt_succ_of_le h))
      (b i).bad.1⟩
  have ok := (U.realizes e l).mpr (U.always (fun i ↦ (b i).bad.2.1))
  have same (h : full = true) : U.env e 27 = U.cls l :=
    (U.eqv _ _).mpr (U.always fun i ↦ (b i).bad.2.2.1 h)
  have fit := (U.fits e x).mpr (U.always fun i ↦ (b i).bad.2.2.2.1)
  have win := test _ _ high _ ok same _ fit
  have good := (U.payoff p x (fun i ↦ e i 26)).mp win
  exact U.laws.proper (U.laws.up good fun i h ↦ (b i).bad.2.2.2.2 h)

theorem certificate_iff {n : Nat} (pos : 0 < n) :
    Certificate p n ↔ Uniform p false n := by
  constructor
  · intro cert A _ _ l low e ok _ x fit
    obtain ⟨d,g,level,_,fits⟩ := shorten ok (num_lt.mpr pos) low
    obtain ⟨y,small,valid⟩ := cert A d g x ((fits x).mpr fit)
    rw [level] at small
    exact ⟨y,small,valid⟩
  · intro good A _ _ e ok x fit
    exact good A _ (le_refl _) e ok (by simp) x fit

theorem extraction :
    (∃ n, 0 < n ∧ Certificate p n) ↔ AtInfinity p false := by
  rw [← uniform_iff]
  exact exists_congr fun n ↦ and_congr_right fun h ↦ certificate_iff h

theorem full_iff (total : Total p) :
    (∃ n, 0 < n ∧ Uniform p true n) ↔ SquareTest p := by
  rw [uniform_iff]
  constructor
  · intro test A _ _ x l _ hi e ok eq fit
    exact test A l hi e ok (fun _ ↦ eq) x fit
  · intro test A _ _ l hi e ok eq x fit
    apply Classical.byContradiction
    intro miss
    exact miss (test A x l (input_large total hi ok miss) hi e ok (eq rfl) fit)

#print axioms level
#print axioms uniform_iff
#print axioms extraction
#print axioms full_iff
end LTF.GROWTH.LocalTrial
