import Period32.Seven
import Mathlib.Data.Fintype.Pigeonhole

/-! A single cyclic example as a test for one-variable equations. -/
namespace Period32.Power
open Q5Bounds LDTerm Q5

def Valid (a b : LDTerm) :=
  ∀ (X : Type) (op : X → X → X), LD op → ∀ x, a.eval op x = b.eval op x

def Tests {X : Type} (op : X → X → X) (x : X) (k : Nat) :=
  ∀ a b : LDTerm, leaves a + leaves b ≤ k → a.eval op x = b.eval op x → Valid a b

def At (d k : Nat) :=
  ∀ a b : LDTerm, leaves a + leaves b ≤ k →
    a.tableEval (tables d) = b.tableEval (tables d) → Valid a b

/-- Size of the ambient algebra. Only right multiplication by x
has to be injective. No transitivity is required. -/
def Fits (k m : Nat) :=
  ∃ (op : Fin m → Fin m → Fin m) (x : Fin m), LD op ∧
    Function.Injective (fun y ↦ op y x) ∧ Tests op x k

theorem liftEquality {d e : Nat} (le : d ≤ e) {a b : LDTerm}
    (eq : a.tableEval (tables e) = b.tableEval (tables e)) :
    a.tableEval (tables d) = b.tableEval (tables d) := by
  rw [← tableEval_project tables le,← tableEval_project tables le,eq]

theorem monotone {d e k : Nat} (le : d ≤ e) (h : At d k) : At e k :=
  fun a b fit eq ↦ h a b fit (liftEquality le eq)

theorem invalid (t : LDTerm) : ¬ Valid (app t gen) gen := by
  intro h
  exact Bool.false_ne_true (h Bool (fun _ _ ↦ false) (fun _ _ _ ↦ rfl) true)

theorem six_iff (d : Nat) : At d 6 ↔ 5 ≤ d := by
  constructor
  · intro ok
    apply (third d).mp
    intro z
    exact invalid _ (ok (app (comb 3) gen) gen (by decide) ((restore _ _).mpr z))
  · intro le a b fit eq X op ld x
    exact obvious (six fit (liftEquality le eq)) ld x

theorem seven_iff (d : Nat) : At d 7 ↔ 32 ≤ period d 1 := by
  constructor
  · intro ok
    apply (fails d).mp
    exact fun eq ↦ invalid _ (ok lhs gen (by decide) eq)
  · intro hit a b fit eq X op ld x
    have le : 5 ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hit.trans (Nat.le_of_dvd (tables d).positive
        ((tables d).firstZero_dvd_size (period_spec d 1))))
    rcases Check.classify fit (liftEquality le eq) with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact obvious h ld x
    · exact ((fails d).mpr hit eq).elim
    · exact ((fails d).mpr hit eq.symm).elim

variable {X : Type} {op : X → X → X} {x : X} {s : Nat} {c : Nat → X}

theorem returns [Finite X] (inj : Function.Injective (fun y ↦ op y x)) :
    ∃ n : Nat, 0 < n ∧ (fun y ↦ op y x)^[n] x = x := by
  let f := fun y ↦ op y x
  have ret (i j : Nat) (lt : i < j) (eq : f^[i] x = f^[j] x) :
      ∃ n : Nat, 0 < n ∧ f^[n] x = x := by
    refine ⟨j-i,by omega,inj.iterate i ?_⟩
    change f^[i] (f^[j-i] x) = f^[i] x
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le,eq]
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : Nat ↦ f^[n] x)
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact ret i j lt eq
  · exact ret j i lt eq.symm

theorem cycleEval {d : Nat} (ld : LD op) (cyc : Orbit.Cycle op (2^d) c) (a : LDTerm) :
    a.eval op (c 1) = c (a.tableEval (tables d)) := by
  obtain ⟨t,act⟩ := Orbit.restrict ld cyc
  induction a with
  | gen => exact (cyc.reduce 1).symm
  | app a b ha hb =>
    change op (a.eval _ _) (b.eval _ _) = c ((tables d).mul (a.tableEval _) (b.tableEval _))
    rw [ha,hb,← act,t.mul_unique (tables d)]

theorem cycleEq {d : Nat} (ld : LD op) (cyc : Orbit.Cycle op (2^d) c) (a b : LDTerm) :
    a.eval op (c 1) = b.eval op (c 1) ↔ a.tableEval (tables d) = b.tableEval (tables d) := by
  rw [cycleEval ld cyc, cycleEval ld cyc]
  exact ⟨cyc.inj _ _ (tableEval_lt ..) (tableEval_lt ..),congrArg c⟩

theorem cycleTests {d k : Nat} (ld : LD op) (cyc : Orbit.Cycle op (2^d) c) :
    Tests op (c 1) k ↔ At d k :=
  ⟨fun t a b fit eq ↦ t a b fit ((cycleEq ld cyc a b).mpr eq),
    fun t a b fit eq ↦ t a b fit ((cycleEq ld cyc a b).mp eq)⟩

theorem standard (d : Nat) : Orbit.Cycle (tables d).op (2^d) (tables d).numeral := by
  let t := tables d
  refine ⟨t.positive,fun i ↦ Fin.ext (t.mul_one i),t.numeral_mod,?_⟩
  intro i j hi hj h
  exact Nat.ModEq.eq_of_lt_of_lt (congrArg Fin.val h) hi hj

theorem cancel (d : Nat) :
    Function.Injective (fun y ↦ (tables d).op y ((tables d).numeral 1)) := by
  intro i j h
  let t := tables d
  have e : (i.val+1) % 2^d = (j.val+1) % 2^d := by
    rw [← t.mul_one,← t.mul_one]
    simp only [FiniteTable.mul,t.numeral_val]
    exact congrArg Fin.val h
  exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e).eq_of_lt_of_lt i.isLt j.isLt)

theorem standardFits {d k : Nat} (ok : At d k) : Fits k (2^d) :=
  ⟨(tables d).op,(tables d).numeral 1,(tables d).left_distrib,cancel d,
    (cycleTests (tables d).left_distrib (standard d)).mpr ok⟩

theorem restrictFits {k m : Nat} (h : Fits k m) : ∃ d, 2^d ≤ m ∧ At d k := by
  obtain ⟨op,x,ld,inj,test⟩ := h
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make (returns inj)
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  refine ⟨d,?_,(cycleTests ld cyc).mp test⟩
  have emb : Function.Injective (fun i : Fin (2^d) ↦ c i.val) :=
    fun i j e ↦ Fin.ext (cyc.inj _ _ i.isLt j.isLt e)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ emb

def Minimum (k m : Nat) := Fits k m ∧ ∀ s, Fits k s → m ≤ s

theorem minSix : Minimum 6 32 := by
  refine ⟨standardFits ((six_iff 5).mpr le_rfl),?_⟩
  intro m ok
  obtain ⟨d,le,h⟩ := restrictFits ok
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ((six_iff d).mp h)).trans le

theorem minSeven (h : Hit) : Minimum 7 (2^q5 h) := by
  refine ⟨standardFits ((seven_iff _).mpr (q5_spec h).1),?_⟩
  intro m ok
  obtain ⟨d,le,hd⟩ := restrictFits ok
  have ge : q5 h ≤ d := Nat.le_of_not_gt fun lt ↦
    Nat.not_lt_of_ge ((seven_iff d).mp hd) ((q5_spec h).2 d lt)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans le

end Period32.Power
