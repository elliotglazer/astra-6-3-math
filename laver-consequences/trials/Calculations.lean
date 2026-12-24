import FiniteGraph

/-! Match the three PA operations with the original set-theoretic recursions
of B.ArithGraph. Existence and uniqueness concern arbitrary internal indices. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.ArithGraph
open LTF.TOP2.Branch
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop} {t : X}
  {p : Laver.Arith.BForm 2} {v : M} {op : M → M → M}
  {base : X → X → Prop} {step : X → X → X → Prop}

namespace Labeling
variable (l : Labeling r p v) (laws : UniverseLaws r) (ind : Grow.Inductive r t)

include laws ind in
theorem computes (plotted : Plotted l.value op) (rule : Iteration l.value op base step) :
    Computes l.value op (RecGraph r base step) := by
  obtain ⟨g,plot⟩ := plotted
  intro x y
  obtain ⟨z,hz⟩ := l.closed plot rule laws ind x y
  refine ⟨z,hz,fun a ↦ ⟨?_,?_⟩⟩
  · intro ha
    obtain ⟨w,e,hw⟩ := l.uniqueGraph plot rule laws ind x y ha
    exact e.symm.trans (congrArg Subtype.val ((l.eq w z).mp (hw.trans hz.symm)))
  rintro rfl
  obtain ⟨f,fn,spec⟩ := l.restrictGraph plot rule laws ind x y
  refine ⟨x.property,y.property,f,fn,?_,?_,(spec y z (.inr rfl)).mpr hz⟩
  · obtain ⟨i,hi⟩ := laws.null
    let n : Numbers r := ⟨i,Grow.zeroAt hi⟩
    have low := (l.atMost n y).mpr (by rw [l.zero n hi]; exact zero_le _)
    obtain ⟨c,hc,ok⟩ := rule.start x
    exact ⟨i,c.val,hi,(spec n c low).mpr (by rw [l.zero n hi,hc]),(ok _).mpr rfl⟩
  intro i _ j sj a ha b hb
  obtain ⟨low,na⟩ := typed fn ha
  obtain ⟨high,nb⟩ := typed fn hb
  let I : Numbers r := ⟨i,atMostNat laws y.property low⟩
  let J : Numbers r := ⟨j,atMostNat laws y.property high⟩
  let A : Numbers r := ⟨a,na⟩
  let B' : Numbers r := ⟨b,nb⟩
  obtain ⟨d,hd,one⟩ := rule.next x I A ((spec I A low).mp ha)
  have eq := (spec J B' high).mp hb
  rw [l.succ I J sj] at eq
  exact (one _).mpr (congrArg Subtype.val ((l.eq B' d).mp (eq.trans hd.symm)))

omit [IsPA M] in
include laws in
theorem nextValue (y : Numbers r) :
    ∃ z : Numbers r, l.value z = S (l.value y) ∧ ∀ b, B.IsSucc r y.val b ↔ b = z.val := by
  obtain ⟨a,ha⟩ := laws.two y.val y.val
  obtain ⟨z,hz⟩ := laws.join y.val a
  have s : B.IsSucc r y.val z :=
    fun i ↦ (hz i).trans (or_congr Iff.rfl ((ha i).trans (by simp)))
  let n : Numbers r := ⟨z,Grow.nextAt y.property s⟩
  refine ⟨n,l.succ y n s,fun b ↦ ⟨fun h ↦ ?_,fun e ↦ e.symm ▸ s⟩⟩
  exact laws.ext _ _ (fun i ↦ (h i).trans (s i).symm)

include laws ind in
theorem arithmetic (zf : B.Satisfies r .zf) (a : Plotted l.value add)
    (m : Plotted l.value mul) (pwr : Plotted l.value pow) :
    Computes l.value add (AddGraph r) ∧ Computes l.value mul (MulGraph r) ∧
      Computes l.value pow (PowGraph r) := by
  obtain ⟨i,hi⟩ := laws.null
  let zero : Numbers r := ⟨i,Grow.zeroAt hi⟩
  have addOK : Computes l.value add (AddGraph r) := by
    apply l.computes laws ind a
    constructor
    · exact fun x ↦ ⟨x,(add_zero _).symm,fun _ ↦ eq_comm⟩
    intro x j y e
    rw [add_succ,← e]
    exact l.nextValue laws y
  have mulOK : Computes l.value mul (MulGraph r) := by
    apply l.computes laws ind m
    constructor
    · intro x
      refine ⟨zero,(l.zero zero hi).trans (mul_zero _).symm,fun b ↦ ?_⟩
      exact ⟨fun h ↦ B.isNum_unique zf h hi,fun e ↦ e.symm ▸ hi⟩
    intro x j y e
    rw [mul_succ,← e]
    exact addOK y x
  refine ⟨addOK,mulOK,?_⟩
  apply l.computes laws ind pwr
  constructor
  · intro x
    obtain ⟨one,h1,s⟩ := l.nextValue laws zero
    have num1 : B.IsNum r 1 one.val := ⟨i,hi,(s _).mpr rfl⟩
    rw [l.zero zero hi,← A.Model.numeral] at h1
    refine ⟨one,h1.trans (pow_zero _).symm,fun b ↦ ?_⟩
    exact ⟨fun h ↦ B.isNum_unique zf h num1,fun e ↦ e.symm ▸ num1⟩
  intro x j y e
  rw [pow_succ,← e]
  exact mulOK y x

#print axioms arithmetic
end Labeling
end LTF.GROWTH.LocalTrial.Trace
