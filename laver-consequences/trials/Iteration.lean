import PlotSpec

/-! Induction in the final ZF model uses formulas about the stored plots.
The outside map to PA is never a parameter of separation. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.ArithGraph
open LTF.B.Fm (setAt)
open LTF.TOP2.Branch
variable {X M : Type} [Ops M] {r : X → X → Prop} {t : X}
  {p : Laver.Arith.BForm 2} {v : M} {op : M → M → M} {g : X}
  {base : X → X → Prop} {step : X → X → X → Prop}

theorem omegaInduction (laws : UniverseLaws r) (ind : Grow.Inductive r t)
    {P : X → Prop} (f : B.Fm) (σ : Nat → X)
    (test : ∀ x, B.Fm.Holds r (setAt σ 0 x) f ↔ P x)
    (start : ∀ i, B.IsNum r 0 i → P i)
    (next : ∀ i, InOmega r i → P i → ∀ j, B.IsSucc r i j → P j) :
    ∀ i, InOmega r i → P i := by
  obtain ⟨q,hq⟩ := laws.sep (B.ZFHelpers.andF (natural (m := 1) 0).body f) σ t
  have atQ (i) : r i q ↔ r i t ∧ InOmega r i ∧ P i := by
    simp only [hq,B.holds_andF,holds_natural,test]
    exact Iff.rfl
  have closed : Grow.Inductive r q := by
    constructor
    · exact fun i hi ↦ (atQ _).mpr ⟨ind.1 i hi,Grow.zeroAt hi,start i hi⟩
    intro i hi j h
    obtain ⟨a,n,b⟩ := (atQ i).mp hi
    exact (atQ j).mpr ⟨ind.2 i a j h,Grow.nextAt n h,next i n b j h⟩
  exact fun i hi ↦ ((atQ i).mp (Grow.naturalAt closed hi)).2.2

def drawF {n : Nat} (g x y z : Fin n) : Scoped n :=
  existsF (conj (orderedPair (fresh n) (u x) (u y)) (entry (u g) (fresh n) (u z)))

theorem drawAt {n : Nat} {σ : Nat → X} (g x y z : Fin n) :
    B.Fm.Holds r σ (drawF g x y z).body ↔ Draw r (σ g) (σ x) (σ y) (σ z) := by
  simp only [drawF,holds_ex,holds_conj,holds_pair,holds_entry,read_new,read_old,Draw]

def hasF : Scoped 3 := existsF (conj (natural 3) (drawF 1 2 0 3))
def matchF : Scoped 4 := univ (arr (entry 3 0 4) (drawF 1 2 0 4))
def rowsF : Scoped 4 := existsF (existsF (conj (atMost 4 3)
  (conj (natural 5) (conj (orderedPair 0 4 5) (drawF 1 2 4 5)))))

def params (g x y : X) (i : Nat) := if i = 1 then g else if i = 2 then x else y

theorem hasAt (g x i : X) :
    B.Fm.Holds r (setAt (params g x x) 0 i) hasF.body ↔
    ∃ a, InOmega r a ∧ Draw r g x i a := by
  simp only [hasF,holds_ex,holds_conj,holds_natural,drawAt]
  exact Iff.rfl

theorem matchAt (g x f i : X) :
    B.Fm.Holds r (setAt (params g x f) 0 i) matchF.body ↔
    ∀ a, Entry r f i a → Draw r g x i a := by
  simp only [matchF,holds_univ,holds_arr,holds_entry,drawAt]
  exact Iff.rfl

theorem rowsAt (g x y w : X) :
    B.Fm.Holds r (setAt (params g x y) 0 w) rowsF.body ↔
    ∃ i a, AtMost r i y ∧ InOmega r a ∧ Pair r w i a ∧ Draw r g x i a := by
  simp only [rowsF,holds_ex,holds_conj,holds_atMost,holds_natural,holds_pair,drawAt]
  exact Iff.rfl

structure Iteration (f : Numbers r → M) (op : M → M → M)
    (base : X → X → Prop) (step : X → X → X → Prop) : Prop where
  start : ∀ x : Numbers r, ∃ z : Numbers r, f z = op (f x) (num 0) ∧
    ∀ a, base x.val a ↔ a = z.val
  next : ∀ x i y : Numbers r, f y = op (f x) (f i) →
    ∃ z : Numbers r, f z = op (f x) (S (f i)) ∧ ∀ a, step x.val y.val a ↔ a = z.val

namespace Labeling
variable (l : Labeling r p v)
  (plot : ∀ i j z : Numbers r, Draw r g i.val j.val z.val ↔ l.value z = op (l.value i) (l.value j))
  (rule : Iteration l.value op base step)
  (laws : UniverseLaws r) (ind : Grow.Inductive r t)

theorem atMost (i j : Numbers r) : AtMost r i.val j.val ↔ le (l.value i) (l.value j) :=
  or_congr (l.lt i j).symm (Subtype.ext_iff.symm.trans (l.eq i j).symm)

include plot rule laws ind in
theorem closed (x y : Numbers r) : ∃ z : Numbers r, l.value z = op (l.value x) (l.value y) := by
  have all : ∀ i, InOmega r i → ∃ z, InOmega r z ∧ Draw r g x.val i z := by
    apply omegaInduction laws ind _ _ (hasAt g x.val)
    · intro i hi
      let n : Numbers r := ⟨i,numNat hi⟩
      obtain ⟨z,e,_⟩ := rule.start x
      exact ⟨z,z.property,(plot x n z).mpr (by rw [l.zero n hi,e])⟩
    rintro i ni ⟨a,na,hit⟩ j h
    let k : Numbers r := ⟨j,Grow.nextAt ni h⟩
    obtain ⟨z,e,_⟩ := rule.next x ⟨i,ni⟩ ⟨a,na⟩ ((plot _ _ _).mp hit)
    exact ⟨z,z.property,(plot x k z).mpr (by rw [l.succ ⟨i,ni⟩ k h,e])⟩
  obtain ⟨z,hz,h⟩ := all y y.property
  exact ⟨⟨z,hz⟩,(plot x y ⟨z,hz⟩).mp h⟩

end Labeling
end LTF.GROWTH.LocalTrial.Trace
