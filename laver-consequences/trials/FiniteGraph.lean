import Iteration

/-! Restrict a stored operation to one operand and an internally finite
domain. Compare any other recursion graph by induction in the model. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.ArithGraph
open LTF.TOP2.Branch
variable {X M : Type} [Ops M] [IsPA M] {r : X → X → Prop} {t f i a : X}
  {p : Laver.Arith.BForm 2} {v : M} {op : M → M → M} {g : X}
  {base : X → X → Prop} {step : X → X → X → Prop}

theorem typed {y : X} (fn : FiniteFunction r f y) (hit : Entry r f i a) :
    AtMost r i y ∧ InOmega r a := by
  obtain ⟨q,m,pair⟩ := hit
  obtain ⟨j,b,l,h,e⟩ := fn.1 _ m
  obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := q) (x := i) (y := a) (a := j) (b := b) pair e
  exact ⟨l,h⟩

theorem sameEntry {y b : X} (fn : FiniteFunction r f y) (h : Entry r f i a) (e : Entry r f i b) :
    a = b := by
  obtain ⟨_,_,one⟩ := fn.2 _ (typed fn h).1
  exact (one a h).trans (one b e).symm

theorem atMostNat {y : X} (laws : UniverseLaws r) (hy : InOmega r y) (hi : AtMost r i y) :
    InOmega r i := by
  rcases hi with h|rfl
  · exact natDown laws hy h
  exact hy

namespace Labeling
variable (l : Labeling r p v)
  (plot : ∀ i j z : Numbers r, Draw r g i.val j.val z.val ↔ l.value z = op (l.value i) (l.value j))
  (rule : Iteration l.value op base step)
  (laws : UniverseLaws r) (ind : Grow.Inductive r t)
include plot rule laws ind

omit [IsPA M] in
theorem restrictGraph (x y : Numbers r) :
    ∃ f, FiniteFunction r f y.val ∧
      ∀ i z : Numbers r, AtMost r i.val y.val →
        (Entry r f i.val z.val ↔ l.value z = op (l.value x) (l.value i)) := by
  obtain ⟨q,hq⟩ := pairBox laws t t
  obtain ⟨f,hf⟩ := laws.sep rowsF.body (params g x.val y.val) q
  have spec (w) : r w f ↔ r w q ∧
      ∃ i a, AtMost r i y.val ∧ InOmega r a ∧ Pair r w i a ∧ Draw r g x.val i a := by
    simp only [hf,rowsAt]
  have only (i z : Numbers r) (hi : AtMost r i.val y.val) :
      Entry r f i.val z.val ↔ l.value z = op (l.value x) (l.value i) := by
    rw [← plot]
    constructor
    · rintro ⟨w,m,e⟩
      obtain ⟨j,b,_,_,a,h⟩ := ((spec w).mp m).2
      obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := w) (x := i.val) (y := z.val)
        (a := j) (b := b) e a
      exact h
    intro h
    obtain ⟨j,first⟩ := laws.two i.val i.val
    obtain ⟨b,last⟩ := laws.two i.val z.val
    obtain ⟨w,both⟩ := laws.two j b
    have e : Pair r w i.val z.val := ⟨_,_,first,last,both⟩
    have m := hq _ _ _ (Grow.naturalAt ind i.property) (Grow.naturalAt ind z.property) e
    exact ⟨w,(spec w).mpr ⟨m,_,_,hi,z.property,e,h⟩,e⟩
  have clean : ∀ w, r w f → ∃ i a, AtMost r i y.val ∧ InOmega r a ∧ Pair r w i a := by
    intro w h
    obtain ⟨j,b,m,n,e,_⟩ := ((spec w).mp h).2
    exact ⟨_,_,m,n,e⟩
  refine ⟨f,⟨clean,?_⟩,only⟩
  intro j hj
  let i : Numbers r := ⟨j,atMostNat laws y.property hj⟩
  obtain ⟨z,k⟩ := l.closed plot rule laws ind x i
  refine ⟨_,(only i z hj).mpr k,?_⟩
  intro b h
  obtain ⟨w,m,e⟩ := h
  obtain ⟨j',a,_,n,g'⟩ := clean w m
  obtain ⟨rfl,rfl⟩ := G.op_unique (r := r) (p := w) (x := j) (y := b) (a := j') (b := a) e g'
  exact congrArg Subtype.val ((l.eq ⟨b,n⟩ z).mp (((only i ⟨b,n⟩ hj).mp ⟨w,m,e⟩).trans k.symm))

theorem uniqueGraph (x y : Numbers r) {z : X} (h : RecGraph r base step x.val y.val z) :
    ∃ a : Numbers r, a.val = z ∧ l.value a = op (l.value x) (l.value y) := by
  obtain ⟨_,_,f,fn,⟨o,c,zero,hc,init⟩,st,last⟩ := h
  have all : ∀ i, InOmega r i → ∀ a, Entry r f i a → Draw r g x.val i a := by
    apply omegaInduction laws ind _ _ (matchAt g x.val f)
    · intro i hi a ha
      have e := laws.ext i o (fun t ↦ iff_of_false (hi t) (zero t))
      subst i
      have same := sameEntry fn ha hc
      obtain ⟨b,eq,one⟩ := rule.start x
      rw [same,(one _).mp init]
      let n : Numbers r := ⟨o,numNat zero⟩
      exact (plot x n b).mpr (by rw [l.zero n zero,eq])
    intro i ni ih j sj b hb
    obtain ⟨hj,nb⟩ := typed fn hb
    let I : Numbers r := ⟨i,ni⟩
    let J : Numbers r := ⟨j,Grow.nextAt ni sj⟩
    have low := (l.atMost J y).mp hj
    have old := (l.lt I y).mp (lt_of_lt_of_le ((l.lt I J).mpr ((sj i).mpr (.inr rfl))) low)
    obtain ⟨a,ha,_⟩ := fn.2 i (.inl old)
    let A : Numbers r := ⟨a,(typed fn ha).2⟩
    obtain ⟨q,eq,one⟩ := rule.next x I A ((plot x I A).mp (ih a ha))
    have e := (one b).mp (st _ old _ sj _ ha _ hb)
    rw [e]
    exact (plot x J q).mpr (by rw [l.succ I J sj,eq])
  let a : Numbers r := ⟨z,(typed fn last).2⟩
  exact ⟨a,rfl,(plot x y a).mp (all y y.property _ last)⟩

end Labeling
end LTF.GROWTH.LocalTrial.Trace
