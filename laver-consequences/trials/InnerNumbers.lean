import BoundedNames

/-! An ordered copy of the final model's natural numbers in the
original arithmetic model. Its range contains the specified input. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.TOP2.Branch
open LTF.DESCENT.Readout
open LTF.B.ArithGraph (InOmega)
variable {X : Type} {r : X → X → Prop}

theorem liftInd (b : Regular r) {z : Inner r} (h : Grow.Inductive (edge r) z) :
    Grow.Inductive r z.val := by
  constructor
  · intro x e
    have w : G.W r x := G.W.up fun y hy ↦ (e y hy).elim
    exact h.1 ⟨x,w⟩ (fun y ↦ e y.val)
  intro x hx y s
  have w := z.property.down hx b.rows
  have v : G.W r y := by
    apply G.W.up
    intro t ht
    rcases (s t).mp ht with m|rfl
    · exact w.down m b.rows
    exact w
  exact h.2 ⟨x,w⟩ hx ⟨y,v⟩ (fun t ↦
    (s t.val).trans (or_congr Iff.rfl ⟨fun e ↦ Subtype.ext e,fun e ↦ congrArg Subtype.val e⟩))

theorem lowerInd (b : Regular r) {z : X} (h : Grow.Inductive r z) :
    Grow.Inductive (edge r) (b.part z) := by
  constructor
  · intro x e
    apply (b.mem z x).mpr
    exact h.1 _ (fun y hy ↦ e ⟨y,x.property.down hy b.rows⟩ hy)
  intro x hx y s
  apply (b.mem z y).mpr
  apply h.2 _ ((b.mem z x).mp hx)
  intro t
  constructor
  · intro ht
    exact ((s ⟨t,y.property.down ht b.rows⟩).mp ht).imp_right (congrArg Subtype.val)
  rintro (ht|rfl)
  · exact (s ⟨t,x.property.down ht b.rows⟩).mpr (.inl ht)
  exact (s x).mpr (.inr rfl)

abbrev Numbers (r : X → X → Prop) := {x // InOmega r x}

variable {M : Type} [Ops M] [IsPA M] {k u x b : M} {V F : M → Prop}
  {p : Laver.Arith.BForm 2}

structure Labeling (r : X → X → Prop) (p : Laver.Arith.BForm 2) (x : M) where
  value : Numbers r → M
  input : ∃ z, value z = x
  eq : ∀ y z, value y = value z ↔ y = z
  lt : ∀ y z, LTF.A.Model.lt (value y) (value z) ↔ r y.val z.val
  zero : ∀ z, (∀ t, ¬ r t z.val) → value z = num 0
  succ : ∀ y z, B.IsSucc r y.val z.val → value z = S (value y)
  bound : ∃ t, LTF.A.Model.lt x t ∧ (∀ z, LTF.A.Model.lt (value z) t) ∧
    ¬ ∃ m, LTF.A.Model.lt m t ∧ result p x m

namespace Reading
variable (a : Reading p x b V F u) (d : Scored k V) (s : Raw d.mem)
  (h : TOPJOIN.MapsAt k V)
include a

theorem inputNatural :
    InOmega (edge s.base.mem) ⟨s.base.cls (d.cls src),a.sourceW d s⟩ := by
  apply (TOP3.Critical.natural _).mpr
  exact fun z base step ↦ a.sourceIn d s _ (liftInd s.regular (z := z) ⟨base,step⟩)

theorem compare {i j : Nat} {m n : M} (v : J u (num i) m) (w : J u (num j) n) :
    (m = n ↔ s.base.cls (d.cls i) = s.base.cls (d.cls j)) ∧
    (lt m n ↔ s.base.mem (s.base.cls (d.cls i)) (s.base.cls (d.cls j))) := by
  have same (e : m = n) := congrArg s.base.cls
    (d.eq_cls.mpr ((a.data.eq _ _ (a.high _) (a.high _) _ _ v w).mpr e))
  have f := fun e ↦ s.base.edge ((a.below d v w).mpr e)
  have g := fun e ↦ s.base.edge ((a.below d w v).mpr e)
  have ir (z : s.base.World) (q : s.base.mem z z) : False := s.base.noPair q q
  refine ⟨⟨same,fun e ↦ ?_⟩,⟨f,fun e ↦ ?_⟩⟩
  · rcases lt_trichotomy m n with l|l|l
    · exact (ir _ (e ▸ f l : s.base.mem (s.base.cls (d.cls j)) (s.base.cls (d.cls j)))).elim
    · exact l
    exact (ir _ (e ▸ g l : s.base.mem (s.base.cls (d.cls j)) (s.base.cls (d.cls j)))).elim
  rcases lt_trichotomy m n with l|l|l
  · exact l
  · rw [same l] at e
    exact (ir _ e).elim
  exact (s.base.noPair e (g l)).elim

include h in
theorem labels (y : Numbers (edge s.base.mem)) :
    ∃ n, (∃ i, J u (num i) n ∧ s.base.cls (d.cls i) = y.val.val) ∧ ¬ result p x n := by
  have e := Grow.naturalAt (lowerInd s.regular (a.inductiveCap d s h)) y.property
  obtain ⟨w,hw,eq⟩ := s.base.mem_cls.mp ((s.regular.mem _ _).mp e)
  obtain ⟨i,rfl⟩ := d.rep w
  obtain ⟨n,v,no⟩ := (a.limitTest d h).1 i hw
  exact ⟨n,⟨i,v,eq⟩,no⟩

noncomputable def labeling (a : Reading p x b V F u) (d : Scored k V) (s : Raw d.mem)
    (h : TOPJOIN.MapsAt k V) : Labeling (edge s.base.mem) p x where
  value y := (a.labels d s h y).choose
  input := by
    let y : Numbers (edge s.base.mem) := ⟨_,a.inputNatural d s⟩
    obtain ⟨_,v,e⟩ := (a.labels d s h y).choose_spec.1
    exact ⟨y,(a.compare d s v a.input).1.mpr e⟩
  eq y z := by
    obtain ⟨_,v,e⟩ := (a.labels d s h y).choose_spec.1
    obtain ⟨_,w,f⟩ := (a.labels d s h z).choose_spec.1
    have q := (a.compare d s v w).1
    rw [e,f] at q
    exact q.trans ⟨fun g ↦ Subtype.ext (Subtype.ext g),fun g ↦ by rw [g]⟩
  lt y z := by
    obtain ⟨_,v,e⟩ := (a.labels d s h y).choose_spec.1
    obtain ⟨_,w,f⟩ := (a.labels d s h z).choose_spec.1
    have q := (a.compare d s v w).2
    rw [e,f] at q
    exact q
  zero z empty := by
    obtain ⟨_,v,e⟩ := (a.labels d s h z).choose_spec.1
    apply (a.compare d s v a.zero).1.mpr
    rw [e]
    exact s.regular.ext _ _ (fun t ↦ iff_of_false
      (fun q ↦ empty ⟨t,z.val.property.down q s.regular.rows⟩ q) (s.base.empty (a.empty d) t))
  succ y z suc := by
    obtain ⟨_,v,e⟩ := (a.labels d s h y).choose_spec.1
    obtain ⟨_,w,f⟩ := (a.labels d s h z).choose_spec.1
    apply (a.compare d s w (a.succ v)).1.mpr
    rw [f]
    have g := s.base.succ (a.row d v)
    rw [e] at g
    apply s.regular.ext
    intro t
    rw [g]
    constructor
    · intro ht
      exact ((suc ⟨t,z.val.property.down ht s.regular.rows⟩).mp ht).imp_right
        (congrArg Subtype.val)
    rintro (ht|rfl)
    · exact (suc ⟨t,y.val.property.down ht s.regular.rows⟩).mpr (.inl ht)
    exact (suc y.val).mpr (.inr rfl)
  bound := by
    obtain ⟨y,t,l,⟨e,no⟩,_,⟨tst,_⟩,_⟩ := a.valid
    subst y
    refine ⟨t,l,fun z ↦ ?_,no⟩
    have inside := Grow.naturalAt (lowerInd s.regular (a.inductiveCap d s h)) z.property
    obtain ⟨w,hw,eq⟩ := s.base.mem_cls.mp ((s.regular.mem _ _).mp inside)
    obtain ⟨i,rfl⟩ := d.rep w
    have lim : (Witness.limit : M) = num cap := by rw [cap,B.HeadCheck.numCons]; rfl
    rw [d.mem_cls,← lim] at hw
    obtain ⟨_,lab,small⟩ := (tst _ (a.high i) (lim.symm ▸ a.high _) ).mp hw
    obtain ⟨_,v,f⟩ := (a.labels d s h z).choose_spec.1
    exact ((a.compare d s lab v).1.mpr (eq.trans f.symm)) ▸ small

end Reading
end LTF.GROWTH.LocalTrial.Trace
