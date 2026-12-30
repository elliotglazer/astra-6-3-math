import Reading
import LTF.TOP2.BranchGrowInfinity

/-! Both sides of the numerical cut. The source belongs to every
inductive set after merging. The cutoff is itself inductive. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.TOP2.Branch
open LTF.B.HeadCheck (numCons)
open LTF.DESCENT.Readout
open LTF.GROWTH.Witness (source limit pick)
open LTF.B.ArithGraph (InOmega)
variable {M : Type} [Ops M] [IsPA M] {k u x b : M} {V F : M → Prop}
  {p : Laver.Arith.BForm 2}

namespace Reading
variable (a : Reading p x b V F u) (d : Scored k V) (s : Raw d.mem)
include a

theorem below {i j : Nat} {m n : M} (v : J u (num i) m) (w : J u (num j) n) :
    d.mem (d.cls i) (d.cls j) ↔ lt m n := by
  rw [d.mem_cls,a.data.below _ _ (a.high _) (a.high _) _ w]
  exact ⟨fun ⟨_,q,h⟩ ↦ a.data.unique _ (a.high _) _ _ q v ▸ h,fun h ↦ ⟨_,v,h⟩⟩

theorem limitTest (h : TOPJOIN.MapsAt k V) :
    (∀ i, d.mem (d.cls i) (d.cls cap) → ∃ m, J u (num i) m ∧ ¬ result p x m) ∧
    d.mem (d.cls nilName) (d.cls cap) ∧
    ∀ i, d.mem (d.cls i) (d.cls cap) → d.mem (d.cls (nextName i)) (d.cls cap) := by
  obtain ⟨y,t,l,⟨e,no⟩,_,⟨tst,up⟩,_⟩ := a.valid
  subst y
  have lim : (limit : M) = num cap := by rw [cap,numCons]; rfl
  have spec (i) : d.mem (d.cls i) (d.cls cap) ↔ ∃ n, J u (num i) n ∧ lt n t := by
    rw [d.mem_cls,← lim]
    exact tst _ (a.high _) (lim.symm ▸ a.high _)
  refine ⟨?_,(spec _).mpr ⟨_,a.zero,lt_of_le_of_lt (zero_le _) l⟩,?_⟩
  · intro i m
    obtain ⟨n,v,bound⟩ := (spec i).mp m
    exact ⟨n,v,fun r ↦ no ⟨n,bound,r⟩⟩
  intro i m
  obtain ⟨n,v,bound⟩ := (spec i).mp m
  have moveMem (j : Nat) : d.mem (d.cls j) (d.cls cap) ↔
      DESCENT.Trial.R V (TOPJOIN.shift (num j)) (TOPJOIN.shift limit) := by
    rw [lim,TOPJOIN.shift,TOPJOIN.shift,← numCons,← numCons]
    exact (d.truth (.mem 0 1) [j,cap]).symm.trans
      ((d.transfer h (.mem 0 1) [j,cap]).trans (d.truth _ _))
  apply (moveMem _).mpr
  apply up _ _ (a.high _) _ _ (a.succ v) (succ_le_of_lt bound)
  · rw [TOPJOIN.shift,← numCons]
    exact a.high _
  rw [lim,TOPJOIN.shift,← numCons]
  exact a.high _

theorem inductiveCap (h : TOPJOIN.MapsAt k V) :
    Grow.Inductive s.base.mem (s.base.cls (d.cls cap)) := by
  obtain ⟨labels,init,next⟩ := a.limitTest d h
  constructor
  · intro y empty
    have e := s.regular.ext y (s.base.cls (d.cls nilName))
      (fun z ↦ iff_of_false (empty z) (s.base.empty (a.empty d) z))
    rw [e]
    exact s.base.edge init
  intro y hy z suc
  obtain ⟨w,hw,rfl⟩ := s.base.mem_cls.mp hy
  obtain ⟨i,rfl⟩ := d.rep w
  obtain ⟨_,v,_⟩ := labels i hw
  have t := s.base.succ (a.row d v)
  have e := s.regular.ext z _ (fun q ↦ (suc q).trans (t q).symm)
  rw [e]
  exact s.base.edge (next i hw)

theorem sourceIn (z : s.base.World) (ind : Grow.Inductive s.base.mem z) :
    s.base.mem (s.base.cls (d.cls src)) z := by
  obtain ⟨w,rfl⟩ := s.base.rep z
  apply a.inductionAt d (P := fun v ↦ s.base.mem (s.base.cls v) (s.base.cls w))
  · apply slices s.sep
    refine ⟨Merge.pull (.neg (.mem 0 1)),fun _ ↦ w,fun y ↦ ?_⟩
    rw [s.base.atPull]
    exact Iff.rfl
  · exact ind.1 _ (s.base.empty (a.empty d))
  exact fun _ _ v hx ↦ ind.2 _ hx _ (s.base.succ (a.row d v))

theorem sourceW : G.W s.base.mem (s.base.cls (d.cls src)) := by
  apply a.inductionAt d (P := fun v ↦ G.W s.base.mem (s.base.cls v))
  · apply slices s.sep
    refine ⟨Merge.pull (.neg (well 0)),fun _ ↦ d.cls src,fun y ↦ ?_⟩
    rw [s.base.atPull]
    exact not_congr (well_iff (r := s.base.mem)
      (s.base.cls ∘ B.Fm.setAt (fun _ ↦ d.cls src) 0 y) 0).symm
  · exact G.W.up (fun y h ↦ (s.base.empty (a.empty d) y h).elim)
  intro i n v w
  apply G.W.up
  intro y hy
  rcases (s.base.succ (a.row d v) y).mp hy with e|rfl
  · exact w.down e s.regular.rows
  exact w

end Reading
end LTF.GROWTH.LocalTrial.Trace
