import SearchSyntax
import Widths
import LTF.DESCENT.ReadLayout

/-! The label image meets each nonempty bounded definable set with
parameters and bound in the image. No assumption of initiality. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model
open LTF.B.HeadCheck (numCons)
open LTF.RULES.LongTrial.Number (Tuple witness seek)
open LTF.DESCENT.Readout
open Laver.Arith (BForm)
variable {M X : Type} [Ops M] [IsPA M] {r : X → X → Prop}
  {k u x b : M} {V F : M → Prop} {p : BForm 2} {n : Nat}

def Search (f : Numbers r → M) : Prop :=
  ∀ {n : Nat} (e : Fin n → Numbers r) (z : Numbers r) (q : BForm (n+1)),
    (∃ y, lt y (f z) ∧ sat (ext y (f ∘ e)) q.toForm) →
    ∃ y, r y.val z.val ∧ sat (ext (f y) (f ∘ e)) q.toForm

namespace Reading
variable (a : Reading p x b V F u) (d : Scored k V) (s : Raw d.mem)
  (h : TOPJOIN.MapsAt k V)

theorem represents (z : Numbers (edge s.base.mem)) :
    ∃ i, J u (num i) ((a.labeling d s h).value z) ∧ s.base.cls (d.cls i) = z.val.val :=
  (a.labels d s h z).choose_spec.1

theorem assignment (e : Fin n → Numbers (edge s.base.mem)) :
    ∃ i, Tuple (J u) (num i) (pack ((a.labeling d s h).value ∘ e)) := by
  induction n with
  | zero =>
    exact ⟨0,num 0,drops_start _,drops_start _,fun _ l ↦ (not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih (fun t ↦ e t.succ)
    obtain ⟨i,hi,_⟩ := a.represents d s h (e 0)
    refine ⟨B.cons i j,?_⟩
    rw [numCons]
    exact extendTuple hj hi

theorem search (laws : UniverseLaws (edge s.base.mem)) :
    Search (a.labeling d s h).value := by
  intro n e z q hyp
  let f := (a.labeling d s h).value
  obtain ⟨i,hi,eq⟩ := a.represents d s h z
  obtain ⟨j,hj⟩ := a.assignment d s h e
  let c := (request q).code
  let w := B.cons 11 (B.cons 3 (B.cons i (B.cons c j)))
  have name : witness (seek (num 3) (num i) (num c) (num j) : M) = num w := by
    unfold witness seek w
    simp only [numCons]
  have low : lt (witness (seek (num 3) (num i) (num c) (num j))) b := name.symm ▸ a.high w
  obtain ⟨y,hy,ok⟩ := hyp
  obtain ⟨hit,m,_,lab,mode⟩ := a.data.find _ _ _ _ (.inl rfl)
    (a.high i) (a.high c) (a.high j) low _ _ hj hi
    ⟨y,hy,.inl ⟨rfl,(requestTruth (ext y (f ∘ e)) q).mpr ok⟩⟩
  rw [name] at hit lab
  have mem := s.base.edge ((d.mem_cls w i).mpr hit)
  rw [eq] at mem
  let v : Inner s.base.mem := ⟨_,z.val.property.down mem s.regular.rows⟩
  let t : Numbers (edge s.base.mem) := ⟨v,natDown laws z.property mem⟩
  obtain ⟨_,va,ea⟩ := a.represents d s h t
  have same : f t = m := (a.compare d s va lab).1.mpr ea
  refine ⟨t,mem,?_⟩
  change sat (ext (f t) (f ∘ e)) q.toForm
  rw [same]
  rcases mode with ⟨_,yes⟩|⟨bad,_⟩
  · exact (requestTruth (ext m (f ∘ e)) q).mp yes
  exact ((by decide : (3 : Nat) ≠ 4) (num_inj.mp bad)).elim

end Reading
end LTF.GROWTH.LocalTrial.Trace
