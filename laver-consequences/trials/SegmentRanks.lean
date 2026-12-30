import Widths
import LTF.TOP3.OffsetRank

/-! Supply the reflection and row hypotheses of B. Hu's TOP3.Stage.identify
from a transitive elementary segment. No external well-foundedness is used. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm)
open LTF.B.Fm (Holds setAt)
open LTF.B.ZFHelpers (exF andF)
open LTF.TOP3
open LTF.TOP3.Offset.Family (Responds triple inStage inOmega)
variable {X : Type} {r : X → X → Prop} {z : X}

theorem UniverseLaws.minimal (u : UniverseLaws r) : Stage.Minimal r := by
  rintro d ⟨x,h⟩
  obtain ⟨v,hv,m⟩ := u.founded d x h
  exact ⟨v,hv,fun t ht e ↦ m t e ht⟩

namespace Submodel
variable (s : Submodel r z)
include s

theorem closedUnder : G.Closed r z := fun _ h _ e ↦ s.transitive _ _ e h

/-- A failure of this sentence would have an old counterexample.
For each old parameter the segment itself is a transitive cover. -/
theorem cover : ∀ x, ∃ y, r x y ∧ G.Closed r y := by
  let f := exF 1 (andF (.mem 0 1) (.all 2 (.imp (.mem 2 1)
    (.all 3 (.imp (.mem 3 2) (.mem 3 1))))))
  have spec (σ : Nat → X) : Holds r σ f ↔ ∃ y, r (σ 0) y ∧ G.Closed r y := by
    simp [f,B.holds_exF,B.holds_andF,Holds,setAt,G.Closed]
  obtain ⟨v,hv⟩ := s.inhabited
  have old : Old r z (fun _ ↦ v) := fun _ ↦ hv
  have all := s.forallOld old 0 f (fun x hx ↦ (spec _).mpr ⟨z,hx,s.closedUnder⟩)
  exact fun x ↦ (spec _).mp (all x)

theorem rows (u : UniverseLaws r) : G.Rows r := by
  refine ⟨u.two,u.join,s.cover,?_⟩
  intro t
  obtain ⟨q,hq⟩ := pairBox u t t
  refine ⟨q,fun i j hi hj ↦ ?_⟩
  obtain ⟨a,ha⟩ := u.two i i
  obtain ⟨b,hb⟩ := u.two i j
  obtain ⟨c,hc⟩ := u.two a b
  have pair : G.OP r i j c := ⟨a,b,ha,hb,hc⟩
  exact ⟨c,hq i j c hi hj pair,pair⟩

theorem responds (f : Fm) : Responds r z f := by
  rintro x hx ⟨y,t,hit⟩
  have old : Old r z (fun _ ↦ x) := fun _ ↦ hx
  obtain ⟨a,ha,test⟩ := s.reflect old 1 (exF 2 f)
    ⟨y,(B.holds_exF ..).mpr ⟨t,hit⟩⟩
  obtain ⟨b,hb,yes⟩ := s.reflect (old.put ha 1) 2 f ((B.holds_exF ..).mp test)
  exact ⟨a,b,ha,hb,yes⟩

theorem rank (u : UniverseLaws r) (zf : B.Satisfies r .zf) :
    ∃ l, Separator.Cut r z l ∧ G.Limit r l ∧ H6.Rank.Stage r l z :=
  Stage.identify (fun f ↦ zf.zf (.sep f)) u.minimal (fun {_ _} ↦ u.ext _ _) (s.rows u)
    s.closedUnder (fun _ h _ sub ↦ s.full u h sub)
    (inStage (s.responds _) (s.responds _) (s.responds _)) s.inhabited

theorem above {l : X} (u : UniverseLaws r) (zf : B.Satisfies r .zf)
    (cut : Separator.Cut r z l) (lim : G.Limit r l) :
    ∃ ω, r ω l ∧ ∀ i, r i ω ↔ B.ArithGraph.InOmega r i := by
  have omega := Stage.fromLimit (fun f ↦ zf.zf (.sep f)) u.minimal (fun {_ _} ↦ u.ext _ _) lim
  obtain ⟨w,hw,ord,nat⟩ := inOmega s.inhabited omega (s.responds _)
  exact ⟨w,(cut w).mpr ⟨hw,ord⟩,nat⟩

#print axioms rank
end Submodel
end LTF.GROWTH.LocalTrial.Trace
