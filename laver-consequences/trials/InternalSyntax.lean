import Fixed
import LTF.TOP2.LanguageRows

/-! Hu's least generated language at every internal width. Closure of
the lower segment supplies a bound for the language separation. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B (Fm IsNum)
open LTF.B.Fm (Holds setAt)
open LTF.B.ArithGraph
open LTF.TOP2 LTF.TOP2.Branch LTF.H6.Atomic
variable {X : Type} {r : X → X → Prop} {x y z p n : X}

theorem natDown (u : UniverseLaws r) (hn : InOmega r n) (h : r x n) : InOmega r x := by
  apply (TOP3.Critical.natural _).mpr
  intro t zero step
  let f := Fm.all 2 (.imp (.mem 2 0) (.mem 2 1))
  obtain ⟨q,hq⟩ := u.sep f (fun _ ↦ t) t
  have spec (a) : r a q ↔ r a t ∧ ∀ b, r b a → r b t := by
    simpa [f,Holds,setAt] using hq a
  have ind : Grow.Inductive r q := by
    constructor
    · exact fun a e ↦ (spec a).mpr ⟨zero a e,fun b m ↦ (e b m).elim⟩
    intro a ha b s
    obtain ⟨atT,sub⟩ := (spec a).mp ha
    refine (spec b).mpr ⟨step _ atT _ s,fun v hv ↦ ?_⟩
    rcases (s v).mp hv with m|rfl
    · exact sub v m
    exact atT
  exact ((spec _).mp (Grow.naturalAt ind hn)).2 x h

theorem numNat {k : Nat} (h : IsNum r k x) : InOmega r x := by
  induction k generalizing x with
  | zero => exact Grow.zeroAt h
  | succ k ih =>
    obtain ⟨a,ha,s⟩ := h
    exact Grow.nextAt (ih ha) s

theorem doubleUnique (u : UniverseLaws r) {q : X} (a : G.Double r x y p)
    (b : G.Double r x y q) : p = q := u.ext _ _ (fun t ↦ (a t).trans (b t).symm)

theorem pairUnique (u : UniverseLaws r) {q : X} (a : Pair r p x y) (b : Pair r q x y) :
    p = q := by
  obtain ⟨i,j,h,g,t⟩ := a
  obtain ⟨v,w,c,d,k⟩ := b
  rw [doubleUnique u h c,doubleUnique u g d] at t
  exact doubleUnique u t k

namespace Submodel
variable (s : Submodel r z) (u : UniverseLaws r)
include s u

theorem two {a : X} (hx : r x z) (hy : r y z) (h : G.Double r x y a) : r a z := by
  let σ (i : Nat) := if i = 1 then x else y
  have old : Old r z σ := fun i ↦ by unfold σ; split <;> assumption
  let f := (doubleton (m := 3) 0 1 2).body
  have spec (b) : Holds r (setAt σ 0 b) f ↔ G.Double r x y b := holds_doubleton ..
  obtain ⟨b,hb,h'⟩ := s.reflect old 0 f ⟨a,(spec a).mpr h⟩
  rw [doubleUnique u h ((spec b).mp h')]
  exact hb

theorem paired (hx : r x z) (hy : r y z) (h : Pair r p x y) : r p z := by
  obtain ⟨i,j,a,b,c⟩ := h
  exact s.two u (s.two u hx hx a) (s.two u hx hy b) c

theorem tagged (hx : r x z) {k : Nat} (h : Tagged r k p x) : r p z := by
  obtain ⟨t,v,g⟩ := h
  exact s.paired u (Grow.naturalAt (s.isInductive u) (numNat v)) hx g

theorem node (hx : r x z) (hy : r y z) {k : Nat} (h : Node r k p x y) : r p z := by
  obtain ⟨_,a,b⟩ := h
  exact s.tagged u (s.paired u hx hy a) b

theorem generated (hn : InOmega r n) : TOP2.Generated r n z := by
  have sub := fun i hi ↦ s.transitive i n hi (Grow.naturalAt (s.isInductive u) hn)
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j q ⟨hi,hj,h|h⟩ <;> exact s.node u (sub i hi) (sub j hj) h
  · exact fun _ _ e ↦ s.tagged u e.1 e.2
  · exact fun _ _ _ e ↦ s.node u e.1 e.2.1 e.2.2
  exact fun _ _ _ e ↦ s.node u (sub _ e.1) e.2.1 e.2.2

end Submodel
namespace Motion
variable (w : Motion r) (u : UniverseLaws r)
include u w

theorem fixedPair (hx : w.j x = x) (hy : w.j y = y) (h : Pair r p x y) : w.j p = p := by
  have e := w.elt (orderedPair (m := 3) 0 1 2).body
    (fun i ↦ if i = 0 then p else if i = 1 then x else y)
  rw [holds_pair,holds_pair] at e
  have a : Pair r (w.j p) (w.j x) (w.j y) := e.mp h
  rw [hx,hy] at a
  exact pairUnique u a h

theorem fixedTag (hx : w.j x = x) {k : Nat} (h : Tagged r k p x) : w.j p = p := by
  obtain ⟨t,v,g⟩ := h
  exact w.fixedPair u (w.fixes u (numNat v)) hx g

theorem fixedNode (hx : w.j x = x) (hy : w.j y = y) {k : Nat} (h : Node r k p x y) :
    w.j p = p := by
  obtain ⟨_,a,b⟩ := h
  exact w.fixedTag u (w.fixedPair u hx hy a) b

theorem fixedCodes {F : X} (hn : InOmega r n) (lang : Language r n F) :
    ∀ q, r q F → w.j q = q := by
  have sub := lang.2 w.b (w.lower.generated u hn)
  have index := fun i hi ↦ w.fixes u (natDown (x := i) u hn hi)
  apply lang.induct (P := fun q ↦ w.j q = q)
  · obtain ⟨v,hv⟩ := u.sep diagonalF (fun _ ↦ w.g) F
    refine ⟨v,fun q ↦ ?_⟩
    simp only [hv,diagonal_iff]
    exact and_congr_right (fun h ↦ w.fixed_iff (sub _ h))
  · rintro i j q a b (h|h) <;> exact w.fixedNode u (index i a) (index j b) h
  · exact fun _ _ _ e g ↦ w.fixedTag u e g
  · exact fun _ _ _ _ _ e f g ↦ w.fixedNode u e f g
  exact fun _ _ _ hi _ e g ↦ w.fixedNode u (index _ hi) e g

theorem fixedLanguage {F : X} (hn : InOmega r n) (lang : Language r n F) : w.j F = F := by
  have e := w.elt (B.EmbeddingFormula.language (m := 2) 0 1).body
    (fun i ↦ if i = 0 then n else F)
  rw [holds_language,holds_language] at e
  have g : Language r (w.j n) (w.j F) := e.mp lang
  rw [w.fixes u hn] at g
  exact u.ext _ _ (g.same lang)

end Motion
end LTF.GROWTH.LocalTrial.Trace
