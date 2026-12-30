import InternalSyntax
import LTF.TOP2.LanguageCuts
import LTF.TOP3.Matrix

/-! Actual internal satisfaction tables for the graph, including all
internally finite arities and all internal assignments. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.B.ArithGraph LTF.B.EmbeddingFormula
open LTF.H6.FiniteGraph LTF.H6.Atomic LTF.TOP2
variable {X : Type} {r : X → X → Prop} {n F : X}

theorem pairBox (u : UniverseLaws r) (a b : X) :
    ∃ q, ∀ x y p, r x a → r y b → Pair r p x y → r p q := by
  obtain ⟨v,hv⟩ := u.join a b
  obtain ⟨d,hd⟩ := u.power v
  obtain ⟨q,hq⟩ := u.power d
  have two {x y z} (hx : r x v) (hy : r y v) (h : G.Double r x y z) : r z d := by
    apply (hd z).mpr
    intro t ht
    rcases (h t).mp ht with e|e
    · exact e.symm ▸ hx
    exact e.symm ▸ hy
  refine ⟨q,?_⟩
  rintro x y p hx hy ⟨i,j,c,e,g⟩
  have l := (hv x).mpr (.inl hx)
  have m := (hv y).mpr (.inr hy)
  apply (hq p).mpr
  intro t ht
  rcases (g t).mp ht with h|h
  · exact h.symm ▸ two l l c
  exact h.symm ▸ two l m e

theorem tableBox (u : UniverseLaws r) (n V F : X) : ∃ q, TOP2.Table.Box r n V F q := by
  obtain ⟨d,hd⟩ := pairBox u n V
  obtain ⟨tuples,ht⟩ := u.power d
  obtain ⟨q,hq⟩ := pairBox u F tuples
  refine ⟨q,fun p s hp hs ↦ ?_⟩
  have mem : r s tuples := by
    apply (ht s).mpr
    intro t h
    obtain ⟨x,y,hx,g⟩ := hs.1.1 t h
    exact hd x y t hx (hs.2 x y ⟨t,h,g⟩) g
  obtain ⟨i,hi⟩ := u.two p p
  obtain ⟨j,hj⟩ := u.two p s
  obtain ⟨z,hz⟩ := u.two i j
  have op : Pair r z p s := ⟨i,j,hi,hj,hz⟩
  exact ⟨z,hq p s z hp mem op,op⟩

namespace Motion
variable (w : Motion r) (u : UniverseLaws r)
include w

theorem entryIff (x y : X) : Entry r w.g x y ↔ r x w.b ∧ w.j x = y := by
  constructor
  · rintro ⟨p,hp,g⟩
    obtain ⟨v,hv,op⟩ := w.exactGraph p hp
    obtain ⟨e,f⟩ := G.op_unique op g
    subst x
    exact ⟨hv,f⟩
  rintro ⟨h,rfl⟩
  exact w.total x h

theorem maps : Maps r w.g w.b (w.j w.b) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,h,g⟩ := w.exactGraph p hp
    exact ⟨x,_,h,g⟩
  · exact fun x hx ↦ ⟨_,w.total x hx,fun y e ↦ ((w.entryIff x y).mp e).2⟩
  intro x y h
  obtain ⟨hx,rfl⟩ := (w.entryIff _ _).mp h
  exact (w.onLower ⟨x,hx⟩).property

theorem entry (s x y : X) : Entry r s x y ↔ Entry r (w.j s) (w.j x) (w.j y) := by
  have h := w.elt (B.ArithGraph.entry (m := 3) 0 1 2).body
    (fun i ↦ if i = 0 then s else if i = 1 then x else y)
  rw [holds_entry,holds_entry] at h
  exact h

include u

theorem agreement (hn : InOmega r n) (lang : Language r n F) (S : X) :
    Agree r w.g n w.b (w.j w.b) F S (w.j S) := by
  intro s hs
  have h := w.elt (mapsTo (m := 3) 0 1 2).body
    (fun i ↦ if i = 0 then s else if i = 1 then n else w.b)
  rw [holds_maps,holds_maps] at h
  have m : Maps r (w.j s) (w.j n) (w.j w.b) := h.mp hs
  rw [w.fixes u hn] at m
  refine ⟨w.j s,m,?_,?_⟩
  · intro i hi
    obtain ⟨x,e,_⟩ := hs.1.2 i hi
    have g := (w.entry s i x).mp e
    rw [w.fixes u (natDown u hn hi)] at g
    exact ⟨x,w.j x,e,g,w.total x (hs.2 i x e)⟩
  intro p hp
  have e := w.entry S p s
  rw [w.fixedCodes u hn lang p hp] at e
  exact e

theorem widths (zf : B.Satisfies r .zf) : TOP3.Matrix.Widths r w.g w.b (w.j w.b) := by
  intro n hn
  obtain ⟨F,lang⟩ := languageOfRow (w.lower.generated u hn)
    (languageRow (zf.zf (.sep _)) n w.b)
  obtain ⟨_,box⟩ := tableBox u n w.b F
  obtain ⟨S,tab⟩ := fullTableOfSeparation lang box (fun f ↦ zf.zf (.sep f))
  have h := w.elt (tarski (m := 4) 0 1 2 3).body
    (fun i ↦ if i = 0 then n else if i = 1 then w.b else if i = 2 then F else S)
  rw [holds_tarski,holds_tarski] at h
  have target : FullTable r (w.j n) (w.j w.b) (w.j F) (w.j S) := h.mp tab
  rw [w.fixes u hn,w.fixedLanguage u hn lang] at target
  exact ⟨F,S,w.j S,lang,tab,target,w.agreement u hn lang S⟩

def Internal (w : Motion r) : Prop :=
  B.Fm.Holds r (fun i ↦ if i = 0 then w.g else if i = 1 then w.b else w.j w.b)
    (B.EmbeddingFormula.elementary (m := 3) 0 1 2).body

theorem internal (zf : B.Satisfies r .zf) : w.Internal := by
  unfold Internal
  rw [TOP3.holds_elementary]
  exact ⟨w.maps,w.widths u zf⟩

#print axioms maps
#print axioms internal
end Motion

open LTF.A.Model (Ops IsPA)

theorem internalObstruction {p : Laver.Arith.BForm 2} (total : Total p)
    (bad : ¬ ∃ n, 0 < n ∧ Certificate p n) :
    ∃ (A : Type) (_ : Ops A) (_ : IsPA A) (v : A), Infinite v ∧
      ∃ (X : Type) (r : X → X → Prop) (o : Output r p v), o.motion.Internal := by
  obtain ⟨A,ops,pa,v,h,X,r,⟨o⟩⟩ := obstruction total bad
  exact ⟨A,ops,pa,v,h,X,r,o,o.motion.internal o.laws o.zf⟩

#print axioms internalObstruction
end LTF.GROWTH.LocalTrial.Trace
