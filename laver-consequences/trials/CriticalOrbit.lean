import SegmentRanks

/-! From the marked segments to all standard instances of B. Hu's
embedding scheme. The height of the initial segment bounds the critical
point. Its orbit is controlled by the marks, even in an ill-founded model. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.TOP3
open LTF.B.ArithGraph (Entry)
open LTF.B.EmbeddingFormula (rankStage ordinal subset)
variable {X : Type} {r : X → X → Prop} {l t : X}

theorem Submodel.cutBelow {a b : X} (s : Submodel r b) (u : UniverseLaws r)
    (ab : r a b) (ca : Separator.Cut r a l) (cb : Separator.Cut r b t)
    (ord : G.Ordinal r l) : r l t :=
  (cb l).mpr ⟨s.full u ab (fun q h ↦ ((ca q).mp h).1),ord⟩

namespace Motion
variable (w : Motion r)
include w

theorem imageStage {a : X} (stage : H6.Rank.Stage r l a) :
    H6.Rank.Stage r (w.j l) (w.j a) := by
  have h := w.elt (rankStage (m := 2) 0 1).body (fun i ↦ if i = 0 then l else a)
  rw [H6.Rank.stageAt,H6.Rank.stageAt] at h
  exact h.mp stage

theorem imageBound {x a : X} (ord : G.Ordinal r x) (sub : G.Sub r x a) :
    G.Ordinal r (w.j x) ∧ G.Sub r (w.j x) (w.j a) := by
  have h := w.elt (ordinal (m := 1) 0).body (fun _ ↦ x)
  have k := w.elt (subset (m := 2) 0 1).body (fun i ↦ if i = 0 then x else a)
  rw [TOP2.holds_ordinal,TOP2.holds_ordinal] at h
  rw [H6.Rank.subsetAt,H6.Rank.subsetAt] at k
  exact ⟨h.mp ord,k.mp sub⟩

theorem boundedCritical (u : UniverseLaws r) (zf : B.Satisfies r .zf)
    (cut : Separator.Cut r w.b l) (lim : G.Limit r l) :
    ∃ κ, Critical.First r l w.g κ ∧ ∀ n, r (steps w.j κ n) l := by
  obtain ⟨α,ca,la,stage⟩ := w.initial.rank u zf
  have small := w.lower.cutBelow u (show r w.a w.b from w.orbit 0) ca cut la.1
  have moved : ¬ Entry r w.g α α := by
    intro e
    have h := w.imageStage stage
    rw [((w.entryIff _ _).mp e).2] at h
    have eq := Stage.uniqueValue (fun f ↦ zf.zf (.sep f)) u.minimal
      (fun {_ _} ↦ u.ext _ _) la.1 h stage
    exact Stage.notSelf u.minimal (w.lower.rows u) w.a (by simpa only [eq] using w.climbs)
  obtain ⟨κ,first,le⟩ := Stage.firstMoved (fun f ↦ zf.zf (.sep f))
    u.minimal lim.1.1 small la.1 moved
  have base : G.Sub r κ w.a := by
    intro q h
    refine ((ca q).mp ?_).1
    rcases le with m | rfl
    · exact la.1.1 _ m _ h
    · exact h
  refine ⟨κ,first,fun n ↦ ?_⟩
  have bound : G.Ordinal r (steps w.j κ n) ∧ G.Sub r (steps w.j κ n) (steps w.j w.a n) := by
    induction n with
    | zero => exact ⟨(Separator.ordinal_eq _).mp first.2.1,base⟩
    | succ n ih => exact w.imageBound ih.1 ih.2
  exact (cut _).mpr ⟨w.lower.full u (w.orbit n) bound.2,bound.1⟩

/-- The recursion is external, but each graph, including its final pair,
is a set of the model. The indices are standard numerals. -/
theorem criticalGraph (u : UniverseLaws r) (cut : Separator.Cut r w.b l)
    {κ : X} (first : Critical.First r l w.g κ) (inside : ∀ n, r (steps w.j κ n) l)
    (n : Nat) : ∃ K, B.IsNum r n K ∧ Critical.Sem r K l w.g := by
  have rows := w.lower.rows u
  have put := Critical.adjoin rows
  obtain ⟨z,hz⟩ := u.null
  have run : ∃ K f, B.IsNum r n K ∧ Critical.Through r K l f ∧
      Entry r f z κ ∧ Entry r f K (steps w.j κ n) ∧
      ∀ i, r i K → Critical.Step r f w.g i := by
    induction n with
    | zero =>
      obtain ⟨f,th,start⟩ := Critical.singleton put hz (inside 0)
      exact ⟨z,f,hz,th,start,start,fun i h ↦ (hz i h).elim⟩
    | succ n ih =>
      obtain ⟨K,f,num,th,start,last,run⟩ := ih
      obtain ⟨j,sj⟩ := put K K
      obtain ⟨g,th',last',inc⟩ := Critical.append put hz th sj
        (Stage.notSelf u.minimal rows j) (inside (n+1))
      refine ⟨j,g,⟨K,num,sj⟩,th',inc _ _ start,last',?_⟩
      intro i hi
      rcases (sj i).mp hi with old | rfl
      · obtain ⟨k,x,y,s,e1,e2,e3⟩ := run i old
        exact ⟨k,x,y,s,inc _ _ e1,inc _ _ e2,e3⟩
      · exact ⟨j,_,_,sj,inc _ _ last,last',w.total _ (((cut _).mp (inside n)).1)⟩
  obtain ⟨K,f,num,th,start,_,run⟩ := run
  obtain ⟨D,d⟩ := put K K
  exact ⟨K,num,D,f,z,κ,d,th.maps d,hz,start,first,run⟩

theorem embedding (u : UniverseLaws r) (zf : B.Satisfies r .zf) :
    B.Satisfies r (.te B.embedding) where
  zf := zf.zf
  scheme := by
    intro e eq n σ
    cases eq
    obtain ⟨l,cut,lim,stage⟩ := w.lower.rank u zf
    obtain ⟨t,top,high,upper⟩ := w.upper.rank u zf
    obtain ⟨κ,first,inside⟩ := w.boundedCritical u zf cut lim
    obtain ⟨K,num,sem⟩ := w.criticalGraph u cut first inside n
    apply (B.holds_instanceAt ..).mpr
    refine ⟨K,num,Matrix.embeddingAt.mpr ?_⟩
    exact ⟨numNat num,l,t,lim,high,w.lower.above u zf cut lim,
      w.upper.cutBelow u w.grows cut top lim.1,w.b,w.j w.b,w.g,
      stage,upper,⟨w.maps,w.widths u zf⟩,sem⟩

#print axioms boundedCritical
#print axioms criticalGraph
#print axioms embedding
end Motion
end LTF.GROWTH.LocalTrial.Trace
