import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function

/-!
# Closed selections and embeddings in a tree of configurations

Nodes are indexed by level and a code in N. Representatives have local codes
in A. Only selected nodes and representatives matter for an embedding.
A stage is finite at each level, even when it contains infinite paths.
-/

open Set

namespace PeanoPunctures.Configurations

variable {N A : Type*}

/-- Data tested by closed embeddings. Each child has its own partial transport
from its parent. Labels on tuples encode local decorations. The rank is absent
for empty or bounded sets. The construction of the ambient tree is separate. -/
structure Tree (N A : Type*) where
  root : N
  nodes : ℕ → Set N
  fiber : ℕ → N → Set A
  below : ℕ → N → A → A → Prop
  join : ℕ → N → A → A → Option A
  label : ℕ → N → List A → ℕ
  rank : ℕ → N → Set A → Option ℕ
  parent : ℕ → N → N
  step : ℕ → N → A → Option A

/-- A selection at one level. Values outside the selected nodes are ignored. -/
structure Slice (N A : Type*) where
  nodes : Set N
  reps : N → Set A

/-- Maps are total on codes, with all laws restricted to the selection. -/
structure Layer (N A : Type*) extends Slice N A where
  node : N → N
  rep : N → A → A

variable (T : Tree N A)

def ClosedAt (n : ℕ) (u : N) (S : Set A) : Prop :=
  S.Finite ∧ S ⊆ T.fiber n u ∧
  (∀ x ∈ S, ∀ y ∈ T.fiber n u, T.below n u y x → y ∈ S) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, T.join n u x y = some z → z ∈ S

structure Valid (n : ℕ) (s : Slice N A) : Prop where
  finite : s.nodes.Finite
  actual : s.nodes ⊆ T.nodes n
  root : n = 0 → s.nodes = {T.root}
  closed : ∀ u ∈ s.nodes, ClosedAt T n u (s.reps u)

/-- The only closure requirement across levels is forward on retained edges. -/
structure Follows (n : ℕ) (s t : Slice N A) : Prop where
  ancestor : ∀ v ∈ t.nodes, T.parent n v ∈ s.nodes
  carry : ∀ v ∈ t.nodes, ∀ x ∈ s.reps (T.parent n v),
    ∀ y, T.step n v x = some y → y ∈ t.reps v

structure LocalMatch (n : ℕ) (u v : N) (S : Set A) (g : A → A) : Prop where
  inj : InjOn g S
  closed : ClosedAt T n v (g '' S)
  order : ∀ x ∈ S, ∀ y ∈ S, T.below n u x y ↔ T.below n v (g x) (g y)
  decor : ∀ l : List A, (∀ x ∈ l, x ∈ S) → T.label n u l = T.label n v (l.map g)
  ranks : ∀ R ⊆ S, T.rank n u R = T.rank n v (g '' R)

structure Matched (n : ℕ) (s : Layer N A) : Prop where
  valid : Valid T n s.toSlice
  actual : MapsTo s.node s.nodes (T.nodes n)
  root : n = 0 → s.node T.root = T.root
  inj : InjOn s.node s.nodes
  fibers : ∀ u ∈ s.nodes, LocalMatch T n u (s.node u) (s.reps u) (s.rep u)

/-- Matching an edge includes reflecting undefinedness. -/
structure Edge (n : ℕ) (s t : Layer N A) : Prop where
  follows : Follows T n s.toSlice t.toSlice
  parent : ∀ v ∈ t.nodes, T.parent n (t.node v) = s.node (T.parent n v)
  commute : ∀ v ∈ t.nodes, ∀ x ∈ s.reps (T.parent n v),
    T.step n (t.node v) (s.rep (T.parent n v) x) = (T.step n v x).map (t.rep v)

/-- In particular the target selection contains every required image. -/
theorem Edge.target_carry {n : ℕ} {s t : Layer N A} (h : Edge T n s t)
    {v : N} (hv : v ∈ t.nodes) {a b : A}
    (ha : a ∈ s.rep (T.parent n v) '' s.reps (T.parent n v))
    (hb : T.step n (t.node v) a = some b) : b ∈ t.rep v '' t.reps v := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [h.commute v hv x hx] at hb
  cases e : T.step n v x with
  | none => simp [e] at hb
  | some y =>
    rw [e, Option.map_some] at hb
    exact ⟨y, h.follows.carry v hv x hx y e, Option.some.inj hb⟩

def Included (s t : Slice N A) : Prop :=
  s.nodes ⊆ t.nodes ∧ ∀ u ∈ s.nodes, s.reps u ⊆ t.reps u

structure Extends (s t : Layer N A) : Prop where
  dom : Included s.toSlice t.toSlice
  nodes : EqOn t.node s.node s.nodes
  reps : ∀ u ∈ s.nodes, EqOn (t.rep u) (s.rep u) (s.reps u)

theorem Extends.refl (s : Layer N A) : Extends s s :=
  ⟨⟨Subset.rfl, fun _ _ ↦ Subset.rfl⟩, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

theorem Extends.trans {s t r : Layer N A} (h : Extends s t) (g : Extends t r) :
    Extends s r where
  dom := ⟨h.dom.1.trans g.dom.1,
    fun u hu ↦ (h.dom.2 u hu).trans (g.dom.2 u (h.dom.1 hu))⟩
  nodes := fun _ hu ↦ (g.nodes (h.dom.1 hu)).trans (h.nodes hu)
  reps := fun u hu _ hx ↦
    (g.reps u (h.dom.1 hu) (h.dom.2 u hu hx)).trans (h.reps u hu hx)

/-- The cut has no new nodes. Enlarging its representative selections and
agreeing on the old ones preserves every incoming edge. -/
theorem Edge.enlarge {n : ℕ} {s t r : Layer N A} (h : Edge T n s t)
    (e : Extends t r) (same : r.nodes = t.nodes) : Edge T n s r := by
  have old : r.nodes ⊆ t.nodes := same.subset
  refine ⟨⟨fun v hv ↦ h.follows.ancestor v (old hv), ?_⟩, ?_, ?_⟩
  · intro v hv x hx y hy
    exact e.dom.2 v (old hv) (h.follows.carry v (old hv) x hx y hy)
  · intro v hv
    rw [e.nodes (old hv), h.parent v (old hv)]
  · intro v hv x hx
    rw [e.nodes (old hv), h.commute v (old hv) x hx]
    cases step : T.step n v x with
    | none => rfl
    | some y =>
      rw [Option.map_some, Option.map_some, e.reps v (old hv)
        (h.follows.carry v (old hv) x hx y step)]

/-- A finite extension agrees with the prescribed map on the entire cut.
This lets us use the prescribed map as the parent of the first tail edge. -/
theorem Edge.restrict_parent {n : ℕ} {s t r : Layer N A} (h : Edge T n s t)
    (e : Extends r s) (same : s.toSlice = r.toSlice) : Edge T n r t := by
  have f : Follows T n r.toSlice t.toSlice := same ▸ h.follows
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    exact (h.parent v hv).trans (e.nodes (f.ancestor v hv))
  · intro v hv x hx
    rw [← e.reps _ (f.ancestor v hv) hx]
    exact h.commute _ hv _ (e.dom.2 _ (f.ancestor v hv) hx)

end PeanoPunctures.Configurations
