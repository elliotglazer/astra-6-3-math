import PeanoPunctures.Paths

/-!
# Enlarging the source of a branch match

Select the requested node, its ancestors and the requested representatives.
Then close the selection level by level, forwarding all defined images.
Beyond the request and the old exceptions, only successors are needed.
-/

open Set Filter

namespace PeanoPunctures.Configurations

variable {N A : Type*} {T : Tree N A}

/-- The ambient conditions needed to generate a closed source. The last
condition is local finite closure at a single node. -/
structure LocallyFiniteClosure (T : Tree N A) : Prop where
  zero : T.nodes 0 = {T.root}
  parent : ∀ n, ∀ v ∈ T.nodes (n+1), T.parent n v ∈ T.nodes n
  step : ∀ n, ∀ v ∈ T.nodes (n+1), ∀ x ∈ T.fiber n (T.parent n v),
    ∀ y, T.step n v x = some y → y ∈ T.fiber (n+1) v
  finite : ∀ n, ∀ u ∈ T.nodes n, ∀ S : Set A, S.Finite → S ⊆ T.fiber n u →
    ∃ C, ClosedAt T n u C ∧ S ⊆ C

/-- Intersection of the finite closed supersets. -/
def hull (T : Tree N A) (n : ℕ) (u : N) (S : Set A) : Set A :=
  {x | ∀ C, ClosedAt T n u C → S ⊆ C → x ∈ C}

theorem subset_hull {n : ℕ} {u : N} {S : Set A} : S ⊆ hull T n u S :=
  fun _ hx _ _ sub ↦ sub hx

theorem hull_mono {n : ℕ} {u : N} {S R : Set A} (h : S ⊆ R) :
    hull T n u S ⊆ hull T n u R :=
  fun _ hx C hc sub ↦ hx C hc (h.trans sub)

theorem LocallyFiniteClosure.closed (h : LocallyFiniteClosure T) {n : ℕ} {u : N}
    (hu : u ∈ T.nodes n) {S : Set A} (fin : S.Finite) (sub : S ⊆ T.fiber n u) :
    ClosedAt T n u (hull T n u S) := by
  obtain ⟨C,hc,hs⟩ := h.finite n u hu S fin sub
  have le : hull T n u S ⊆ C := fun x hx ↦ hx C hc hs
  exact ⟨hc.1.subset le, le.trans hc.2.1,
    fun x hx y hy e D hd sd ↦ hd.2.2.1 x (hx D hd sd) y hy e,
    fun x hx y hy z e D hd sd ↦ hd.2.2.2 x (hx D hd sd) y (hy D hd sd) z e⟩

/-- The image of the defined part of an edge map. -/
def images (T : Tree N A) (n : ℕ) (v : N) (S : Set A) : Set A :=
  {y | ∃ x ∈ S, T.step n v x = some y}

theorem images_mono {n : ℕ} {v : N} {S R : Set A} (h : S ⊆ R) :
    images T n v S ⊆ images T n v R :=
  fun _ ⟨x,hx,he⟩ ↦ ⟨x,h hx,he⟩

def successor (T : Tree N A) (n : ℕ) (v : N) (S : Set A) : Set A :=
  hull T (n+1) v (images T n v S)

def Evolves (T : Tree N A) (F : ℕ → Slice N A) : Prop :=
  ∀ᶠ n in atTop, ∀ v ∈ (F (n+1)).nodes,
    (F (n+1)).reps v = successor T n v ((F n).reps (T.parent n v))

private def grow (T : Tree N A) (seed : ℕ → Slice N A) : ℕ → N → Set A
  | 0, v => hull T 0 v ((seed 0).reps v)
  | n+1, v => hull T (n+1) v
      ((seed (n+1)).reps v ∪ images T n v (grow T seed n (T.parent n v)))

private def generated (T : Tree N A) (seed : ℕ → Slice N A) (n : ℕ) : Slice N A :=
  ⟨(seed n).nodes, grow T seed n⟩

private theorem contains_seed (T : Tree N A) (seed : ℕ → Slice N A) (n : ℕ) :
    Included (seed n) (generated T seed n) := by
  refine ⟨Subset.rfl, fun u _ ↦ ?_⟩
  cases n with
  | zero => exact subset_hull
  | succ n => exact subset_union_left.trans subset_hull

private theorem generated_follows (T : Tree N A) (seed : ℕ → Slice N A) (n : ℕ)
    (anc : ∀ v ∈ (seed (n+1)).nodes, T.parent n v ∈ (seed n).nodes) :
    Follows T n (generated T seed n) (generated T seed (n+1)) := by
  refine ⟨anc, fun v _ x hx y hy ↦ ?_⟩
  change y ∈ grow T seed (n+1) v
  rw [grow]
  exact subset_hull (Or.inr ⟨x,hx,hy⟩)

private theorem generated_closed (h : LocallyFiniteClosure T) {seed : ℕ → Slice N A}
    (actual : ∀ n, (seed n).nodes ⊆ T.nodes n)
    (anc : ∀ n, ∀ v ∈ (seed (n+1)).nodes, T.parent n v ∈ (seed n).nodes)
    (good : ∀ n, ∀ u ∈ (seed n).nodes,
      ((seed n).reps u).Finite ∧ (seed n).reps u ⊆ T.fiber n u)
    (n : ℕ) : ∀ u ∈ (seed n).nodes, ClosedAt T n u (grow T seed n u) := by
  induction n with
  | zero =>
    intro u hu
    exact h.closed (actual 0 hu) (good 0 u hu).1 (good 0 u hu).2
  | succ n ih =>
    intro v hv
    have prev := ih _ (anc n v hv)
    obtain ⟨fin,sub⟩ := good (n+1) v hv
    rw [grow]
    refine h.closed (actual _ hv) (fin.union ?_) (union_subset sub ?_)
    · exact (prev.1.image (T.step n v)).preimage (f := some)
        (Option.some_injective A).injOn
    · rintro y ⟨x,hx,hy⟩
      exact h.step n v (actual _ hv) x (prev.2.1 hx) y hy

/-- Once an old successor is already included in the closure of the
new images, adding it to the seed makes no difference. -/
private theorem generated_evolves (T : Tree N A) (seed : ℕ → Slice N A)
    (old : ℕ → Slice N A) (e : Evolves T old)
    (inc : ∀ n, Included (old n) (seed n))
    (same : ∀ᶠ n in atTop, ∀ m ≥ n, seed m = old m)
    (anc : ∀ n, ∀ v ∈ (old (n+1)).nodes, T.parent n v ∈ (old n).nodes) :
    Evolves T (generated T seed) := by
  filter_upwards [e,same] with n hn he
  intro v hv
  have ho : v ∈ (old (n+1)).nodes := (congrArg Slice.nodes (he _ (Nat.le_succ n))).subset hv
  have sub := ((inc n).2 _ (anc _ _ ho)).trans
    ((contains_seed T seed n).2 _ ((inc n).1 (anc _ _ ho)))
  have le : (seed (n+1)).reps v ⊆ successor T n v (grow T seed n (T.parent n v)) := by
    rw [he _ (Nat.le_succ n), hn v ho]
    exact hull_mono (images_mono sub)
  unfold generated
  dsimp only
  rw [grow]
  apply Subset.antisymm
  · intro x hx C hc hC
    exact hx C hc (union_subset (fun y hy ↦ le hy C hc hC) hC)
  · exact hull_mono subset_union_right

private theorem ancestors (h : LocallyFiniteClosure T) (k : ℕ) (v : N) (hv : v ∈ T.nodes k) :
    ∃ a : ℕ → N, a k = v ∧ (∀ n ≤ k, a n ∈ T.nodes n) ∧
      ∀ n < k, T.parent n (a (n+1)) = a n := by
  induction k generalizing v with
  | zero => exact ⟨fun _ ↦ v,rfl,by simpa,by simp⟩
  | succ k ih =>
    obtain ⟨a,e,mem,par⟩ := ih _ (h.parent k v hv)
    refine ⟨fun n ↦ if n ≤ k then a n else v, by simp, ?_, ?_⟩
    · intro n hn
      dsimp only
      split
      · exact mem n ‹_›
      · obtain rfl : n = k+1 := by omega
        exact hv
    · intro n hn
      dsimp only
      rw [ite_eq_left (Nat.le_of_lt_succ hn)]
      split
      · exact par n ‹_›
      · obtain rfl : n = k := by omega
        exact e.symm

/-- Add a node and a finite set of representatives there. Taking W empty
requests just the node. The enlarged selection is ancestor-closed, has
finite levels and evolves by the successor rule on a whole tail. -/
theorem enlarge_source (h : LocallyFiniteClosure T) {m : ℕ → Layer N A}
    (hm : Match T m) (e : Evolves T (source m))
    (k : ℕ) (v : N) (hv : v ∈ T.nodes k) (W : Set A) (fin : W.Finite) (hw : W ⊆ T.fiber k v) :
    ∃ F : ℕ → Slice N A, (∀ n, Valid T n (F n)) ∧
      (∀ n, Follows T n (F n) (F (n+1))) ∧ (∀ n, Included (source m n) (F n)) ∧
      v ∈ (F k).nodes ∧ W ⊆ (F k).reps v ∧ (∀ n > k, (F n).nodes = (m n).nodes) ∧
      Evolves T F := by
  classical
  obtain ⟨a,eq,mem,par⟩ := ancestors h k v hv
  let seed (n : ℕ) : Slice N A :=
    if k < n then source m n else
    ⟨(m n).nodes ∪ {a n}, fun u ↦
      (if u ∈ (m n).nodes then (m n).reps u else ∅) ∪
      (if n = k ∧ u = v then W else ∅)⟩
  have nodes (n) (u) : u ∈ (seed n).nodes ↔ u ∈ (m n).nodes ∨ (n ≤ k ∧ u = a n) := by
    by_cases lt : k < n
    · simp [seed,lt,lt.not_ge,source]
    · simp [seed,lt,le_of_not_gt lt,or_comm]
  have inc (n) : Included (source m n) (seed n) := by
    refine ⟨fun u hu ↦ (nodes n u).mpr (.inl hu), ?_⟩
    intro u hu
    by_cases lt : k < n
    · simp [seed,lt]
    · change u ∈ (m n).nodes at hu
      simp only [seed, ite_eq_right lt, ite_eq_left hu]
      exact subset_union_left
  have actual (n) : (seed n).nodes ⊆ T.nodes n := by
    intro u hu
    rcases (nodes n u).mp hu with old | ⟨le,rfl⟩
    · exact (hm.level n).valid.actual old
    · exact mem n le
  have anc (n) : ∀ u ∈ (seed (n+1)).nodes, T.parent n u ∈ (seed n).nodes := by
    intro u hu
    rw [nodes]
    rcases (nodes _ u).mp hu with old | ⟨le,rfl⟩
    · exact .inl ((hm.edge n).follows.ancestor u old)
    · exact .inr ⟨Nat.le_of_succ_le le,par n le⟩
  have good (n) (u) (hu : u ∈ (seed n).nodes) :
      ((seed n).reps u).Finite ∧ (seed n).reps u ⊆ T.fiber n u := by
    by_cases lt : k < n
    · have hu : u ∈ (m n).nodes := by simpa [seed,lt,source] using hu
      have hc := (hm.level n).valid.closed u hu
      simp only [seed,ite_eq_left lt]
      exact ⟨hc.1,hc.2.1⟩
    simp only [seed,ite_eq_right lt]
    let S := if u ∈ (m n).nodes then (m n).reps u else ∅
    obtain ⟨fl,sl⟩ : S.Finite ∧ S ⊆ T.fiber n u := by
      unfold S
      split
      · have hc := (hm.level n).valid.closed u ‹_›
        exact ⟨hc.1,hc.2.1⟩
      · exact ⟨finite_empty,empty_subset _⟩
    by_cases req : n = k ∧ u = v
    · rw [ite_eq_left req]
      obtain ⟨rfl,rfl⟩ := req
      exact ⟨fl.union fin,union_subset sl hw⟩
    · simpa [req,S] using And.intro fl sl
  have valid (n) : Valid T n (generated T seed n) := by
    refine ⟨?_,actual n,?_,generated_closed h actual anc good n⟩
    · exact (((hm.level n).valid.finite).union (finite_singleton (a n))).subset
        fun u hu ↦ ((nodes n u).mp hu).imp_right And.right
    · rintro rfl
      have root := (hm.level 0).valid.root rfl
      exact Subset.antisymm ((actual 0).trans h.zero.subset) (root.symm.subset.trans (inc 0).1)
  have fixed (n) (hn : k < n) : seed n = source m n := by simp [seed,hn]
  have hit : v ∈ (seed k).nodes := (nodes k v).mpr (.inr ⟨le_rfl,eq.symm⟩)
  refine ⟨generated T seed, valid, fun n ↦ generated_follows T seed n (anc n), ?_,
    hit, ?_, fun n hn ↦ by change (seed n).nodes = _; rw [fixed n hn], ?_⟩
  · intro n
    have sub := contains_seed T seed n
    exact ⟨(inc n).1.trans sub.1,fun u hu ↦
      ((inc n).2 u hu).trans (sub.2 u ((inc n).1 hu))⟩
  · apply Subset.trans _ ((contains_seed T seed k).2 v hit)
    simp only [seed,lt_self_iff_false,↓reduceIte,and_self]
    exact subset_union_right
  · apply generated_evolves T seed _ e inc _ (fun n ↦ (hm.edge n).follows.ancestor)
    exact (eventually_gt_atTop k).mono fun _ hn l hl ↦ fixed l (lt_of_lt_of_le hn hl)

end PeanoPunctures.Configurations
