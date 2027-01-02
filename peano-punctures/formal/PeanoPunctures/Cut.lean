import PeanoPunctures.Configurations

/-!
# Finite extension at one cut and simultaneous gluing

The map on each level covers all retained nodes at that depth. A single
application of finite extension therefore sees the entire shared prefix.
No edge out of the terminal level is tested in the finite subconfiguration.
-/

namespace PeanoPunctures.Configurations

variable {N A : Type*} {T : Tree N A}

/-- Agreement is symmetric when the source selection is unchanged. -/
theorem Extends.reverse {r s : Layer N A} (e : Extends r s)
    (same : s.toSlice = r.toSlice) : Extends s r := by
  have nodes : s.nodes = r.nodes := congrArg Slice.nodes same
  have reps : s.reps = r.reps := congrArg Slice.reps same
  exact ⟨⟨nodes.subset, fun u _ ↦ (congrFun reps u).subset⟩,
    fun _ hu ↦ (e.nodes (nodes.subset hu)).symm,
    fun u hu _ hx ↦ (e.reps u (nodes.subset hu) ((congrFun reps u).subset hx)).symm⟩

structure ClosedThrough (T : Tree N A) (L : ℕ) (F : ℕ → Slice N A) : Prop where
  valid : ∀ n ≤ L, Valid T n (F n)
  follows : ∀ n < L, Follows T n (F n) (F (n+1))

structure MatchedThrough (T : Tree N A) (L : ℕ) (m : ℕ → Layer N A) : Prop where
  level : ∀ n ≤ L, Matched T n (m n)
  edge : ∀ n < L, Edge T n (m n) (m (n+1))

structure Match (T : Tree N A) (m : ℕ → Layer N A) : Prop where
  level : ∀ n, Matched T n (m n)
  edge : ∀ n, Edge T n (m n) (m (n+1))

theorem MatchedThrough.closed {L : ℕ} {m : ℕ → Layer N A} (h : MatchedThrough T L m) :
    ClosedThrough T L (fun n ↦ (m n).toSlice) :=
  ⟨fun n hn ↦ (h.level n hn).valid, fun n hn ↦ (h.edge n hn).follows⟩

/-- The finite extension property from the configuration construction.
All levels above L are ignored in both the premise and the conclusion. -/
def FiniteExtension (T : Tree N A) : Prop :=
  ∀ (L : ℕ) (E : ℕ → Layer N A) (F : ℕ → Slice N A),
    MatchedThrough T L E → ClosedThrough T L F →
    (∀ n ≤ L, Included (E n).toSlice (F n)) →
    ∃ H, MatchedThrough T L H ∧
      ∀ n ≤ L, (H n).toSlice = F n ∧ Extends (E n) (H n)

/-- A terminal replacement keeps the entire old prefix strictly below L.
The replacement can add representatives, but no new terminal nodes. -/
theorem Match.terminal {old tail : ℕ → Layer N A} (h : Match T old) {L : ℕ}
    (valid : Matched T L (tail L)) (e : Extends (old L) (tail L))
    (same : (tail L).nodes = (old L).nodes) :
    MatchedThrough T L (fun n ↦ if n < L then old n else tail n) := by
  constructor
  · intro n hn
    by_cases lt : n < L
    · simpa only [ite_eq_left lt] using h.level n
    · obtain rfl := le_antisymm hn (le_of_not_gt lt)
      simpa using valid
  · intro n hn
    rw [ite_eq_left hn]
    split
    · exact h.edge n
    · have eq : n+1 = L := by omega
      subst L
      exact (h.edge n).enlarge T e same

/-- Paste a finite solution to the prescribed infinite tail. Agreement on
the entire cut suffices for the edge from L to L+1. -/
theorem MatchedThrough.glue {L : ℕ} {H tail : ℕ → Layer N A} (h : MatchedThrough T L H)
    (agree : Extends (tail L) (H L)) (same : (H L).toSlice = (tail L).toSlice)
    (levels : ∀ n ≥ L, Matched T n (tail n))
    (edges : ∀ n ≥ L, Edge T n (tail n) (tail (n+1))) :
    Match T (fun n ↦ if n ≤ L then H n else tail n) := by
  constructor
  · intro n
    split
    · exact h.level n ‹_›
    · exact levels n (by omega)
  · intro n
    rcases lt_trichotomy n L with lt | rfl | gt
    · simp only [ite_eq_left lt.le, ite_eq_left (Nat.succ_le_of_lt lt), h.edge n lt]
    · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self n)]
      exact (edges n le_rfl).restrict_parent T (agree.reverse same) same.symm
    · rw [ite_eq_right gt.not_ge, ite_eq_right (by omega : ¬ n+1 ≤ L)]
      exact edges n gt.le

/-- The extension step in Lemma 12. F is the enlarged source. At and
above the cut the prescribed maps have exactly that source. Below the cut
the one finite extension determines all new images, including images at
nodes shared by several paths. -/
theorem extend_at_cut (ext : FiniteExtension T) {old tail : ℕ → Layer N A}
    (h : Match T old) (F : ℕ → Slice N A) (L : ℕ)
    (closed : ClosedThrough T L F)
    (inc : ∀ n < L, Included (old n).toSlice (F n))
    (same : (tail L).nodes = (old L).nodes)
    (dom : ∀ n ≥ L, (tail n).toSlice = F n)
    (agree : ∀ n ≥ L, Extends (old n) (tail n))
    (levels : ∀ n ≥ L, Matched T n (tail n))
    (edges : ∀ n ≥ L, Edge T n (tail n) (tail (n+1))) :
    ∃ m, Match T m ∧ (∀ n, (m n).toSlice = F n) ∧
      (∀ n, Extends (old n) (m n)) ∧ ∀ n ≥ L, Extends (tail n) (m n) := by
  let E (n : ℕ) := if n < L then old n else tail n
  have he := h.terminal (levels L le_rfl) (agree L le_rfl) same
  have sub (n : ℕ) (hn : n ≤ L) : Included (E n).toSlice (F n) := by
    rcases hn.eq_or_lt with rfl | lt
    · rw [← dom n le_rfl]
      simpa [E] using (Extends.refl (tail n)).dom
    · simpa [E,lt] using inc n lt
  obtain ⟨H,hm,hh⟩ := ext L E F he closed sub
  have cut : Extends (tail L) (H L) := by simpa [E] using (hh L le_rfl).2
  have eq := (hh L le_rfl).1.trans (dom L le_rfl).symm
  refine ⟨_, hm.glue cut eq levels edges, ?_, ?_, ?_⟩
  · intro n
    split
    · exact (hh n ‹_›).1
    · exact dom n (by omega)
  · intro n
    split
    · rename_i hn
      rcases hn.eq_or_lt with rfl | lt
      · exact (agree n le_rfl).trans cut
      · simpa [E,lt] using (hh n lt.le).2
    · exact agree n (by omega)
  · intro n hn
    rcases hn.eq_or_lt with rfl | gt
    · simpa using cut
    · rw [ite_eq_right gt.not_ge]
      exact Extends.refl _

end PeanoPunctures.Configurations
