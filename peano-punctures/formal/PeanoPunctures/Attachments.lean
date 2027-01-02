import Mathlib.Topology.Connected.Basic

/-!
# Connectivity after finite deletion in the sector construction

Theorem 2.4 attaches each carpet sector to the base along a nondegenerate arc.
For connectivity, the only property of the arc we need is that it is infinite.
The argument allows arbitrary intersections between sectors, including a shared apex.
-/

open Set

namespace PeanoPunctures

variable {X : Type*} [TopologicalSpace X] {s f : Set X}

/-- Puncturing any connected relatively open subset leaves it preconnected.
We write relatively open subsets as intersections with ambient open sets. -/
def NoLocalCuts (s : Set X) : Prop :=
  ∀ u : Set X, IsOpen u → IsConnected (s ∩ u) →
    ∀ x ∈ s ∩ u, IsPreconnected ((s ∩ u) \ {x})

variable [T1Space X]

/-- The remaining part is relatively open at every stage, so we can iterate
the single-point hypothesis. Infinitude keeps the remainder nonempty. -/
theorem NoLocalCuts.connected_sdiff (h : NoLocalCuts s) (hc : IsConnected s)
    (hi : s.Infinite) (hf : f.Finite) : IsConnected (s \ f) := by
  induction f, hf using Set.Finite.induction_on with
  | empty => simpa using hc
  | @insert x f _ hf ih =>
    have he : s \ insert x f = (s \ f) \ {x} := by
      ext y
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [he]
    by_cases hx : x ∈ s \ f
    · refine ⟨((hi.sdiff hf).sdiff (finite_singleton x)).nonempty, ?_⟩
      exact h _ hf.isClosed.isOpen_compl ih x hx
    · rwa [sdiff_singleton_eq_self hx]

/-- A base and arbitrarily many sectors with no local cuts stay connected after
any finite deletion, provided each sector meets the base in infinitely many points. -/
theorem connected_attachments_sdiff {ι : Type*} (piece : ι → Set X)
    (hc : IsConnected s) (hi : s.Infinite) (h : NoLocalCuts s)
    (pc : ∀ i, IsConnected (piece i)) (hp : ∀ i, NoLocalCuts (piece i))
    (seam : ∀ i, (s ∩ piece i).Infinite) (hf : f.Finite) :
    IsConnected ((s ∪ ⋃ i, piece i) \ f) := by
  have hb := h.connected_sdiff hc hi hf
  have sub : s \ f ⊆ (s ∪ ⋃ i, piece i) \ f :=
    fun _ hx ↦ ⟨Or.inl hx.1, hx.2⟩
  obtain ⟨x, hx⟩ := hb.nonempty
  refine ⟨⟨x, sub hx⟩, isPreconnected_of_forall x ?_⟩
  rintro y ⟨hy | hy, hyf⟩
  · exact ⟨_, sub, hx, ⟨hy, hyf⟩, hb.isPreconnected⟩
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
  obtain ⟨z, ⟨hz, hzi⟩, hzf⟩ := ((seam i).sdiff hf).nonempty
  have hpi := (hp i).connected_sdiff (pc i) ((seam i).mono inter_subset_right) hf
  have hmeet : ((s \ f) ∩ (piece i \ f)).Nonempty := ⟨z, ⟨hz, hzf⟩, hzi, hzf⟩
  have hjoin := IsConnected.union hmeet hb hpi
  exact ⟨(s \ f) ∪ (piece i \ f), union_subset sub (fun _ hw ↦ ⟨Or.inr (mem_iUnion.mpr ⟨i, hw.1⟩), hw.2⟩),
    Or.inl hx, Or.inr ⟨hyi, hyf⟩, hjoin.isPreconnected⟩

end PeanoPunctures
