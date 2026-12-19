import Std

/-!
# Finite simple graphs and branch-set minors

Vertices are natural numbers below the order. A branch set is connected if a predicate
propagating along internal edges propagates from any vertex to every other vertex.
-/

namespace Consequences

structure Graph where
  order : Nat
  adj : Nat → Nat → Prop
  symm : ∀ {i j}, adj i j → adj j i
  ends : ∀ {i j}, adj i j → i < order ∧ i ≠ j

namespace Graph

variable {G H K : Graph}

def Connected (H : Graph) (S : Nat → Prop) : Prop :=
  ∀ P : Nat → Prop, (∀ u v, S u → S v → H.adj u v → P u → P v) →
    ∀ u v, S u → S v → P u → P v

/-- Branch sets are nonempty exactly for the vertices of the source. -/
structure Model (G H : Graph) where
  branch : Nat → Nat → Prop
  inhabited : ∀ i, i < G.order → ∃ v, branch i v
  valid : ∀ {i v}, branch i v → i < G.order ∧ v < H.order
  disjoint : ∀ {i j v}, branch i v → branch j v → i = j
  connected : ∀ i, H.Connected (branch i)
  link : ∀ {i j}, G.adj i j → ∃ u v, branch i u ∧ branch j v ∧ H.adj u v

def Minor (G H : Graph) : Prop := Nonempty (Model G H)

theorem Minor.refl (G : Graph) : G.Minor G := by
  refine ⟨⟨fun i v ↦ i < G.order ∧ i = v, fun i hi ↦ ⟨i, hi, rfl⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro i _ ⟨hi, rfl⟩
    exact ⟨hi, hi⟩
  · exact fun a b ↦ a.2.trans b.2.symm
  · rintro i P _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h
    exact h
  · intro i j h
    exact ⟨i, j, ⟨(G.ends h).1, rfl⟩, ⟨(G.ends (G.symm h)).1, rfl⟩, h⟩

/-- Replace each vertex in the first model by its entire branch set in the second. -/
def Model.comp (a : Model G H) (b : Model H K) : Model G K where
  branch i v := ∃ x, a.branch i x ∧ b.branch x v
  inhabited i hi := by
    obtain ⟨x, hx⟩ := a.inhabited i hi
    obtain ⟨v, hv⟩ := b.inhabited x (a.valid hx).2
    exact ⟨v, x, hx, hv⟩
  valid := by
    rintro i v ⟨x, hx, hv⟩
    exact ⟨(a.valid hx).1, (b.valid hv).2⟩
  disjoint := by
    rintro i j v ⟨x, hx, hv⟩ ⟨y, hy, hw⟩
    have := b.disjoint hv hw
    subst y
    exact a.disjoint hx hy
  connected i := by
    rintro P step u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩ pu
    let Q := fun z ↦ ∀ w, b.branch z w → P w
    have fill (z) (hz : a.branch i z) (w) (hw : b.branch z w) (pw : P w) : Q z :=
      fun r hr ↦ b.connected z P (fun s t hs ht ↦
        step s t ⟨z, hz, hs⟩ ⟨z, hz, ht⟩) w r hw hr pw
    have move : ∀ r s, a.branch i r → a.branch i s → H.adj r s → Q r → Q s := by
      intro r s hr hs e qr
      obtain ⟨j, k, hj, hk, jk⟩ := b.link e
      exact fill s hs k hk (step j k ⟨r, hr, hj⟩ ⟨s, hs, hk⟩ jk (qr j hj))
    exact a.connected i Q move x y hx hy (fill x hx u hu pu) v hv
  link := by
    intro i j h
    obtain ⟨x, y, hx, hy, e⟩ := a.link h
    obtain ⟨u, v, hu, hv, uv⟩ := b.link e
    exact ⟨u, v, ⟨x, hx, hu⟩, ⟨y, hy, hv⟩, uv⟩

theorem Minor.trans (a : G.Minor H) (b : H.Minor K) : G.Minor K := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact ⟨a.comp b⟩

theorem Minor.order_le (a : G.Minor H) : G.order ≤ H.order := by
  obtain ⟨a⟩ := a
  let w (i : Fin G.order) := Classical.choose (a.inhabited i i.isLt)
  have hw (i : Fin G.order) : a.branch i (w i) := Classical.choose_spec (a.inhabited i i.isLt)
  have nodup : ((List.finRange G.order).map w).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun {i j} ne (he : w i = w j) ↦
      ne (Fin.ext (a.disjoint (hw i) (he.symm ▸ hw j)))
  have sub : (List.finRange G.order).map w ⊆ List.range H.order := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (a.valid (hw i)).2
  simpa using nodup.length_le_of_subset sub

/-- A graph with no edges embeds as singleton branch sets whenever the order fits. -/
theorem edgeless_minor (noEdge : ∀ i j, ¬ G.adj i j) (le : G.order ≤ H.order) : G.Minor H := by
  refine ⟨⟨fun i v ↦ i < G.order ∧ i = v, fun i hi ↦ ⟨i, hi, rfl⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro i _ ⟨hi, rfl⟩
    exact ⟨hi, Nat.lt_of_lt_of_le hi le⟩
  · exact fun a b ↦ a.2.trans b.2.symm
  · rintro i P _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ h
    exact h
  · exact fun e ↦ False.elim (noEdge _ _ e)

def emptyEdges (n : Nat) : Graph where
  order := n
  adj _ _ := False
  symm := id
  ends := False.elim

/-- Add a universal vertex at index G.order, then isolated vertices up to order n. -/
def pad (G : Graph) (n : Nat) : Graph where
  order := max (G.order + 1) n
  adj i j := G.adj i j ∨ (i = G.order ∧ j < G.order) ∨ (j = G.order ∧ i < G.order)
  symm := by
    rintro i j (h | h | h)
    · exact .inl (G.symm h)
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  ends := by
    rintro i j (h | h | h)
    · obtain ⟨_, _⟩ := G.ends h
      omega
    · omega
    · omega

theorem pad_order {n : Nat} (h : G.order < n) : (G.pad n).order = n :=
  Nat.max_eq_right h

theorem pad_end {m i j : Nat} (e : (G.pad m).adj i j) : i ≤ G.order := by
  rcases e with h | h | h
  · exact Nat.le_of_lt (G.ends h).1
  · omega
  · omega

/-- A branch set incident with an edge cannot use a host isolate. -/
theorem Model.no_isolates {n i j u : Nat} (a : Model G (H.pad n))
    (e : G.adj i j) (hu : a.branch i u) : u ≤ H.order := by
  obtain ⟨v, w, hv, _, edge⟩ := a.link e
  exact a.connected i (fun z ↦ z ≤ H.order)
    (fun _ _ _ _ xy _ ↦ pad_end ((H.pad n).symm xy)) v u hv hu (pad_end edge)

/-- Lemma 19. Padding may include isolated vertices on either side, including for
the empty graph. Replace any branch using the host apex by the source apex branch. -/
theorem reflect_pad {m n : Nat} (h : (G.pad m).Minor (H.pad n)) : G.Minor H := by
  classical
  by_cases zero : G.order = 0
  · exact edgeless_minor (fun _ _ e ↦ by have := (G.ends e).1; omega) (by omega)
  obtain ⟨a⟩ := h
  let f i := if a.branch i H.order then G.order else i
  have choice (i) : f i = G.order ∨ f i = i := by unfold f; split <;> simp
  have inj {i j} (hi : i < G.order) (hj : j < G.order) (eq : f i = f j) : i = j := by
    unfold f at eq
    split at eq <;> split at eq <;> first | omega | exact a.disjoint (by assumption) (by assumption)
  have old {i u} (hi : i < G.order) (hu : a.branch (f i) u) : u < H.order := by
    have near : ∃ j, (G.pad m).adj (f i) j := by
      rcases choice i with h | h
      · exact ⟨0, .inr (.inl ⟨h, by omega⟩)⟩
      · exact ⟨G.order, .inr (.inr ⟨rfl, by omega⟩)⟩
    obtain ⟨j, e⟩ := near
    have le := a.no_isolates e hu
    apply Nat.lt_of_le_of_ne le
    intro he
    subst u
    unfold f at hu
    split at hu
    · rename_i ha
      have := a.disjoint ha hu
      omega
    · contradiction
  have back {i j u v} (hi : i < G.order) (hj : j < G.order)
      (hu : a.branch (f i) u) (hv : a.branch (f j) v) (e : (H.pad n).adj u v) :
      H.adj u v := by
    have := old hi hu
    have := old hj hv
    rcases e with e | e | e <;> first | exact e | omega
  refine ⟨⟨fun i u ↦ i < G.order ∧ a.branch (f i) u, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have := choice i
    obtain ⟨v, hv⟩ := a.inhabited (f i) (by change f i < max _ _; omega)
    exact ⟨v, hi, hv⟩
  · exact fun h ↦ ⟨h.1, old h.1 h.2⟩
  · exact fun h k ↦ inj h.1 k.1 (a.disjoint h.2 k.2)
  · rintro i P step u v ⟨hi, hu⟩ ⟨_, hv⟩ pu
    exact a.connected (f i) P (fun s t hs ht e ↦
      step s t ⟨hi, hs⟩ ⟨hi, ht⟩ (back hi hi hs ht e)) u v hu hv pu
  · intro i j e
    obtain ⟨hi, ne⟩ := G.ends e
    have hj := (G.ends (G.symm e)).1
    have link : (G.pad m).adj (f i) (f j) := by
      have diff : f i ≠ f j := fun he ↦ ne (inj hi hj he)
      rcases choice i with ai | ai <;> rcases choice j with aj | aj
      · omega
      · exact .inr (.inl ⟨ai, by omega⟩)
      · exact .inr (.inr ⟨aj, by omega⟩)
      · rw [ai, aj]; exact .inl e
    obtain ⟨u, v, hu, hv, uv⟩ := a.link link
    exact ⟨u, v, ⟨hi, hu⟩, ⟨hj, hv⟩, back hi hj hu hv uv⟩

end Graph
end Consequences
