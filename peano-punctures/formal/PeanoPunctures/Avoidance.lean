import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Tactic.Linarith

/-!
# Cantor avoidance for a countable family of dense open relations

At each level shrink the finitely many ordered rectangles independently.
Using the next level's closure to place a limit in an open box avoids
having to require any of the original relations to be closed.
-/

open Set Filter Metric Topology Function

namespace PeanoPunctures.Avoidance

variable {X : Type*} [MetricSpace X]

private abbrev Box (X : Type*) [MetricSpace X] :=
  {U : Set X // IsOpen U ∧ U.Nonempty}

/-- Shrinking the two factors separately is legitimate precisely because
the two indices differ. Other constraints are preserved by inclusion. -/
private theorem rectangles {ι : Type*} (U : ι → Box X) (D : Set (X × X))
    (ho : IsOpen D) (hd : Dense D) (s : Finset (ι × ι)) :
    ∃ V : ι → Box X, (∀ i, (V i).val ⊆ (U i).val) ∧
      ∀ a ∈ s, a.1 ≠ a.2 → (V a.1).val ×ˢ (V a.2).val ⊆ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, fun _ ↦ Subset.rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨V, hv, h⟩ := ih
    obtain ⟨i,j⟩ := a
    by_cases he : i = j
    · refine ⟨V, hv, ?_⟩
      intro a ha ne
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (ne he).elim
      · exact h a ha ne
    obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hxy⟩ := hd.inter_open_nonempty _
      ((V i).property.1.prod (V j).property.1) ((V i).property.2.prod (V j).property.2)
    obtain ⟨P, hp, Q, hq, sub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds (x := (x,y)) hxy)
    obtain ⟨A, ha, oa, xa⟩ := _root_.mem_nhds_iff.mp (inter_mem hp ((V i).property.1.mem_nhds hx))
    obtain ⟨B, hb, ob, yb⟩ := _root_.mem_nhds_iff.mp (inter_mem hq ((V j).property.1.mem_nhds hy))
    let W (k : ι) : Box X := if k = i then ⟨A, oa, x, xa⟩ else
      if k = j then ⟨B, ob, y, yb⟩ else V k
    have hw (k : ι) : (W k).val ⊆ (V k).val := by
      by_cases ki : k = i
      · subst k
        simpa [W] using ha.trans inter_subset_right
      by_cases kj : k = j
      · subst k
        simpa [W, Ne.symm he] using hb.trans inter_subset_right
      simp [W, ki, kj]
    refine ⟨W, fun k ↦ (hw k).trans (hv k), ?_⟩
    intro a ha' ne
    rcases Finset.mem_insert.mp ha' with rfl | ha'
    · have t := (Set.prod_mono (ha.trans inter_subset_left) (hb.trans inter_subset_left)).trans sub
      simpa [W, Ne.symm he] using t
    · exact (Set.prod_mono (hw _) (hw _)).trans (h a ha' ne)

private theorem shrink (U : Box X) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Box X, closure V.val ⊆ U.val ∧ ∀ x ∈ V.val, ∀ y ∈ V.val, dist x y < ε := by
  obtain ⟨z,hz⟩ := U.property.2
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (U.property.1.mem_nhds hz)
  let t := min (r/2) (ε/2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos he)
  refine ⟨⟨ball z t, isOpen_ball, z, mem_ball_self ht⟩,
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball
      ((min_le_left _ _).trans_lt (half_lt_self hr))).trans h), ?_⟩
  intro x hx y hy
  have h₁ := (mem_ball.mp hx).trans_le (min_le_right _ _)
  have h₂ := (mem_ball.mp hy).trans_le (min_le_right _ _)
  linarith [dist_triangle x z y, dist_comm y z]

private abbrev Word (n : ℕ) := Fin n → Bool

private def Step (D : ℕ → Set (X × X)) (n : ℕ)
    (U : Word n → Box X) (V : Word (n+1) → Box X) : Prop :=
  (∀ i, closure (V i).val ⊆ (U (fun k ↦ i k.castSucc)).val) ∧
  (∀ i, ∀ x ∈ (V i).val, ∀ y ∈ (V i).val, dist x y < 1 / ((n : ℝ) + 1)) ∧
  ∀ i j, i ≠ j → ∀ k ≤ n, (V i).val ×ˢ (V j).val ⊆ D k

private theorem next (D : ℕ → Set (X × X)) (ho : ∀ n, IsOpen (D n))
    (hd : ∀ n, Dense (D n)) (n : ℕ) (U : Word n → Box X) :
    ∃ V, Step D n U V := by
  classical
  have aux (n : ℕ) : IsOpen (⋂ k ≤ n, D k) ∧ Dense (⋂ k ≤ n, D k) := by
    induction n with
    | zero => simpa using And.intro (ho 0) (hd 0)
    | succ n ih =>
      rw [Set.biInter_le_succ]
      exact ⟨ih.1.inter (ho _), ih.2.inter_of_isOpen_left (hd _) ih.1⟩
  obtain ⟨o,d⟩ := aux n
  obtain ⟨W, hw, hw'⟩ := rectangles (fun i : Word (n+1) ↦ U (fun k ↦ i k.castSucc))
    _ o d Finset.univ
  choose V hv hsmall using fun i ↦ shrink (W i) (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨V, fun i ↦ (hv i).trans (hw i), hsmall, fun i j ne k hk ↦ ?_⟩
  have sub (i) := subset_closure.trans (hv i)
  exact ((Set.prod_mono (sub i) (sub j)).trans (hw' (i,j) (Finset.mem_univ _) ne)).trans
    (iInter₂_subset k hk)

private def word (x : ℕ → Bool) (n : ℕ) : Word n := fun i ↦ x i.val

/-- A continuous parametrization avoiding all forbidden pairs. When the
diagonal is forbidden, the parametrization is injective. -/
theorem cantor [CompactSpace X] {U₀ : Set X} (o : IsOpen U₀) (hn : U₀.Nonempty)
    (D : ℕ → Set (X × X))
    (ho : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n)) :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ range f ⊆ U₀ ∧ ∀ x y, x ≠ y → ∀ k, (f x, f y) ∈ D k := by
  classical
  choose grow ok using next D ho hd
  let L : ∀ n, Word n → Box X := Nat.rec (motive := fun n ↦ Word n → Box X)
    (fun _ ↦ ⟨U₀, o, hn⟩) grow
  have step (n : ℕ) : Step D n (L n) (L (n+1)) := ok n (L n)
  let U (x : ℕ → Bool) (n : ℕ) := (L n (word x n)).val
  have nested (x : ℕ → Bool) (n : ℕ) : closure (U x (n+1)) ⊆ U x n :=
    (step n).1 (word x (n+1))
  have along (x : ℕ → Bool) : ∃ p, ∀ n, p ∈ U x n := by
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ closure (U x n)) (fun n ↦ (nested x n).trans subset_closure)
      (fun n ↦ (L n (word x n)).property.2.mono subset_closure)
      isClosed_closure.isCompact (fun _ ↦ isClosed_closure)
    exact ⟨p, fun n ↦ nested x n (mem_iInter.mp hp (n+1))⟩
  choose f hf using along
  refine ⟨f, continuous_iff_continuousAt.mpr ?_, range_subset_iff.mpr (fun x ↦ hf x 0), ?_⟩
  · intro x
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    have eq : ∀ᶠ y in 𝓝 x, word y (n+1) = word x (n+1) := by
      have c : Continuous (fun y ↦ word y (n+1)) :=
        continuous_pi fun i ↦ continuous_apply i.val
      exact c.continuousAt.preimage_mem_nhds (isOpen_discrete _ |>.mem_nhds (mem_singleton _))
    filter_upwards [eq] with y hy
    have h := hf y (n+1)
    unfold U at h
    rw [hy] at h
    exact ((step n).2.1 _ _ h _ (hf x (n+1))).trans hn
  · intro x y ne k
    obtain ⟨m,hm⟩ : ∃ m, x m ≠ y m := by
      by_contra! h
      exact ne (funext h)
    let n := max m k
    have diff : word x (n+1) ≠ word y (n+1) :=
      fun h ↦ hm (congrFun h ⟨m, Nat.lt_succ_of_le (le_max_left _ _)⟩)
    exact (step n).2.2 _ _ diff k (le_max_right _ _) ⟨hf x (n+1), hf y (n+1)⟩

end PeanoPunctures.Avoidance
