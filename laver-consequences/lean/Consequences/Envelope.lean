import Consequences.Conditional
import Consequences.Intervals

/-! # The envelope of least evidence costs, including false premises -/

namespace Consequences.Game.Conditional

variable {R : Type} {Q : Requests R} {S : Premises R} {L limit : Nat}

def Genuine (S : Premises R) (r : R) :=
  ∀ j, j < S.count r → ∀ w, w.length = S.arity r j → S.holds r j w

def Evidence (Q : Requests R) (S : Premises R) (r : R) (i a : Nat) :=
  (∃ v, Fits a (Q.replies r) v ∧ Q.matrix r [i] v []) ∨
  (∃ j, j < S.count r ∧ ∃ w, Fits a (S.arity r j) w ∧ ¬ S.holds r j w)

structure Simple (Q : Requests R) (r : R) : Prop where
  inputs : Q.inputs r = 1
  tests : Q.tests r = 0

/-- The costs are characterized without deciding whether premises hold. -/
structure Costs (Q : Requests R) (S : Premises R) (D : List R) (c : R → Nat → Nat) : Prop where
  simple : ∀ r ∈ D, Simple Q r
  least : ∀ r ∈ D, ∀ i, Evidence Q S r i (c r i) ∧ ∀ a, Evidence Q S r i a → c r i ≤ a

theorem costs_exist {D : List R} (simple : ∀ r ∈ D, Simple Q r)
    (sound : ∀ r ∈ D, Genuine S r → ∀ i, ∃ v, v.length = Q.replies r ∧ Q.matrix r [i] v []) :
    ∃ c, Costs Q S D c := by
  classical
  have total (r : R) (hr : r ∈ D) (i : Nat) : ∃ a, Evidence Q S r i a := by
    by_cases g : Genuine S r
    · obtain ⟨v, len, ok⟩ := sound r hr g i
      exact ⟨peak 0 v, .inl ⟨v, ⟨len, (peak_le v).2⟩, ok⟩⟩
    unfold Genuine at g
    obtain ⟨j, h⟩ := Classical.not_forall.mp g
    obtain ⟨hj, no⟩ := Classical.not_imp.mp h
    obtain ⟨w, h⟩ := Classical.not_forall.mp no
    obtain ⟨len, bad⟩ := Classical.not_imp.mp h
    exact ⟨peak 0 w, .inr ⟨j, hj, w, ⟨len, (peak_le w).2⟩, bad⟩⟩
  refine ⟨fun r i ↦ if h : r ∈ D then Classical.choose (least (total r h i)) else 0,
    simple, fun r h i ↦ ?_⟩
  simp only [dite_eq_left h]
  exact Classical.choose_spec (least (total r h i))

def envelope (D : List R) (c : R → Nat → Nat) (p : Nat) :=
  ((D.flatMap fun r ↦ (List.range (p+1)).map (c r))).foldr max (p+1)

private theorem at_max (l : List Nat) (p : Nat) :
    (p ≤ l.foldr max p ∧ ∀ x ∈ l, x ≤ l.foldr max p) ∧
      (l.foldr max p = p ∨ l.foldr max p ∈ l) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨⟨by omega, fun y h ↦ ?_⟩, ?_⟩
    · rcases h with rfl | mem
      · omega
      have := ih.1.2 y mem
      omega
    by_cases e : x ≤ xs.foldr max p
    · rw [Nat.max_eq_right e]; exact ih.2.imp_right Or.inr
    exact .inr (.inl (Nat.max_eq_left (by omega)))

variable {D : List R} {c : R → Nat → Nat}

theorem envelope_spec (D : List R) (c : R → Nat → Nat) (p : Nat) :
    p < envelope D c p ∧ (∀ r ∈ D, ∀ i, i ≤ p → c r i ≤ envelope D c p) ∧
      (envelope D c p = p + 1 ∨ ∃ r ∈ D, ∃ i ≤ p, c r i = envelope D c p) := by
  unfold envelope
  have h := at_max (D.flatMap fun r ↦ (List.range (p+1)).map (c r)) (p+1)
  refine ⟨h.1.1, fun r hr i hi ↦ h.1.2 _ (List.mem_flatMap.mpr
    ⟨r, hr, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩), ?_⟩
  rcases h.2 with eq | mem
  · exact .inl eq
  obtain ⟨r, hr, hi⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, le, eq⟩ := List.mem_map.mp hi
  exact .inr ⟨r, hr, i, Nat.le_of_lt_succ (List.mem_range.mp le), eq⟩

theorem envelope_mono (D : List R) (c : R → Nat → Nat) (x y : Nat) (le : x ≤ y) :
    envelope D c x ≤ envelope D c y := by
  obtain ⟨step, lower, _⟩ := envelope_spec D c y
  rcases (envelope_spec D c x).2.2 with eq | ⟨r, hr, i, hi, eq⟩
  · omega
  exact eq ▸ lower r hr i (Nat.le_trans hi le)

theorem payload {tag p : Nat} {v : List Nat} (h : ∀ x ∈ code L tag v, x ≤ p) :
    ∀ x ∈ v, x ≤ p := fun _ hx ↦ h _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))

/-- An elementary successor request, available independently of the list D. -/
def Successor (Q : Requests R) (S : Premises R) (r : R) :=
  Simple Q r ∧ Genuine S r ∧ ∀ i v, Q.matrix r [i] v [] → i+1 ∈ v

theorem forces (h : Costs Q S D c) {r0 : R} (succ : Successor Q S r0) :
    Forces (requests Q S L) (envelope D c) limit := by
  intro p _
  have legal (r : R) (a : Simple Q r) (i : Nat) (hi : i ≤ p) :
      Legal (requests Q S L) p (r, [i]) :=
    ⟨a.inputs.symm, by simpa using hi⟩
  rcases (envelope_spec D c p).2.2 with eq | ⟨r, hr, i, hi, eq⟩
  · refine ⟨(r0, [p]), legal r0 succ.1 p (Nat.le_refl _), ?_⟩
    intro v _ check
    rcases check [] ⟨succ.1.tests.symm, by simp⟩ with ⟨u, _, rfl, ok⟩ | ⟨j,w,hj,len,_,no⟩
    · rw [eq]
      exact payload (peak_le _).2 _ (succ.2.2 p u ok)
    exact False.elim (no (succ.2.1 _ hj _ len))
  · have a := h.simple _ hr
    refine ⟨(r, [i]), legal r a _ hi, ?_⟩
    intro v _ check
    rw [← eq]
    apply (h.least _ hr i).2
    rcases check [] ⟨a.tests.symm, by simp⟩ with ⟨u,len,rfl,ok⟩ | ⟨j,w,hj,len,rfl,no⟩
    · exact .inl ⟨u, ⟨len, payload (peak_le _).2⟩, ok⟩
    exact .inr ⟨j, hj, w, ⟨len, payload (peak_le _).2⟩, no⟩

/-- All genuine tail requests on the schedule hold on one common interval. -/
theorem theorem12 {b p : Nat} (w : Win (requests Q S L) limit b [] p) (hp : p < limit)
    (A : List (Ask R)) (legal : ∀ a ∈ A, Legal Q p a)
    (h : Costs Q S D c) {r0 : R} (succ : Successor Q S r0)
    (pos : 0 < L) (cost : A.length + L ≤ b)
    (tail : Ask R → Nat → Prop)
    (meaning : ∀ a ∈ A, Q.tests a.1 = 1 ∧
      ∀ v z, (∀ x ∈ v, x < z) → Q.matrix a.1 a.2 v [z] → tail a z) :
    ∃ M, p ≤ M ∧ M < endpoint (envelope D c) M L ∧ endpoint (envelope D c) M L < limit ∧
      ∀ a ∈ A, Genuine S a.1 → ∀ z, M < z → z ≤ endpoint (envelope D c) M L → tail a z := by
  obtain ⟨M, lo, hi, top, all⟩ := common_interval w hp A legal (forces h succ)
    (envelope_mono D c) (fun x ↦ (envelope_spec D c x).1) pos cost
    (fun a z ↦ Genuine S a.1 → tail a z) (by
      intro a ha v _ z vz check gen
      rcases check [z] ⟨(meaning a ha).1.symm, by simp⟩ with
        ⟨u, _, rfl, ok⟩ | ⟨j,w,hj,len,_,no⟩
      · exact (meaning a ha).2 u z (fun _ hx ↦
          vz _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) ok
      exact False.elim (no (gen _ hj _ len)))
  exact ⟨M, lo, hi, top, fun a ha gen z l u ↦ all a ha z l u gen⟩

end Consequences.Game.Conditional
