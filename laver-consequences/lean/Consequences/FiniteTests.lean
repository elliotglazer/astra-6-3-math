import Consequences.TheoremC

/-! Finite function tables and sublists for the two exhaustive tests. -/
namespace Consequences.FiniteTests

variable {α β : Type}

/-- Tabulate every assignment to the indicated arguments. Outside the
domain the value is irrelevant. The allowed values may depend on the argument. -/
def maps [DecidableEq α] (d : β) (choices : α → List β) : List α → List (α → β)
  | [] => [fun _ ↦ d]
  | x :: xs => (choices x).flatMap fun y ↦
    (maps d choices xs).map fun g z ↦ if z = x then y else g z

theorem covers [DecidableEq α] (d : β) {choices : α → List β}
    (xs : List α) (f : α → β) (ok : ∀ x ∈ xs, f x ∈ choices x) :
    ∃ g ∈ maps d choices xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons x xs ih =>
    obtain ⟨g,mem,eq⟩ := ih fun z h ↦ ok z (List.mem_cons_of_mem _ h)
    refine ⟨_,List.mem_flatMap.mpr ⟨f x,ok _ List.mem_cons_self,
      List.mem_map.mpr ⟨g,mem,rfl⟩⟩,?_⟩
    intro z hz
    by_cases e : z = x
    · simp [e]
    simp [e,eq z ((List.mem_cons.mp hz).resolve_left e)]

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let l := subsets xs; l ++ l.map (x :: ·)

theorem mem_subsets {l s : List α} : s ∈ subsets l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    exact or_congr_right ⟨fun ⟨z,a,b⟩ ↦ ⟨z,b.symm,a⟩,fun ⟨z,b,a⟩ ↦ ⟨z,a,b.symm⟩⟩

end Consequences.FiniteTests
