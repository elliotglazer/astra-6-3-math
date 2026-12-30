import Period32.Compare

/-! The single obstruction is sufficient through thirteen leaves. -/
namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

namespace Search

/-- Exact new layer, omitting the generator and the two-leaf term.
Order the two sizes to halve the search. -/
def layer (n : Nat) :=
  (List.range (n+3)).all fun i ↦
    if 2 ≤ i ∧ 2*i ≤ n+2 then
      (Check.trees (n+3) i).all fun a ↦
        (Check.trees (n+3) (n+2-i)).all (comparePair n a)
    else true

theorem eight : layer 4 = true := by decide +kernel
theorem nine : layer 5 = true := by decide +kernel
theorem ten : layer 6 = true := by decide +kernel
theorem eleven : layer 7 = true := by decide +kernel
theorem twelve : layer 8 = true := by decide +kernel
theorem thirteen : layer 9 = true := by decide +kernel

private theorem ordered {a b : LDTerm} {n d : Nat} (prev : Stage n) (live : Live (n+1) d)
    (big : 9 ≤ d) (tested : layer n = true)
    (le : leaves a ≤ leaves b) (cost : leaves a + leaves b = n+1+3)
    (eq : val d a = val d b) : Valid a b := by
  by_cases h : 2 ≤ nodes a
  · apply sound prev live big cost.le _ eq
    unfold leaves at le cost
    have chk := List.all_eq_true.mp tested (nodes a) (List.mem_range.mpr (by omega))
    rw [if_pos (by omega : 2 ≤ nodes a ∧ 2 * nodes a ≤ n+2)] at chk
    have ch := List.all_eq_true.mp chk a (Check.mem _ _ (by omega))
    rw [show n+2-nodes a = nodes b by omega] at ch
    exact List.all_eq_true.mp ch b (Check.mem _ _ (by omega))
  cases a with
  | gen =>
    cases b with
    | gen => exact fun _ _ _ _ ↦ rfl
    | app b c =>
      simp only [leaves,nodes] at cost
      exact (notGen live (by omega) eq.symm).elim
  | app u v =>
    cases u <;> cases v <;> simp only [nodes] at h
    · cases b with
      | gen => simp [leaves,nodes] at le
      | app b c => exact smallLeft prev live cost.le eq
    all_goals omega

theorem step {n : Nat} (lo : 4 ≤ n) (prev : Stage n) (checked : layer n = true) :
    Stage (n+1) := by
  intro d live a b fit eq
  by_cases old : leaves a + leaves b ≤ n+3
  · exact prev d live.down a b old eq
  have big : 9 ≤ d := by
    have nz : Live 4 d := live.protect ((comb_depth 4).le.trans (by omega))
    have nine : ∀ {e}, d ≤ e → Live 4 d → Live 4 e := fun le h ↦ persists le h
    apply Nat.le_of_not_gt
    intro lt
    have hit := (fourth 9).mp (nine lt.le nz)
    exact (single (tables 9)).mpr hit (LowProducts.v1_16 (tables 9))
  rcases Nat.le_total (leaves a) (leaves b) with le|le
  · exact ordered prev live big checked le (by omega) eq
  · exact fun X op ld x ↦ (ordered prev live big checked le (by omega) eq.symm X op ld x).symm

end Search

theorem stageFour : Stage 4 := fun d live ↦ (seven_iff d).mpr ((fourth d).mp live)
theorem stageFive : Stage 5 := Search.step (by decide) stageFour Search.eight
theorem stageSix : Stage 6 := Search.step (by decide) stageFive Search.nine
theorem stageSeven : Stage 7 := Search.step (by decide) stageSix Search.ten
theorem stageEight : Stage 8 := Search.step (by decide) stageSeven Search.eleven
theorem stageNine : Stage 9 := Search.step (by decide) stageEight Search.twelve
theorem stageTen : Stage 10 := Search.step (by decide) stageNine Search.thirteen

theorem stage_iff {n d : Nat} (h : Stage n) : At d (n+3) ↔ Live n d :=
  ⟨necessary,h d⟩

end Period32.Power
