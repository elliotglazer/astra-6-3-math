import Period32.Stage
import Period32.Fifteen
import Period32.Exceptions

/-! All equations through fifteen occurrences of the generator. -/
namespace Period32.Power
open Q5Bounds LDTerm
open private same same_iff from Period32.Seven

namespace Fifteen
variable {a b : LDTerm} {d : Nat}

theorem cover (lo : 2 ≤ nodes a) (le : leaves a ≤ leaves b)
    (cost : leaves a + leaves b = 15) : covered (nodes a) a b = true := by
  unfold leaves at le cost
  have h : block (nodes a) = true := by
    have h : nodes a = 2 ∨ nodes a = 3 ∨ nodes a = 4 ∨ nodes a = 5 ∨ nodes a = 6 := by omega
    rcases h with h|h|h|h|h <;> rw [h]
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
  unfold block at h
  have f := List.all_eq_true.mp h a (Check.mem _ _ (by omega))
  rw [show 13 - nodes a = nodes b by omega] at f
  exact List.all_eq_true.mp f b (Check.mem _ _ (by omega))

theorem ordered (live : Live 12 d) (le : leaves a ≤ leaves b)
    (cost : leaves a + leaves b = 15) (e : val d a = val d b) : Valid a b := by
  by_cases lo : 2 ≤ nodes a
  · have ok := cover lo le cost
    have big : 9 ≤ d := by have := depthBound live; omega
    simp only [covered,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,same_iff] at ok
    rcases ok with (diff|⟨⟨u,v⟩,mem,rfl,rfl⟩)|h
    · have eq := liftEquality big e
      change val 9 a = val 9 b at eq
      rw [Search.sample_eq,Search.sample_eq] at eq
      simp [eq] at diff
    · exact residual live (by unfold leaves at le cost; omega) mem e
    · exact Search.sound stageEleven live big cost.le h e
  obtain ⟨i,rfl⟩ : ∃ i, a = LDTerm.numeral i := by
    cases a with
    | gen => exact ⟨0,rfl⟩
    | app a b =>
      cases a <;> cases b <;> simp only [nodes] at lo
      · exact ⟨1,rfl⟩
      all_goals omega
  have eq := Initial.short live (i:=i) (t:=b)
    (by simp only [leaves,Initial.nodes_L] at cost; omega) e.symm
  subst b
  exact fun _ _ _ _ ↦ rfl

end Fifteen

theorem stageTwelve : Stage 12 := by
  intro d live a b fit eq
  by_cases old : leaves a + leaves b ≤ 14
  · exact stageEleven d live.down a b old eq
  rcases Nat.le_total (leaves a) (leaves b) with le|le
  · exact Fifteen.ordered live le (by omega) eq
  · exact fun X op ld x ↦ (Fifteen.ordered live le (by omega) eq.symm X op ld x).symm

theorem stages15 {n : Nat} (h : n ≤ 12) : Stage n := by
  rcases Nat.eq_or_lt_of_le h with rfl|lo
  · exact stageTwelve
  · exact stages14 (Nat.le_of_lt_succ lo)

theorem periodicTest15 {n : Nat} (h : n ≤ 12) {X : Type}
    {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Tests op x (n+3) ↔ op ((comb n).eval op x) x ≠ x :=
  ((stages15 h).periodic ld ret).trans (cyclicReturns ld ret n)

theorem sizes15 {n m : Nat} (h : n ≤ 12) :
    Fits (n+3) m ↔ ∃ d, Chain n d ∧ 2^d ≤ m :=
  (stages15 h).sizes

theorem throughFifteen (h : Unbounded) {n : Nat} (le : n ≤ 12) :
    Minimum (n+3) (2^((threshold h)^[n] 1)) :=
  (stages15 le).minimum (iterates h n)

end Period32.Power
