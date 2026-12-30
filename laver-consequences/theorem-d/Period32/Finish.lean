import Period32.Bridges
import Period32.Returns

/-! Complete the fourteenth layer and identify the corresponding test sizes. -/
namespace Period32.Power
open Q5Bounds LDTerm
open private same same_iff from Period32.Seven

namespace Fourteen
variable {a b : LDTerm} {d : Nat}

theorem cover (lo : 2 ≤ nodes a) (le : leaves a ≤ leaves b)
    (cost : leaves a + leaves b = 14) : covered a b = true := by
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
  rw [show 12 - nodes a = nodes b by omega] at f
  exact List.all_eq_true.mp f b (Check.mem _ _ (by omega))

theorem ordered (live : Live 11 d) (le : leaves a ≤ leaves b)
    (cost : leaves a + leaves b = 14) (e : val d a = val d b) : Valid a b := by
  by_cases lo : 2 ≤ nodes a
  · have ok := cover lo le cost
    simp only [covered,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,same_iff] at ok
    rcases ok with (diff|⟨⟨u,v⟩,mem,rfl,rfl⟩)|h
    · have := depthBound live
      have eq := liftEquality (show 9 ≤ d by omega) e
      change val 9 a = val 9 b at eq
      rw [Search.sample_eq,Search.sample_eq] at eq
      simp [eq] at diff
    · exact (separate live mem e).elim
    · have := depthBound live
      exact Search.sound stageTen live (by omega) cost.le h e
  cases a with
  | gen =>
    cases b with
    | gen => exact fun _ _ _ _ ↦ rfl
    | app b c =>
      simp only [leaves,nodes] at cost
      exact (notGen live (by omega) e.symm).elim
  | app u v =>
    cases u <;> cases v <;> simp only [nodes] at lo
    · cases b with
      | gen => simp [leaves,nodes] at le
      | app b c => exact smallLeft stageTen live cost.le e
    all_goals omega

end Fourteen

theorem stageEleven : Stage 11 := by
  intro d live a b fit e
  by_cases old : leaves a + leaves b ≤ 13
  · exact stageTen d live.down a b old e
  rcases Nat.le_total (leaves a) (leaves b) with le|le
  · exact Fourteen.ordered live le (by omega) e
  · exact fun X op ld x ↦ (Fourteen.ordered live le (by omega) e.symm X op ld x).symm

theorem stages14 {n : Nat} (h : n ≤ 11) : Stage n := by
  rcases Nat.eq_or_lt_of_le h with rfl|lo
  · exact stageEleven
  · exact stages (Nat.le_of_lt_succ lo)

theorem periodicTest14 {n : Nat} (h : n ≤ 11) {X : Type}
    {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x) :
    Tests op x (n+3) ↔ op ((comb n).eval op x) x ≠ x := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  change Tests op (c 1) (n+3) ↔
    (app (comb n) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [cycleTests ld cyc,stage_iff (stages14 h),Ne,cycleEq ld cyc,restore]
  rfl

theorem singleTest14 {n : Nat} (h : n ≤ 11) {X : Type} [Finite X]
    {op : X → X → X} {x : X} (ld : LD op)
    (inj : Function.Injective (fun y ↦ op y x)) :
    Tests op x (n+3) ↔ op ((comb n).eval op x) x ≠ x :=
  periodicTest14 h ld (returns inj)

theorem sizes14 {n m : Nat} (h : n ≤ 11) :
    Fits (n+3) m ↔ ∃ d, Chain n d ∧ 2^d ≤ m := by
  refine ⟨chainOfTest,?_⟩
  rintro ⟨d,p,lo⟩
  exact (standardFits (stages14 h d ((p.live_iff d).mpr le_rfl))).enlarge lo

theorem Chain.minimum14 {n d : Nat} (p : Chain n d) (h : n ≤ 11) :
    Minimum (n+3) (2^d) := by
  refine ⟨(sizes14 h).mpr ⟨d,p,le_rfl⟩,?_⟩
  intro m ok
  obtain ⟨e,le,test⟩ := restrictFits ok
  have ge := (p.live_iff e).mp (necessary test)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans le

theorem throughFourteen (h : Unbounded) {n : Nat} (le : n ≤ 11) :
    Minimum (n+3) (2^((threshold h)^[n] 1)) := (iterates h n).minimum14 le

/-- Through fourteen leaves, excluding returns already tests all pairs. -/
theorem tests_iff_noReturn {n : Nat} (h : n ≤ 11) {X : Type}
    {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x) :
    Tests op x (n+3) ↔ NoReturn op x n :=
  (periodicTest14 h ld ret).trans (cyclicReturns ld ret n).symm

end Period32.Power
