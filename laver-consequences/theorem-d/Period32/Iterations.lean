import Period32.Layers
import Period32.Small

/-! Match the general lower bound through thirteen leaves. The graph
formulation does not assume that the next threshold exists. -/
namespace Period32.Power
open Q5Bounds LDTerm

theorem stages {n : Nat} (h : n ≤ 10) : Stage n := by
  by_cases early : n < 3
  · intro d live
    exact monotone (Nat.succ_le_of_lt (depthBound live)) (smallTest (n+1) early)
  have casesN : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun d live ↦ (six_iff d).mpr ((third d).mp live)
  · exact stageFour
  · exact stageFive
  · exact stageSix
  · exact stageSeven
  · exact stageEight
  · exact stageNine
  · exact stageTen

/-- In a pointed finite system, just one failed equation detects all
invalid equations within the indicated budget. -/
theorem singleTest {n : Nat} (h : n ≤ 10) {X : Type} [Finite X]
    {op : X → X → X} {x : X} (ld : LD op)
    (inj : Function.Injective (fun y ↦ op y x)) :
    Tests op x (n+3) ↔ op ((comb n).eval op x) x ≠ x := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make (returns inj)
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  change Tests op (c 1) (n+3) ↔
    (app (comb n) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [cycleTests ld cyc,stage_iff (stages h),Ne,cycleEq ld cyc,restore]
  rfl

/-- The graph of iterating the partial Laver threshold n times from 1.
A step gives the exact first crossing, including persistence afterwards. -/
inductive Chain : Nat → Nat → Prop
  | start : Chain 0 1
  | step {n k d} : Chain n k → (∀ j, d ≤ j ↔ 2^k ≤ period j 1) → Chain (n+1) d

theorem Chain.live_iff {n d : Nat} (p : Chain n d) (j : Nat) : Live n j ↔ d ≤ j := by
  induction p generalizing j with
  | start =>
    cases j with
    | zero => exact iff_of_false (by unfold Live val tableEval; decide +kernel) (by decide)
    | succ j =>
      change 1 % 2^(j+1) ≠ 0 ↔ _
      rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : j+1 ≠ 0))]
      omega
  | @step n k d _ cut ih =>
    obtain ⟨e,_,eq⟩ := FiniteTable.period_is_power_two tables j 1 _ (period_spec j 1)
    refine (not_congr (peel eq n)).trans ((ih e).trans ?_)
    rw [cut,eq,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

theorem Live.chain {n j : Nat} (live : Live n j) : ∃ d ≤ j, Chain n d := by
  classical
  induction n generalizing j with
  | zero => exact ⟨1,depthBound live,.start⟩
  | succ n ih =>
    obtain ⟨e,_,eq⟩ := FiniteTable.period_is_power_two tables j 1 _ (period_spec j 1)
    obtain ⟨k,le,hk⟩ := ih ((not_congr (peel eq n)).mp live)
    have hit : 2^k ≤ period j 1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide) le
    have some : ∃ i, 2^k ≤ period i 1 := ⟨j,hit⟩
    refine ⟨Nat.find some,Nat.find_min' some hit,.step hk ?_⟩
    exact fun i ↦ ⟨fun lo ↦ (Nat.find_spec some).trans (rising lo),
      fun pass ↦ Nat.find_min' some pass⟩

/-- Existence of any test, even at longer lengths, forces the corresponding
iteration to exist. -/
theorem chainOfTest {n m : Nat} (h : Fits (n+3) m) : ∃ d, Chain n d ∧ 2^d ≤ m := by
  obtain ⟨j,le,ok⟩ := restrictFits h
  obtain ⟨d,lo,p⟩ := Live.chain (necessary ok)
  exact ⟨d,p,(Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans le⟩

theorem Chain.minimum {n d : Nat} (p : Chain n d) (h : n ≤ 10) :
    Minimum (n+3) (2^d) := by
  refine ⟨standardFits (stages h d ((p.live_iff _).mpr le_rfl)),?_⟩
  intro m ok
  obtain ⟨e,le,test⟩ := restrictFits ok
  have ge := (p.live_iff e).mp (necessary test)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans le

theorem exactMinimum {n m : Nat} (h : n ≤ 10) :
    Minimum (n+3) m ↔ ∃ d, Chain n d ∧ m = 2^d := by
  constructor
  · intro ok
    obtain ⟨d,p,le⟩ := chainOfTest ok.1
    exact ⟨d,p,Nat.le_antisymm (ok.2 _ (p.minimum h).1) le⟩
  · rintro ⟨d,p,rfl⟩
    exact p.minimum h

theorem iterates (h : Unbounded) (n : Nat) : Chain n ((threshold h)^[n] 1) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact .step ih (threshold_iff h _)

theorem throughThirteen (h : Unbounded) {n : Nat} (le : n ≤ 10) :
    Minimum (n+3) (2^((threshold h)^[n] 1)) := (iterates h n).minimum le

end Period32.Power
