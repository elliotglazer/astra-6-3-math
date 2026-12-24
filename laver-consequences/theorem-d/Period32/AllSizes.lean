import Period32.Across
import Period32.Seventeen

/-! Separating every length costs strictly more than separating the top
level. At three choices the exact minimum is 131072 elements. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable

def Distinct (h d : Nat) :=
  ∀ u v : List Bool, u.length ≤ h → v.length ≤ h →
    val d (word u) = val d (word v) → u = v

def AllSize (h m : Nat) :=
  ∃ (op : Fin m → Fin m → Fin m) (x : Fin m), LD op ∧
    (∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) ∧ Through op x h

variable {h d e m : Nat}

theorem through_cycle {X : Type} {op : X → X → X} {c : Nat → X}
    (ld : LD op) (cyc : Orbit.Cycle op (2^d) c) :
    Through op (c 1) h ↔ Distinct h d :=
  ⟨fun t u v a b eq ↦ t u v a b ((cycleEq ld cyc _ _).mpr eq),
   fun t u v a b eq ↦ t u v a b ((cycleEq ld cyc _ _).mp eq)⟩

theorem AllSize.cycle (test : AllSize h m) : ∃ d, Distinct h d ∧ 2^d ≤ m := by
  obtain ⟨op,x,ld,ret,ok⟩ := test
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  let f : Fin (2^d) → Fin m := fun i ↦ c i.val
  have inj : Function.Injective f := fun i j eq ↦ Fin.ext (cyc.inj _ _ i.isLt j.isLt eq)
  refine ⟨d,(through_cycle ld cyc).mp ok,?_⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem Distinct.realize (test : Distinct h d) : AllSize h (2^d) :=
  ⟨_,_,(tables d).left_distrib,returns (cancel d),
    (through_cycle (tables d).left_distrib (standard d)).mpr test⟩

theorem Distinct.up (test : Distinct h d) (le : d ≤ e) : Distinct h e :=
  fun u v a b eq ↦ test u v a b (liftEquality le eq)

/-- Prepending an outer left attachment embeds the shorter test into
row 1. Thus its period table must pass that shorter test. -/
theorem Distinct.down (test : Distinct (h+1) d) (hp : period d 1 = 2^e) :
    Distinct h e := by
  have le : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hp ▸ Nat.le_of_dvd (tables d).positive ((tables d).firstZero_dvd_size (period_spec d 1)))
  have calcL (p : List Bool) : val d (word (true::p)) = (tables d).mul 1 (val e (word p)) := by
    change (tables d).mul (1 % 2^d) (val d (word p)) = _
    rw [mul_mod_left,(tables d).reduce_period (period_spec d 1).2.1,hp]
    exact congrArg _ (tableEval_project tables le _)
  intro u v a b eq
  have same := test (true::u) (true::v) (Nat.succ_le_succ a) (Nat.succ_le_succ b)
    (by rw [calcL,calcL,eq])
  exact (List.cons.inj same).2

theorem Distinct.two (test : Distinct 2 d) : 4 ≤ d := by
  by_contra! low
  have eq : val 3 (word [false,false]) = val 3 (word [true]) := by
    unfold val tableEval word
    decide +kernel
  exact absurd (test.up (show d ≤ 3 by omega) _ _ (by decide) (by decide) eq) (by decide)

private theorem readPair (t : FiniteTable (2^17)) (l : t.mul 1 2 = 12) (r : t.mul 1 3 = 65550) :
    (word [false,false,true]).tableEval t = 14 ∧ (word [true,false]).tableEval t = 65550 := by
  simp only [word,tableEval,eval,show 1 % 2^17 = 1 by decide,mul_one,
    show (1+1) % 2^17 = 2 by decide,show (2+1) % 2^17 = 3 by decide,l,r]
  decide

private theorem boundaryPair :
    val 17 (word [false,false,true]) = 14 ∧ val 17 (word [true,false]) = 65550 :=
  readPair (tables 17) Digits.entries.1 Digits.entries.2

private theorem shorter (eq : val d (word [false,false,true]) ≠ val d (word [true,false])) :
    17 ≤ d := by
  by_contra! low
  apply eq
  have proj (p : List Bool) : val d (word p) = val 17 (word p) % 2^d :=
    (tableEval_project tables (show d ≤ 17 by omega) _).symm
  rw [proj,proj,boundaryPair.1,boundaryPair.2]
  have dvd := Nat.pow_dvd_pow 2 (show d ≤ 16 by omega)
  rw [← Nat.mod_mod_of_dvd 14 dvd,← Nat.mod_mod_of_dvd 65550 dvd]

theorem Distinct.three (test : Distinct 3 d) : 17 ≤ d :=
  shorter fun eq ↦ absurd (test _ _ (by decide) (by decide) eq) (by decide)

theorem Distinct.lower (test : Distinct (h+3) d) (unb : Unbounded) :
    (threshold unb)^[h] 17 ≤ d := by
  induction h generalizing d with
  | zero => exact test.three
  | succ h ih =>
    obtain ⟨e,_,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    rw [Function.iterate_succ_apply',threshold_iff,hp]
    exact Nat.pow_le_pow_right (by decide) (ih (test.down hp))

/-- A successful test at all lengths already separates the top level
one table exponent earlier. No totality assumption is needed. -/
theorem Distinct.earlier (test : Distinct (h+2) d) : Live (h+2) (d-1) := by
  induction h generalizing d with
  | zero =>
    have start : Live 2 3 := by unfold Live val tableEval; decide +kernel
    exact persists (show 3 ≤ d-1 by have := test.two; omega) start
  | succ h ih =>
    obtain ⟨e,_,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have low := ih (test.down hp)
    obtain ⟨f,_,hq⟩ := period_is_power_two tables (d-1) 1 _ (period_spec (d-1) 1)
    apply (not_congr (peel hq (h+2))).mpr
    have pos : 0 < d := by have := depthBound low; omega
    have le : e ≤ f+1 := by
      cases d with
      | zero => omega
      | succ d =>
        have step := period_stays_or_doubles (tables (d+1)) (tables d)
          (period_spec (d+1) 1) (period_spec d 1)
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_succ',← hp,← hq]
        simp only [Nat.succ_sub_one]
        omega
    exact persists (show e-1 ≤ f by omega) low

theorem allLower (test : AllSize (h+2) m) :
    ∃ j, Chain (h+2) j ∧ 2^(j+1) ≤ m := by
  obtain ⟨d,ok,le⟩ := test.cycle
  obtain ⟨j,lo,p⟩ := ok.earlier.chain
  have pos : 0 < d := by have := depthBound ok.earlier; omega
  exact ⟨_,p,(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ d)).trans le⟩

theorem allUpper (p : Chain (h+1) d) : AllSize h (2^d) := by
  have live := (p.live_iff d).mpr le_rfl
  have sep : Distinct h d := fun u v a b eq ↦
    (order live (Nat.lt_succ_self _) (Nat.succ_le_succ a) (Nat.succ_le_succ b)).2.mp eq
  exact sep.realize

/-- The partial graph of iterating q from 17. -/
inductive FromSeventeen : Nat → Nat → Prop
  | start : FromSeventeen 0 17
  | step {n k j : Nat} : FromSeventeen n k → (∀ i, j ≤ i ↔ 2^k ≤ period i 1) → FromSeventeen (n+1) j

theorem Distinct.crossings (test : Distinct (h+3) d) : ∃ j ≤ d, FromSeventeen h j := by
  classical
  induction h generalizing d with
  | zero => exact ⟨17,test.three,.start⟩
  | succ h ih =>
    obtain ⟨e,_,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    obtain ⟨k,lo,p⟩ := ih (test.down hp)
    have hit : 2^k ≤ period d 1 := hp.symm ▸ Nat.pow_le_pow_right (by decide) lo
    have found : ∃ i, 2^k ≤ period i 1 := ⟨d,hit⟩
    refine ⟨Nat.find found,Nat.find_min' found hit,.step p ?_⟩
    exact fun i ↦ ⟨fun le ↦ (Nat.find_spec found).trans (rising le),fun ok ↦ Nat.find_min' found ok⟩

theorem allCrossings (test : AllSize (h+3) m) : ∃ j, FromSeventeen h j ∧ 2^j ≤ m := by
  obtain ⟨d,ok,le⟩ := test.cycle
  obtain ⟨j,lo,p⟩ := ok.crossings
  exact ⟨j,p,(Nat.pow_le_pow_right (by decide : 0 < 2) lo).trans le⟩

/-- Separating all 31 words forces the first-row period to reach 131072. -/
theorem thirtyOne (test : AllSize 4 m) :
    ∃ j, (∀ i, j ≤ i ↔ 131072 ≤ period i 1) ∧ 2^j ≤ m := by
  obtain ⟨j,p,lo⟩ := allCrossings (h:=1) test
  cases p with
  | step prev cut =>
    cases prev
    exact ⟨j,cut,lo⟩

theorem Distinct.of_pairs {k : Nat} (test : ∀ p : List Bool, p.length = k →
    val d (word (partner p)) ≠ val d (word (true::p))) : Distinct (k+2) d := by
  have ld := (tables d).left_distrib
  apply (through_cycle ld (standard d)).mp
  apply through_of_pairs ld (returns (cancel d))
  intro p len eq
  exact test p len ((cycleEq ld (standard d) _ _).mp eq)

/-- The first gap is sharp. Seven words need sixteen elements even
though the last four are separated in the eight-element table. -/
theorem firstGap : AllSize 2 16 ∧ ∀ m, AllSize 2 m → 16 ≤ m := by
  constructor
  · apply Distinct.realize (d:=4)
    apply Distinct.of_pairs (k:=0)
    intro p len
    rw [List.eq_nil_of_length_eq_zero len]
    have proj (u : List Bool) : val 4 (word u) = Search.sample (word u) % 16 := by
      rw [← Search.sample_eq]
      exact (tableEval_project tables (by decide : 4 ≤ 9) _).symm
    rw [proj,proj]
    decide +kernel
  · intro m test
    obtain ⟨d,ok,le⟩ := test.cycle
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ok.two).trans le

theorem three_iff : Distinct 3 d ↔ 17 ≤ d := by
  refine ⟨Distinct.three,fun le ↦ Distinct.up (d:=17) ?_ le⟩
  apply Distinct.of_pairs (k:=1)
  intro p len
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  cases b
  · change val 17 (word [false,false,true]) ≠ val 17 (word [true,false])
    rw [boundaryPair.1,boundaryPair.2]
    decide
  · intro eq
    have small := liftEquality (show 9 ≤ 17 by decide) eq
    change val 9 (word [true,false,false]) = val 9 (word [true,true]) at small
    rw [Search.sample_eq,Search.sample_eq] at small
    exact absurd small (by decide +kernel)

/-- The fifteen words of lengths zero through three first separate in A₁₇. -/
theorem secondGap : AllSize 3 131072 ∧ ∀ m, AllSize 3 m → 131072 ≤ m := by
  refine ⟨(three_iff.mpr (Nat.le_refl 17)).realize,fun m test ↦ ?_⟩
  obtain ⟨d,ok,le⟩ := test.cycle
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ok.three).trans le

end Period32.Power.Spine
