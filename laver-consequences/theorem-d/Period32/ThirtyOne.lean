import Period32.AllSizes

/-! Two comparisons suffice at height four. One reads the period of
row one and the other tests a single nine-leaf term. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable
attribute [local irreducible] Q5Bounds.tables
open private column from Period32.Descent

variable {d e m : Nat}

/-- The nine-leaf term ((u₃ * x) * u₃). -/
def obstruction := app (app (comb 3) gen) (comb 3)

private theorem exchange {s : Nat} (t : FiniteTable s) (w : Nat) :
    t.mul (t.mul w 1) 1 = t.mul w 2 ↔ t.mul (t.mul w 1) w = 0 := by
  rw [row_recurrence t w 1]
  obtain ⟨p,hp⟩ := t.exists_firstZero (t.mul w 1)
  constructor
  · intro eq
    have prev := column t hp eq
    have z : w % p = 0 := by
      have sum : (w+1)%p = (w%p + 1)%p := (Nat.mod_add_mod ..).symm
      have lt := Nat.mod_lt w hp.1
      by_cases hi : w%p+1 < p
      · rw [sum,Nat.mod_eq_of_lt hi] at prev
        have := Nat.mod_le 1 p
        omega
      rw [sum,show w%p+1 = p by omega,Nat.mod_self] at prev
      by_cases small : 1 < p
      · rw [Nat.mod_eq_of_lt small] at prev
        omega
      omega
    exact (t.firstZero_iff_mod hp _).mpr z
  · intro zero
    exact (t.periodic_of_zero zero 1).symm

private theorem hardPair :
    val d (word [false,false,true,true]) = val d (word [true,false,true]) ↔
      val d obstruction = 0 := by
  let w := val d (comb 3)
  let v := val d (word [true])
  have ld : (tables d).mul (1%2^d) ((tables d).mul v (1%2^d)) =
      (tables d).mul w 2 := by
    rw [mul_distrib,mul_mod_right (tables d) (1%2^d) 1,mul_mod_left (tables d) 1 1,
      mul_one,mul_mod_right]
    rfl
  change (tables d).mul ((tables d).mul w (1%2^d)) (1%2^d) =
    (tables d).mul (1%2^d) ((tables d).mul v (1%2^d)) ↔
    (tables d).mul ((tables d).mul w (1%2^d)) w = 0
  rw [ld,mul_mod_right,mul_mod_right,exchange]

private theorem leftPair (hp : period d 1 = 2^e) (ok : Distinct 3 e)
    (b : Bool) :
    val d (word (partner [true,b])) ≠ val d (word [true,true,b]) := by
  intro eq
  change (tables d).mul (1%2^d) (val d (word (partner [b]))) =
    (tables d).mul (1%2^d) (val d (word [true,b])) at eq
  rw [mul_mod_left,mul_mod_left] at eq
  have same := column (tables d) (period_spec d 1) eq
  have le : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hp ▸ Nat.le_of_dvd (tables d).positive ((tables d).firstZero_dvd_size (period_spec d 1)))
  rw [hp,tableEval_project tables le,tableEval_project tables le] at same
  have wrong := ok (partner [b]) [true,b] (by simp [partner_length]) (by simp) same
  have := congrArg List.length wrong
  rw [partner_length] at this
  simp at this

theorem four_iff : Distinct 4 d ↔ 131072 ≤ period d 1 ∧ val d obstruction ≠ 0 := by
  obtain ⟨e,le,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
  have cut : 131072 ≤ period d 1 ↔ 17 ≤ e := by
    rw [hp]
    change 2^17 ≤ 2^e ↔ _
    exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)
  constructor
  · intro ok
    refine ⟨cut.mpr (ok.down hp).three,fun z ↦ ?_⟩
    exact absurd (ok _ _ (by decide) (by decide) (hardPair.mpr z)) (by decide)
  · rintro ⟨big,nz⟩
    have lo := cut.mp big
    apply Distinct.of_pairs (k:=2)
    intro p len
    obtain ⟨a,q,rfl⟩ := List.exists_cons_of_ne_nil (show p ≠ [] by intro h; subst p; contradiction)
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show q.length = 1 by simpa using len)
    cases a
    · cases b
      · intro eq
        have small : val 9 (word [false,false,true,false]) = val 9 (word [true,false,false]) :=
          liftEquality (show 9 ≤ d by omega) eq
        rw [Search.sample_eq,Search.sample_eq] at small
        exact absurd small (by decide +kernel)
      · exact fun eq ↦ nz (hardPair.mp eq)
    · exact leftPair hp (three_iff.mpr lo) b

/-- The second period is read in the row immediately after u₃. -/
def successorRow (d : Nat) := val d (app (comb 3) gen)

private theorem readFive (t : LDTerm) (l : 5 ≤ d) (small : Search.sample t % 2^5 = 16) :
    val d t % 2^5 = 16 := by
  rw [tableEval_project tables l,← tableEval_project tables (by decide : 5 ≤ 9) t]
  change val 9 t % 2^5 = 16
  rwa [Search.sample_eq]

theorem periodTest : Distinct 4 d ↔
    131072 ≤ period d 1 ∧ 32 ≤ period d (successorRow d) := by
  rw [four_iff]
  apply and_congr_right
  intro big
  have l : 5 ≤ d := by
    have le := Nat.le_of_dvd (tables d).positive ((tables d).firstZero_dvd_size (period_spec d 1))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^5 ≤ 2^d by omega)
  have rem := readFive (comb 3) l (by decide +kernel)
  let a := successorRow d
  obtain ⟨k,_,hp⟩ := period_is_power_two tables d a _ (period_spec d a)
  change (tables d).mul a (val d (comb 3)) ≠ 0 ↔ 2^5 ≤ period d a
  rw [ne_eq,firstZero_iff_mod _ (period_spec d a),hp,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  constructor
  · intro nz
    by_contra! low
    apply nz
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k ≤ 5)),rem]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show k ≤ 4 by omega))
  · intro high zero
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 high),zero,Nat.zero_mod] at rem
    contradiction

open private shorter from Period32.AllSizes

variable {X : Type} {op : X → X → X} {x : X}

/-- One comparison suffices through three choices, even on an infinite algebra. -/
theorem oneForFifteen (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Through op x 3 ↔
      (word [false,false,true]).eval op x ≠ (word [true,false]).eval op x := by
  constructor
  · exact fun h eq ↦ absurd (h _ _ (by decide) (by decide) eq) (by decide)
  intro ne
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  exact (through_cycle ld cyc).mpr (three_iff.mpr
    (shorter fun e ↦ ne ((cycleEq ld cyc _ _).mpr e)))

/-- Of the four pairs only LRRL/RLL and LLRR/LRL need to be checked. -/
theorem twoForThirtyOne (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) :
    Through op x 4 ↔
      (word [true,false,false,true]).eval op x ≠ (word [true,true,false]).eval op x ∧
      (word [false,false,true,true]).eval op x ≠ (word [true,false,true]).eval op x := by
  constructor
  · intro h
    exact ⟨fun eq ↦ absurd (h _ _ (by decide) (by decide) eq) (by decide),
      fun eq ↦ absurd (h _ _ (by decide) (by decide) eq) (by decide)⟩
  rintro ⟨left,right⟩
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  apply (through_cycle ld cyc).mpr
  refine four_iff.mpr ⟨?_,fun z ↦ right ((cycleEq ld cyc _ _).mpr (hardPair.mpr z))⟩
  obtain ⟨e,le,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
  rw [hp]
  apply Nat.pow_le_pow_right (by decide : 0 < 2) (i:=17)
  apply shorter
  intro eq
  apply left
  apply (cycleEq ld cyc _ _).mpr
  have proj (p : List Bool) : val d (word (true::p)) = (tables d).mul 1 (val e (word p)) := by
    change (tables d).mul (1%2^d) (val d (word p)) = _
    rw [mul_mod_left,(tables d).reduce_period (period_spec d 1).2.1,hp]
    exact congrArg _ (tableEval_project tables le _)
  change val d (word [true,false,false,true]) = val d (word [true,true,false])
  rw [proj,proj,eq]

/-- A larger set can retract onto the original copy. Define all products
by first retracting both factors and then multiplying in that copy. -/
theorem AllSize.enlarge {h n : Nat} (test : AllSize h n) (le : n ≤ m) : AllSize h m := by
  obtain ⟨f,y,ld,⟨j,pos,ret⟩,ok⟩ := test
  let inc : Fin n → Fin m := fun a ↦ ⟨a.val,lt_of_lt_of_le a.isLt le⟩
  let back : Fin m → Fin n := fun a ↦ if h : a.val < n then ⟨a.val,h⟩ else y
  have retract (a : Fin n) : back (inc a) = a := by simp [back,inc]
  let g : Fin m → Fin m → Fin m := fun a b ↦ inc (f (back a) (back b))
  have preserve (a b : Fin n) : g (inc a) (inc b) = inc (f a b) := by simp only [g,retract]
  have iter (i : Nat) : (fun z ↦ g z (inc y))^[i] (inc y) =
      inc ((fun z ↦ f z y)^[i] y) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; exact preserve ..
  have term (t : LDTerm) : t.eval g (inc y) = inc (t.eval f y) := by
    induction t with
    | gen => rfl
    | app a b l r => rw [eval,l,r,preserve,eval]
  refine ⟨g,inc y,?_,⟨j,pos,by rw [iter,ret]⟩,?_⟩
  · intro a b c
    simp only [g,retract,ld (back a) (back b) (back c)]
  · intro u v hu hv eq
    apply ok u v hu hv
    rw [term,term] at eq
    simpa only [retract] using congrArg back eq

/-- Every positive ambient size can be tested using just the largest
binary table that fits. -/
theorem size_iff {h : Nat} (pos : 0 < m) : AllSize h m ↔ Distinct h m.log2 := by
  constructor
  · intro test
    obtain ⟨d,ok,le⟩ := test.cycle
    exact ok.up ((Nat.le_log2 pos.ne').mpr le)
  · intro ok
    exact ok.realize.enlarge (Nat.log2_self_le pos.ne')

/-- Exact size spectrum. The two crossing indices are specified by
their graphs, so the statement needs no totality assumption. -/
theorem thirtyOneSize {q r : Nat}
    (first : ∀ d, q ≤ d ↔ 131072 ≤ period d 1)
    (second : ∀ d, r ≤ d ↔ val d obstruction ≠ 0) :
    AllSize 4 m ↔ 2^(max q r) ≤ m := by
  by_cases pos : 0 < m
  · rw [size_iff pos,four_iff,← first,← second,← Nat.le_log2 pos.ne',max_le_iff]
  constructor
  · intro test
    obtain ⟨d,_,le⟩ := test.cycle
    have := Nat.two_pow_pos d
    omega
  · intro le
    have := Nat.two_pow_pos (max q r)
    omega

/-- A finite example itself supplies both first crossings. -/
theorem thirtyOneCuts (test : AllSize 4 m) :
    ∃ q r, (∀ d, q ≤ d ↔ 131072 ≤ period d 1) ∧
      (∀ d, r ≤ d ↔ val d obstruction ≠ 0) ∧
      (∀ n, AllSize 4 n ↔ 2^(max q r) ≤ n) := by
  classical
  obtain ⟨q,first,_⟩ := thirtyOne test
  obtain ⟨d,ok,_⟩ := test.cycle
  have found : ∃ i, val i obstruction ≠ 0 := ⟨d,(four_iff.mp ok).2⟩
  have cut (i : Nat) : Nat.find found ≤ i ↔ val i obstruction ≠ 0 := by
    refine ⟨fun le eq ↦ Nat.find_spec found ?_,Nat.find_min' found⟩
    rw [val,← tableEval_project tables le]
    change val i obstruction % _ = 0
    rw [eq,Nat.zero_mod]
  exact ⟨q,_,first,cut,fun _ ↦ thirtyOneSize first cut⟩

end Period32.Power.Spine
