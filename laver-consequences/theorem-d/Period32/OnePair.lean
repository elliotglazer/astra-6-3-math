import Period32.CriticalPair

/-! One comparison decides simultaneous separation at every length. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable
open private exchange from Period32.ThirtyOne
open private allLeft_eq from Period32.Across
open private column from Period32.Descent

variable {d e n : Nat} {p : List Bool}

/-- At the first exponent where level n separates, only the all-left word
can still vanish. Every other word has cut at most that of u_n. -/
theorem otherCut (live : Live n d) (len : p.length = n) (other : p ≠ allLeft n) :
    cut d (word p) ≤ cut d (comb n) := by
  have vis := (cut_live le_rfl).mpr live
  let e := cut d (comb n) + 1
  have fit : e ≤ d := vis
  have small : Live n e := (cut_live fit).mp (Nat.lt_succ_self _)
  have last : val e (word (allLeft n)) = 0 := by
    rw [allLeft_eq]
    exact (cut_zero fit).mp (nextCut live)
  apply Nat.le_of_lt_succ
  apply (cut_live fit).mpr
  intro z
  exact other (levelInjective small len (leftLength n) (z.trans last.symm))

/-- The shorter critical index leaves room to read the exchange. -/
theorem otherDefect (live : Live (n+2) d) (len : p.length = n) (other : p ≠ allLeft n) :
    val d (defect (word p)) ≠ 0 := by
  have le := otherCut live.down.down len other
  have high := act_mono tables d (val d (app (word p) gen))
    (le.trans (le_act tables d (val d (word p)) _ (cut_le d (comb n))))
  have step : act tables d (val d (app (word p) gen))
      (act tables d (val d (word p)) (cut d (comb n))) = cut d (comb (n+2)) := by
    change act tables d ((tables d).mul (val d (word p)) (1%2^d)) _ = _
    rw [mul_mod_right,act_application,← cut_left,
      show app gen (comb n) = comb (n+1) from rfl]
    exact cut_comb (by rw [(shape _).1,len])
  rw [step] at high
  rw [← cut_live (le_refl d),defect,cut_app]
  exact lt_of_le_of_lt high ((cut_live le_rfl).mpr live)

/-- For a term t the two words (x*t)*x*x and x*(t*x) agree exactly
when the defect of x*t vanishes. This includes t = x. -/
private theorem swap (t : LDTerm) :
    val d (app (app (app gen t) gen) gen) = val d (app gen (app t gen)) ↔
    val d (defect (app gen t)) = 0 := by
  let w := val d (app gen t)
  have ld : (tables d).mul (1%2^d) ((tables d).mul (val d t) (1%2^d)) =
      (tables d).mul w 2 := by
    rw [mul_distrib,mul_mod_right (tables d) (1%2^d) 1,mul_mod_left (tables d) 1 1,
      mul_one,mul_mod_right]
    rfl
  change (tables d).mul ((tables d).mul w (1%2^d)) (1%2^d) =
    (tables d).mul (1%2^d) ((tables d).mul (val d t) (1%2^d)) ↔
    (tables d).mul ((tables d).mul w (1%2^d)) w = 0
  rw [ld,mul_mod_right,mul_mod_right,exchange]

theorem leftVisible (hp : period d 1 = 2^e) (t : LDTerm) :
    val d (app gen t) ≠ 0 ↔ val e t ≠ 0 := by
  have le : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hp ▸ Nat.le_of_dvd (tables d).positive ((tables d).firstZero_dvd_size (period_spec d 1)))
  change (tables d).mul (1%2^d) (val d t) ≠ 0 ↔ _
  rw [mul_mod_left,ne_eq,firstZero_iff_mod _ (period_spec d 1),hp,
    show val d t % 2^e = val e t from tableEval_project tables le _]

private theorem allPairs (nz : val d (defect (comb (n+1))) ≠ 0) : Distinct (n+2) d := by
  induction n generalizing d with
  | zero =>
    apply Distinct.of_pairs (k:=0)
    intro p len
    rw [List.eq_nil_of_length_eq_zero len]
    exact fun eq ↦ nz ((swap gen).mp eq)
  | succ n ih =>
    apply Distinct.of_pairs (k:=n+1)
    intro p len eq
    cases p with
    | nil => simp at len
    | cons b q =>
      have l : q.length = n := Nat.succ.inj len
      cases b with
      | false =>
        have z : val d (defect (word (true::q))) = 0 := (swap (word q)).mp eq
        by_cases same : true::q = allLeft (n+1)
        · rw [same,allLeft_eq] at z
          exact nz z
        exact otherDefect (defectLive nz) (by simp [l]) same z
      | true =>
        obtain ⟨e,le,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
        have prev := ih ((leftVisible hp _).mp (persists (Nat.sub_le d 1) (lowerDefect nz)))
        change (tables d).mul (1%2^d) (val d (word (partner q))) =
          (tables d).mul (1%2^d) (val d (word (true::q))) at eq
        rw [mul_mod_left,mul_mod_left] at eq
        have same := column (tables d) (period_spec d 1) eq
        rw [hp,tableEval_project tables le,tableEval_project tables le] at same
        have wrong := prev (partner q) (true::q) (by simp [partner_length,l]) (by simp [l]) same
        have impossible := congrArg List.length wrong
        simp [partner_length] at impossible

/-- The shorter member is L when n = 0 and L^(n-1)RL otherwise. -/
def shortWord : Nat → List Bool
  | 0 => [true]
  | n+1 => true :: false :: allLeft n

/-- The longer member is L^n RR in chronological order. -/
def longWord (n : Nat) := false :: false :: allLeft n

theorem shortLength (n : Nat) : (shortWord n).length = n+1 := by
  cases n <;> simp [shortWord,leftLength]

theorem longLength (n : Nat) : (longWord n).length = n+2 := by
  simp [longWord,leftLength]

theorem pair_zero :
    val d (word (longWord n)) = val d (word (shortWord n)) ↔
      val d (defect (comb (n+1))) = 0 := by
  cases n with
  | zero => exact swap gen
  | succ n =>
    simp only [longWord,shortWord,allLeft,word,allLeft_eq]
    exact swap (comb (n+1))

theorem simultaneous : Distinct (n+2) d ↔ val d (defect (comb (n+1))) ≠ 0 := by
  refine ⟨fun ok z ↦ ?_,allPairs⟩
  have wrong := ok _ _ (longLength n).le (by rw [shortLength]; omega) (pair_zero.mpr z)
  have := congrArg List.length wrong
  rw [longLength,shortLength] at this
  omega

theorem onePair {X : Type} {op : X → X → X} {x : X} (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x) (n : Nat) :
    Through op x (n+2) ↔
      (word (longWord n)).eval op x ≠ (word (shortWord n)).eval op x := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  rw [through_cycle ld cyc,simultaneous,ne_eq,ne_eq,cycleEq ld cyc]
  exact not_congr pair_zero.symm

end Period32.Power.Spine
