import Period32.Bounds

/-! Descent for short equations. A surviving comb controls the period
of every row represented by a term of smaller depth. -/
namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

abbrev val (d : Nat) (a : LDTerm) := a.tableEval (tables d)
def Live (n d : Nat) := val d (comb n) ≠ 0

theorem atDepth (a : LDTerm) : a.depth ≤ nodes a := by
  induction a with
  | gen => exact le_rfl
  | app a b ha hb => simp only [nodes,depth]; omega

variable {d n : Nat} {a b c : LDTerm}

theorem actComb (fit : a.depth ≤ n) :
    (tables d).mul (val d a) (val d (comb n)) = val d (comb (n+1)) :=
  absorb (tables d).mul_distrib _ a n fit

theorem Live.protect (live : Live n d) (fit : a.depth ≤ n) : val d a ≠ 0 := by
  intro z
  have eq := (actComb (d:=d) (a:=comb n) (comb_depth n).le).trans (actComb fit).symm
  rw [z,zero_mul,Nat.mod_eq_of_lt (tableEval_lt ..)] at eq
  rcases (tables d).row_grows _ _ (tableEval_lt (tables d) (comb n)) with hz|lt
  · exact live (eq.symm.trans hz)
  · exact (Nat.ne_of_lt lt) eq.symm

theorem Live.down (live : Live (n+1) d) : Live n d :=
  live.protect ((comb_depth n).le.trans (Nat.le_succ _))

theorem Live.above (live : Live n d) : 1 < 2^d :=
  Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt (depthBound live)))

theorem Live.gen (live : Live n d) : val d .gen = 1 := Nat.mod_eq_of_lt live.above

private theorem column {s i p j k : Nat} (t : FiniteTable s) (hp : t.FirstZero i p)
    (eq : t.mul i j = t.mul i k) : j % p = k % p := by
  have lt (u v : Nat) (uv : u % p < v % p) (e : t.mul i u = t.mul i v) : False := by
    by_cases z : u % p = 0
    · have h := ((t.firstZero_iff_mod hp u).mpr z).symm.trans e
      have := (t.firstZero_iff_mod hp v).mp h.symm
      omega
    have h := t.firstZero_strict hp (Nat.pos_of_ne_zero z) uv (Nat.mod_lt _ hp.1)
    rw [← t.reduce_period hp.2.1 u,← t.reduce_period hp.2.1 v,e] at h
    exact Nat.lt_irrefl _ h
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h ↦ lt k j h eq.symm)
    (Nat.le_of_not_gt fun h ↦ lt j k h eq)

theorem descend (live : Live (n+1) d) (fit : a.depth ≤ n)
    (eq : val d (app a b) = val d (app a c)) :
    ∃ e, Live n e ∧ val e b = val e c := by
  let t := tables d
  obtain ⟨p,hp⟩ := t.exists_firstZero (val d a)
  obtain ⟨e,le,rfl⟩ := period_is_power_two tables d _ p hp
  have proj (u : LDTerm) : val d u % 2^e = val e u := tableEval_project tables le _
  refine ⟨e,?_,?_⟩
  · intro bad
    apply live
    rw [← actComb fit]
    exact (t.firstZero_iff_mod hp _).mpr ((proj _).trans bad)
  · rw [← proj b,← proj c]
    exact column t hp eq

/-- A test of the preceding length suffices whenever the two left
factors agree and the right factors fit its budget. -/
def Stage (n : Nat) := ∀ d, Live n d → At d (n+3)

theorem shared (prev : Stage n) (live : Live (n+1) d)
    (small : a.depth ≤ n) (fit : leaves b + leaves c ≤ n+3)
    (eq : val d (app a b) = val d (app a c)) : Valid (app a b) (app a c) := by
  obtain ⟨e,ok,same⟩ := descend live small eq
  exact fun X op ld x ↦ congrArg (op (a.eval op x)) (prev e ok b c fit same X op ld x)

theorem notGen (live : Live n d) (fit : nodes a ≤ n) :
    val d (app a b) ≠ val d gen := by
  have nz := live.protect ((atDepth a).trans fit)
  intro h
  change (tables d).mul (val d a) (val d b) = val d gen at h
  rw [live.gen] at h
  rcases (tables d).row_grows (val d a) (val d b) (tableEval_lt ..) with z|gt <;> omega

theorem smallLeft (prev : Stage n) (live : Live (n+1) d)
    (fit : leaves (app gen gen) + leaves (app a b) ≤ n+1+3)
    (eq : val d (app gen gen) = val d (app a b)) : Valid (app gen gen) (app a b) := by
  simp only [leaves,nodes] at fit
  have nz : val d a ≠ 0 := live.protect ((atDepth a).trans (by omega))
  have lt : 2 < 2^d := (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 1 < d from Nat.lt_of_le_of_lt (Nat.succ_pos _) (depthBound live)))
  have two : val d (app gen gen) = 2 := by
    change (tables d).mul (val d gen) (val d gen) = _
    rw [live.gen,mul_one,Nat.mod_eq_of_lt lt]
  have ha : val d a = val d gen := by
    change _ = (tables d).mul (val d a) (val d b) at eq
    rw [live.gen]
    rcases (tables d).row_grows (val d a) (val d b) (tableEval_lt ..) with z|gt <;> omega
  cases a with
  | gen => exact shared prev live (Nat.zero_le _) (by simp only [leaves,nodes]; omega) eq
  | app a c =>
    simp only [nodes] at fit
    exact (notGen live (by omega) ha).elim

theorem cancelGen (prev : Stage n) (live : Live (n+1) d)
    (fit : leaves (app a gen) + leaves (app b gen) ≤ n+1+3)
    (eq : val d (app a gen) = val d (app b gen)) : Valid (app a gen) (app b gen) := by
  change (tables d).mul (val d a) (val d gen) = (tables d).mul (val d b) (val d gen) at eq
  rw [live.gen,mul_one,mul_one] at eq
  have h : val d a = val d b :=
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) eq).eq_of_lt_of_lt
      (tableEval_lt ..) (tableEval_lt ..)
  simp only [nodes,leaves] at fit
  have v := prev d live.down a b (by unfold leaves; omega) h
  exact fun X op ld x ↦ congrArg (fun y ↦ op y x) (v X op ld x)

end Period32.Power
