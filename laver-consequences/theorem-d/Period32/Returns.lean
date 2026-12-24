import Period32.Rigidity

/-! For equations with one side a variable, the exact bound and uniqueness
of the first obstruction hold without any length cutoff. -/
namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

variable {d n : Nat} {a b : LDTerm}

private theorem evenRow (h : 0 < d) (t : LDTerm) : val d (app gen t) % 2 = 0 := by
  have div : 2 ∣ 2^d := dvd_pow_self _ (by omega)
  change (tables d).mul (1 % 2^d) (val d t) % 2 = 0
  rw [mul_mod_left,(tables d).projection (tables 1) div]
  have g := (tables 1).row_grows 1 (val d t) (by decide)
  have := (tables 1).mul_lt 1 (val d t)
  simp only [pow_one] at this
  omega

private theorem room (live : Live (n+1) d) (fit : nodes a ≤ n+1) :
    val d a + 1 < 2^d := by
  have pos : 0 < d := Nat.zero_lt_of_lt (depthBound live)
  have even : 2^d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have gap (t : LDTerm) (depth : t.depth ≤ n) : val d t < val d (comb (n+1)) := by
    rw [← actComb depth]
    exact ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left
      (fun z ↦ live ((actComb depth).symm.trans z))
  have last : val d (comb (n+1)) + 1 < 2^d := by
    have h : val d (comb (n+1)) % 2 = 0 := evenRow pos (comb n)
    have := tableEval_lt (tables d) (comb (n+1))
    unfold val at *
    omega
  cases a with
  | gen => exact (Nat.succ_le_of_lt (gap gen (Nat.zero_le _))).trans_lt (by omega)
  | app u v =>
    cases u with
    | gen =>
      have e := evenRow pos v
      have := tableEval_lt (tables d) (app gen v)
      unfold val at *
      omega
    | app p q =>
      cases v with
      | gen =>
        have h := gap (app p q) ((atDepth _).trans (by simp [nodes] at fit ⊢; omega))
        change (tables d).mul (val d (app p q)) (val d gen) + 1 < _
        rw [live.gen,mul_one,Nat.mod_eq_of_lt (by omega : val d (app p q) + 1 < 2^d)]
        omega
      | app v w =>
        have h := gap (app (app p q) (app v w)) (by
          have := atDepth (app p q)
          have := atDepth (app v w)
          simp only [depth,nodes] at *
          omega)
        omega

/-- Only the right comb can be the first tree to reach zero. -/
theorem firstZeroTree (live : Live n d) (fit : nodes a ≤ n+1)
    (zero : val d a = 0) : a = comb (n+1) := by
  induction n generalizing d a with
  | zero =>
    cases a with
    | gen => exact (live zero).elim
    | app a b =>
      cases a <;> cases b <;> simp only [nodes] at fit <;> first | rfl | omega
  | succ n ih =>
    cases a with
    | gen => exact (live.protect (a:=gen) (Nat.zero_le _) zero).elim
    | app a b =>
      cases a with
      | gen =>
        obtain ⟨e,le,h⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
        have nz : Live n e := (not_congr (peel h n)).mp live
        change (tables d).mul (1 % 2^d) (val d b) = 0 at zero
        rw [mul_mod_left,(tables d).firstZero_iff_mod (period_spec d 1),h,
          show val d b % 2^e = val e b from tableEval_project tables le b] at zero
        exact congrArg (app gen) (ih nz (by simp only [nodes] at fit; omega) zero)
      | app p q =>
        cases b with
        | gen =>
          have h := room live (a:=app p q) (by simp only [nodes] at fit ⊢; omega)
          change (tables d).mul (val d (app p q)) (val d gen) = 0 at zero
          rw [live.gen,mul_one,Nat.mod_eq_of_lt h] at zero
          omega
        | app v w =>
          apply False.elim
          apply live.protect _ zero
          have := atDepth (app p q)
          have := atDepth (app v w)
          simp only [depth,nodes] at *
          omega

/-- At the next length there is at most one new equation with the generator. -/
theorem firstReturnTree (live : Live n d) (fit : nodes a ≤ n+2) (ne : a ≠ gen) :
    val d a = val d gen ↔ a = app (comb (n+1)) gen ∧ ¬ Live (n+1) d := by
  constructor
  · intro e
    cases a with
    | gen => exact (ne rfl).elim
    | app a b =>
      change (tables d).mul (val d a) (val d b) = val d gen at e
      rw [live.gen] at e
      have z : val d a = 0 := by
        rcases (tables d).row_grows (val d a) (val d b) (tableEval_lt ..) with h|h <;> omega
      rw [nodes] at fit
      have eq := firstZeroTree live (by omega) z
      subst a
      refine ⟨?_,fun h ↦ h z⟩
      have bound := combCost (n+1)
      simp only [leaves,nodes] at bound
      cases b with
      | gen => rfl
      | app u v => rw [nodes] at fit; omega
  · rintro ⟨rfl,h⟩
    exact (restore ..).mpr (not_ne_iff.mp h)

/-- Testing just equations t(x) = x. Every nontrivial such identity fails
in the constant-zero algebra at 1. -/
def NoReturn {X : Type} (op : X → X → X) (x : X) (n : Nat) :=
  ∀ a : LDTerm, nodes a ≤ n+1 → a ≠ gen → a.eval op x ≠ x

theorem noReturn_iff (d n : Nat) :
    NoReturn (tables d).mul ((tables d).numeral 1).val n ↔ Live n d := by
  constructor
  · intro h z
    have fit := combCost n
    simp only [leaves,nodes] at fit
    exact h (app (comb n) gen) (by simp only [nodes]; omega) (by simp) ((restore ..).mpr z)
  · intro live a fit ne
    cases a with
    | gen => exact (ne rfl).elim
    | app a b => exact notGen live (by rw [nodes] at fit; omega)

variable {X : Type} {op : X → X → X} {x : X}

/-- No finiteness or injectivity away from the orbit is needed. -/
theorem cyclicReturns (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x) (n : Nat) :
    NoReturn op x n ↔ op ((comb n).eval op x) x ≠ x := by
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  change NoReturn op (c 1) n ↔
    (app (comb n) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [Ne,cycleEq ld cyc,restore]
  change NoReturn op (c 1) n ↔ Live n d
  rw [← noReturn_iff]
  exact forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    not_congr (cycleEq ld cyc a gen)

theorem uniqueReturn (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x)
    (ok : NoReturn op x n) (fit : nodes a ≤ n+2) (ne : a ≠ gen) :
    a.eval op x = x ↔ a = app (comb (n+1)) gen ∧ ¬ NoReturn op x (n+1) := by
  rw [cyclicReturns ld ret] at ok ⊢
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary t
  have live : Live n d := by
    intro z
    exact ok ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr z))
  change a.eval op (c 1) = gen.eval op (c 1) ↔ _ ∧
    ¬ (app (comb (n+1)) gen).eval op (c 1) ≠ gen.eval op (c 1)
  rw [cycleEq ld cyc,Ne,cycleEq ld cyc,restore]
  exact firstReturnTree live fit ne

def ReturnSize (n m : Nat) : Prop :=
  ∃ (f : Fin m → Fin m → Fin m) (z : Fin m), LD f ∧
    (∃ j : Nat, 0 < j ∧ (fun y ↦ f y z)^[j] z = z) ∧ NoReturn f z n

/-- Even with arbitrary extra points and only periodicity at the test point,
the exact size formula for the return equations has no cutoff. -/
theorem returnSizes {m : Nat} :
    ReturnSize n m ↔ ∃ d, Chain n d ∧ 2^d ≤ m := by
  constructor
  · rintro ⟨f,z,ld,ret,ok⟩
    rw [cyclicReturns ld ret] at ok
    obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
    obtain ⟨t,_⟩ := Orbit.restrict ld cyc
    obtain ⟨d,_,rfl⟩ := Cyclic.binary t
    have live : Live n d := fun h ↦
      ok ((cycleEq ld cyc (app (comb n) gen) gen).mpr ((restore ..).mpr h))
    obtain ⟨e,le,p⟩ := live.chain
    have inj : Function.Injective (fun i : Fin (2^d) ↦ c i.val) :=
      fun i j eq ↦ Fin.ext (cyc.inj _ _ i.isLt j.isLt eq)
    refine ⟨e,p,(Nat.pow_le_pow_right (by decide : 0 < 2) le).trans ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  · rintro ⟨d,p,lo⟩
    induction lo with
    | refl =>
      have h := (p.live_iff d).mpr le_rfl
      refine ⟨_,_,(tables d).left_distrib,returns (cancel d),?_⟩
      rw [cyclicReturns (tables d).left_distrib (returns (cancel d))]
      exact fun e ↦ h ((restore ..).mp ((cycleEq (tables d).left_distrib (standard d)
        (app (comb n) gen) gen).mp e))
    | @step m le ih =>
      obtain ⟨f,z,ld,⟨j,pos,r⟩,ok⟩ := ih
      have lift (i : Nat) : (fun y ↦ Padding.add f y z.succ)^[i] z.succ =
          ((fun y ↦ f y z)^[i] z).succ := by
        induction i with
        | zero => rfl
        | succ i hi =>
          rw [Function.iterate_succ_apply',hi,Function.iterate_succ_apply']
          simp only [Padding.add,Fin.cases_succ]
      refine ⟨_,_,Padding.dist ld,⟨j,pos,(lift j).trans (congrArg Fin.succ r)⟩,?_⟩
      intro a fit ne e
      rw [Padding.eval] at e
      exact ok a fit ne (Fin.succ_injective _ e)

/-- At a periodic point there is exactly one shortest nontrivial tree
evaluating to that point. Its shape is determined by its length. -/
theorem shortestReturn (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x) :
    ∃ k : Nat, ∀ t : LDTerm, nodes t ≤ k+1 → t ≠ gen →
      (t.eval op x = x ↔ t = app (comb k) gen) := by
  classical
  have some : ∃ k, ¬ NoReturn op x k := by
    obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
    obtain ⟨t,_⟩ := Orbit.restrict ld cyc
    obtain ⟨d,_,rfl⟩ := Cyclic.binary t
    refine ⟨d,?_⟩
    rw [cyclicReturns ld ret]
    intro h
    have live : Live d d := fun z ↦
      h ((cycleEq ld cyc (app (comb d) gen) gen).mpr ((restore ..).mpr z))
    exact (Nat.lt_irrefl d) (depthBound live)
  have fail := Nat.find_spec some
  refine ⟨Nat.find some,?_⟩
  generalize e : Nat.find some = k at fail ⊢
  intro t fit ne
  cases k with
  | zero =>
    have r : op x x = x := by
      rw [cyclicReturns ld ret] at fail
      exact not_ne_iff.mp fail
    cases t with
    | gen => exact (ne rfl).elim
    | app a b =>
      cases a <;> cases b <;> simp only [nodes] at fit
      · exact iff_of_true r rfl
      all_goals omega
  | succ k =>
    have ok : NoReturn op x k :=
      of_not_not (Nat.find_min some (show k < Nat.find some by omega))
    rw [uniqueReturn ld ret ok fit ne,and_iff_left fail]

theorem cyclePeriod {m : Nat} {c : Nat → X} (cyc : Orbit.Cycle op m c) (j : Nat) :
    (fun y ↦ op y (c 1))^[j] (c 1) = c 1 ↔ m ∣ j := by
  have step (i : Nat) : (fun y ↦ op y (c 1))^[i] (c 1) = c (1+i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,cyc.step,Nat.add_assoc]
  rw [step,← cyc.reduce (1+j)]
  constructor
  · intro e
    have eq := cyc.inj _ _ (Nat.mod_lt _ cyc.pos) (Nat.mod_lt _ cyc.pos)
      (e.trans (cyc.reduce 1).symm)
    have h : Nat.ModEq m (1+j) (1+0) := eq
    have z : Nat.ModEq m j 0 := Nat.ModEq.add_left_cancel (Nat.ModEq.refl 1) h
    exact Nat.dvd_of_mod_eq_zero z
  · intro e
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd e,Nat.add_zero,Nat.mod_mod,cyc.reduce]

/-- The test also has a description using only the divisibility of
ordinary return times, with no search over binary trees. -/
theorem returnDivisibility (ld : LD op)
    (ret : ∃ m : Nat, 0 < m ∧ (fun y ↦ op y x)^[m] x = x) (n : Nat) :
    NoReturn op x n ↔ ∃ d, Chain n d ∧
      ∀ j : Nat, (fun y ↦ op y x)^[j] x = x → 2^d ∣ j := by
  rw [cyclicReturns ld ret]
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨t,_⟩ := Orbit.restrict ld cyc
  obtain ⟨e,_,rfl⟩ := Cyclic.binary t
  change (app (comb n) gen).eval op (c 1) ≠ gen.eval op (c 1) ↔ _
  rw [Ne,cycleEq ld cyc,restore]
  constructor
  · intro live
    obtain ⟨d,le,p⟩ := Live.chain (n:=n) (j:=e) live
    exact ⟨d,p,fun j h ↦ dvd_trans (Nat.pow_dvd_pow _ le) ((cyclePeriod cyc j).mp h)⟩
  · rintro ⟨d,p,div⟩
    have le := Nat.le_of_dvd (tables e).positive (div (2^e)
      ((cyclePeriod cyc _).mpr dvd_rfl))
    exact (p.live_iff e).mpr ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)

end Period32.Power
