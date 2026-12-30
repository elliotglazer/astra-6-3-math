import Period32.Tests

/-! Finite tests for all lengths and unbounded periods.
The forward construction uses Dougherty and Jech's common prefixes and
term survival, as formalized in Q5Bounds. -/
namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

def Unbounded := ∀ k : Nat, ∃ d, 2^k ≤ period d 1

/-- Along the left branch of a nonvanishing term, prefix values strictly
increase until the root. -/
private theorem branch {s : Nat} (t : FiniteTable s) {a w : LDTerm} (pa : Prefix a w)
    (nz : ∀ u : LDTerm, u.depth ≤ w.depth → u.tableEval t ≠ 0) :
    a = w ∨ a.tableEval t < w.tableEval t := by
  induction pa with
  | self => exact Or.inl rfl
  | @left u p v ih =>
    have le : u.depth ≤ (app u v).depth := (Nat.le_max_left ..).trans (Nat.le_succ _)
    have lt : u.tableEval t < (app u v).tableEval t :=
      (t.row_grows (u.tableEval t) (v.tableEval t) (tableEval_lt ..)).resolve_left
        (nz _ le_rfl)
    right
    rcases ih (fun a h ↦ nz _ (h.trans le)) with rfl|h
    · exact lt
    · exact h.trans lt

private theorem separateBranch {s : Nat} (t : FiniteTable s) {w a b : LDTerm}
    (pa : Prefix a w) (pb : Prefix b w)
    (nz : ∀ u : LDTerm, u.depth ≤ w.depth → u.tableEval t ≠ 0)
    (eq : a.tableEval t = b.tableEval t) : a = b := by
  induction w with
  | gen => cases pa; cases pb; rfl
  | app u v ih _ =>
    cases pa with
    | self => exact ((branch t pb nz).resolve_right (by omega)).symm
    | left pa =>
      cases pb with
      | self => exact (branch t (.left pa v) nz).resolve_right (by omega)
      | left pb =>
        have le : u.depth ≤ (app u v).depth := (Nat.le_max_left ..).trans (Nat.le_succ _)
        exact ih pa pb (fun _ h ↦ nz _ (h.trans le))

theorem pairTest (h : Unbounded) (a b : LDTerm) :
    ∃ d, ∀ e ≥ d, a.tableEval (tables e) = b.tableEval (tables e) → Valid a b := by
  obtain ⟨w,u,v,au,bv,pu,pv⟩ := commonPrefixes a b
  let f := fun k ↦ (h k).choose
  have all (k p : Nat) (hp : (tables (f k)).FirstZero 1 p) : 2^k ≤ p :=
    (h k).choose_spec.trans ((tables (f k)).firstZero_le_of_zero (period_spec _ 1)
      hp.1 hp.2.1)
  let d := level f w.depth
  let t := tables d
  refine ⟨d,?_⟩
  intro e le eq X op ld x
  have aux : u.tableEval t = v.tableEval t :=
    (au.eval_eq t.mul_distrib (1 % 2^d)).symm.trans
      ((liftEquality le eq).trans (bv.eval_eq t.mul_distrib _))
  have uv := separateBranch t pu pv (survivesAtLevel tables f all w.depth) aux
  exact (au.eval_eq ld x).trans ((congrArg (LDTerm.eval op x) uv).trans (bv.eval_eq ld x).symm)

private theorem uniform {P : LDTerm → Nat → Prop} (l : List LDTerm)
    (h : ∀ t, ∃ d, ∀ e ≥ d, P t e) :
    ∃ d, ∀ e ≥ d, ∀ t ∈ l, P t e := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons t l ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨m,hm⟩ := h t
    refine ⟨max d m,?_⟩
    intro e he u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hm _ (by omega)
    · exact hd _ (by omega) _ hu

theorem allTests (h : Unbounded) (k : Nat) : ∃ d, At d k := by
  let pool := (List.range k).flatMap (Check.trees k)
  have mem (a : LDTerm) (fit : leaves a ≤ k) : a ∈ pool := by
    have lt : nodes a < k := fit
    exact List.mem_flatMap.mpr ⟨nodes a,List.mem_range.mpr lt,Check.mem a _ lt⟩
  have aux (a : LDTerm) := uniform (P := fun b e ↦
    a.tableEval (tables e) = b.tableEval (tables e) → Valid a b) pool (pairTest h a)
  obtain ⟨d,hd⟩ := uniform (P := fun a e ↦ ∀ b ∈ pool,
    a.tableEval (tables e) = b.tableEval (tables e) → Valid a b) pool aux
  exact ⟨d,fun a b fit ↦ hd d le_rfl a (mem _ (by omega)) b (mem _ (by omega))⟩

theorem combCost (n : Nat) : leaves (app (comb n) gen) + leaves gen = n + 3 := by
  have count : nodes (comb n) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [comb,nodes,ih,Nat.zero_add]
  simp only [leaves,nodes,count]

theorem necessary {n d : Nat} (ok : At d (n+3)) : (comb n).tableEval (tables d) ≠ 0 :=
  fun z ↦ invalid _ (ok _ _ (combCost n).le ((restore d _).mpr z))

theorem depthBound {n d : Nat} (h : (comb n).tableEval (tables d) ≠ 0) : n < d := by
  have pos {k m : Nat} (nz : (comb k).tableEval (tables m) ≠ 0) : 0 < m := by
    cases m with
    | zero => exact (nz (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (tableEval_lt _ _)))).elim
    | succ m => exact Nat.zero_lt_succ _
  induction n generalizing d with
  | zero => exact pos h
  | succ n ih =>
    obtain ⟨e,_,eq⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have v := (not_congr (peel eq n)).mp h
    have lt : 1 < 2^d := Nat.one_lt_two_pow (pos h).ne'
    have bound := period_bound (tables d) lt (period_spec d 1)
    rw [eq] at bound
    have ed : e < d := Nat.lt_of_not_ge fun le ↦ by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) le
      omega
    exact Nat.lt_of_le_of_lt (ih v) ed

/-- One test for all equations at each length, even though validity
ranges over all left-distributive operations. -/
theorem total_iff : (∀ k, ∃ m, Fits k m) ↔ Unbounded := by
  constructor
  · intro h k
    obtain ⟨_,fit⟩ := h (k+1+3)
    obtain ⟨d,_,ok⟩ := restrictFits fit
    obtain ⟨e,_,eq⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    have lt := depthBound ((not_congr (peel eq k)).mp (necessary ok))
    exact ⟨d,eq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) lt.le⟩
  · intro h k
    obtain ⟨d,hd⟩ := allTests h k
    exact ⟨_,standardFits hd⟩

/-- Exact thresholds for the obstructions (u_n * x = x).
A length n+3 test on a cycle of size 2^d must have d ≥ q^[n](1). -/
theorem combThreshold (q : Nat → Nat)
    (least : ∀ k d, q k ≤ d ↔ 2^k ≤ period d 1) (n d : Nat) :
    (comb n).tableEval (tables d) ≠ 0 ↔ q^[n] 1 ≤ d := by
  induction n generalizing d with
  | zero =>
    change 1 % 2^d ≠ 0 ↔ 1 ≤ d
    cases d with
    | zero => decide
    | succ d =>
      rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : d+1 ≠ 0))]
      omega
  | succ n ih =>
    obtain ⟨e,_,eq⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    rw [Ne,peel eq n,← Ne,ih,Function.iterate_succ_apply',least,eq,
      Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

end Period32.Power
