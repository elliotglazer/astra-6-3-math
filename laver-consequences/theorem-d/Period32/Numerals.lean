import Period32.Returns

/-! A test against the initial orbit. In this file L i is the left-associated
tree on i+1 leaves, so it takes value i+1 before the cycle wraps. -/
namespace Period32.Power
open Q5Bounds LDTerm

namespace Initial
local notation "L" => LDTerm.numeral

variable {n d i j : Nat} {a b t : LDTerm}

theorem nodes_L (i : Nat) : nodes (L i) = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [LDTerm.numeral,nodes,ih,Nat.add_zero]

theorem space (live : Live n d) : n+1 < 2^d :=
  Nat.lt_of_le_of_lt (depthBound live) (Nat.lt_two_pow_self (n:=d))

theorem value (live : Live n d) (h : i ≤ n) : val d (L i) = i+1 :=
  (numeral_eval _ _).trans (Nat.mod_eq_of_lt
    ((Nat.succ_le_succ h).trans_lt (space live)))

/-- The period of a row of depth at most n is itself the size of a table
where the preceding comb survives. -/
theorem scale (live : Live (n+1) d) (fit : a.depth ≤ n) :
    ∃ e ≤ d, Live n e ∧ (tables d).FirstZero (val d a) (2^e) := by
  obtain ⟨p,hp⟩ := (tables d).exists_firstZero (val d a)
  obtain ⟨e,le,rfl⟩ := FiniteTable.period_is_power_two tables d _ p hp
  refine ⟨e,le,?_,hp⟩
  intro z
  apply live
  rw [← actComb fit]
  exact ((tables d).firstZero_iff_mod hp _).mpr ((tableEval_project tables le _).trans z)

theorem longRow (live : Live n d) (pos : 0 < i) (fit : i ≤ n) :
    ∃ p, (tables d).FirstZero i p ∧ n < p := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e,_,nz,hp⟩ := scale live (a:=L (i-1)) (by rw [numeral_depth]; omega)
    rw [value live (by omega),Nat.sub_add_cancel pos] at hp
    exact ⟨_,hp,space nz⟩

/-- Along the first n rows the second column is nonincreasing. -/
theorem second (live : Live n d) (pos : 0 < i) (fit : i ≤ n) :
    (tables d).mul n 2 ≤ (tables d).mul i 2 := by
  induction fit using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih =>
    have lt := space live
    obtain ⟨p,hp,lo⟩ := longRow live (i:=i+1) (by omega) hi
    refine (ih (by omega)).trans ?_
    rw [show (tables d).mul i 2 = (tables d).mul (i+1) (i+1) by
      rw [(tables d).row_recurrence i 1,(tables d).mul_one,Nat.mod_eq_of_lt (by omega)]]
    rcases Nat.eq_or_lt_of_le (show 2 ≤ i+1 by omega) with eq|h
    · exact le_of_eq (congrArg ((tables d).mul (i+1)) eq)
    · exact ((tables d).firstZero_strict hp (by decide) h (by omega)).le

theorem edge (live : Live n d) (h : 2 ≤ n) : n+1 < (tables d).mul n 2 := by
  obtain ⟨p,hp,lo⟩ := longRow live (i:=n) (by omega) le_rfl
  have lt := (tables d).firstZero_strict hp (by decide : 0 < 1) (by decide : 1 < 2)
    (by omega)
  rwa [(tables d).mul_one,Nat.mod_eq_of_lt (space live)] at lt

private theorem noOne (live : Live n d) (fit : (app a b).depth ≤ n+1) :
    val d (app a b) ≠ 1 := by
  have nz := live.protect (a:=a) (by simp only [depth] at fit; omega)
  change (tables d).mul (val d a) (val d b) ≠ 1
  rcases (tables d).row_grows (val d a) (val d b) (tableEval_lt ..) with h|h <;> omega

theorem column (live : Live n d) (pos : 0 < i) (fit : i ≤ n)
    (small : (app a b).depth ≤ n)
    (nz : (tables d).mul i (val d (app a b)) ≠ 0) :
    (tables d).mul i 2 ≤ (tables d).mul i (val d (app a b)) ∧
    i+1 < (tables d).mul i (val d (app a b)) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e,le,h,hp⟩ := scale live (a:=L (i-1)) (by rw [numeral_depth]; omega)
    rw [value live (by omega),Nat.sub_add_cancel pos] at hp
    rw [(tables d).reduce_period hp.2.1 (val d (app a b)),
      show val d (app a b) % 2^e = val e (app a b)
      from tableEval_project tables le _] at nz ⊢
    have lt : val e (app a b) < 2^e := tableEval_lt ..
    have ne : val e (app a b) ≠ 0 := fun eq ↦
      nz (by rw [eq,(tables d).mul_zero])
    have notOne := noOne h small
    have first := (tables d).firstZero_strict hp (by decide : 0 < 1)
      (show 1 < val e (app a b) by omega) lt
    rw [(tables d).mul_one,Nat.mod_eq_of_lt
      ((Nat.succ_le_succ fit).trans_lt (space live))] at first
    refine ⟨?_,first⟩
    rcases Nat.eq_or_lt_of_le (show 2 ≤ val e (app a b) by omega) with eq|gt
    · exact le_of_eq (congrArg ((tables d).mul i) eq)
    · exact ((tables d).firstZero_strict hp (by decide) gt lt).le

/-- At depth n, every tree other than a left comb has value at least n * 2
in the table. This bound is attained by the product of the n-leaf numeral
and the two-leaf numeral. -/
theorem gap (live : Live n d) (fit : t.depth ≤ n) :
    (∃ i ≤ n, t = L i) ∨ (tables d).mul n 2 ≤ val d t := by
  induction t with
  | gen => exact .inl ⟨0,Nat.zero_le _,rfl⟩
  | app a b ha _ =>
    have f := fit
    rw [depth] at f
    rcases ha (by omega) with ⟨i,_,rfl⟩|large
    · rw [numeral_depth] at f
      cases b with
      | gen => exact .inl ⟨i+1,by omega,rfl⟩
      | app b c =>
        right
        have h : val d (app (L i) (app b c)) =
            (tables d).mul (i+1) (val d (app b c)) :=
          congrArg (fun z ↦ (tables d).mul z (val d (app b c))) (value live (by omega))
        rw [h]
        have nz := live.protect fit
        rw [h] at nz
        exact (second live (i:=i+1) (by omega) (by omega)).trans
          (column live (by omega) (by omega) (by omega) nz).1
    · right
      have gt : val d a < val d (app a b) :=
        ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left (live.protect fit)
      exact large.trans gt.le

theorem sharp (live : Live n d) (lo : 2 ≤ n) :
    ∃ t : LDTerm, t.depth = n ∧ (∀ i, t ≠ L i) ∧ val d t = (tables d).mul n 2 := by
  refine ⟨app (L (n-1)) (L 1),?_,?_,?_⟩
  · rw [depth,numeral_depth,numeral_depth]
    omega
  · intro i
    cases i <;> simp [LDTerm.numeral]
  · change (tables d).mul (val d (L (n-1))) (val d (L 1)) = _
    rw [value live (by omega),value live (by omega),Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem beyond (live : Live n d) (pos : 0 < i) (fit : i ≤ n)
    (small : (app a b).depth ≤ n)
    (nz : (tables d).mul i (val d (app a b)) ≠ 0) :
    n+1 < (tables d).mul i (val d (app a b)) := by
  have bounds := column live pos fit small nz
  by_cases h : 2 ≤ n
  · exact (edge live h).trans_le ((second live pos fit).trans bounds.1)
  · omega

/-- One more depth level is available for recognizing the initial numerals.
A product at this depth can vanish but cannot imitate a short numeral. -/
theorem recognize (live : Live n d) (fit : t.depth ≤ n+1) (short : i ≤ n)
    (eq : val d t = val d (L i)) : t = L i := by
  rw [value live short] at eq
  induction t generalizing i with
  | gen =>
    rw [live.gen] at eq
    rw [show i = 0 by omega]; rfl
  | app a b ha _ =>
    have f := fit
    rw [depth] at f
    have nz := live.protect (a:=a) (by omega)
    change (tables d).mul (val d a) (val d b) = i+1 at eq
    have gt := (tables d).row_grows (val d a) (val d b) (tableEval_lt ..)
    have lo : 0 < val d a := by omega
    have hi : val d a ≤ i := by omega
    have left := ha (by omega) (i:=val d a - 1) (by omega) (by omega)
    cases b with
    | gen =>
      have room := space live
      rw [live.gen,FiniteTable.mul_one,Nat.mod_eq_of_lt (by omega : val d a + 1 < 2^d)] at eq
      cases i with
      | zero => omega
      | succ i =>
        rw [show val d a - 1 = i by omega] at left
        rw [left]; rfl
    | app b c =>
      have h := beyond live lo (hi.trans short) (a:=b) (b:=c) (by omega) (by omega)
      omega

end Initial
end Period32.Power
