import Period32.Numerals

/-! Extremal values of bracketings in a table where the right comb survives. -/
namespace Period32.Power
open Q5Bounds LDTerm
namespace Initial

/-- Number of edges on the path to the rightmost leaf. -/
def rightHeight : LDTerm → Nat
  | gen => 0
  | app _ b => rightHeight b + 1

theorem height_fit (t : LDTerm) : rightHeight t ≤ t.depth := by
  induction t with
  | gen => exact le_rfl
  | app a b _ h => exact Nat.succ_le_succ (h.trans (Nat.le_max_right ..))

theorem height_comb (n : Nat) : rightHeight (comb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [comb,rightHeight,ih]

variable {n d : Nat} {t : LDTerm}

/-- Among trees of height at most n, the rightmost path detects exactly
the equational class of the nth right comb. -/
theorem rightClass (fit : t.depth ≤ n) : Valid t (comb n) ↔ rightHeight t = n := by
  constructor
  · intro h
    let op : Nat → Nat → Nat := fun _ b ↦ b+1
    have eq (u : LDTerm) : u.eval op 0 = rightHeight u := by
      induction u with
      | gen => rfl
      | app _ _ _ ih => exact congrArg Nat.succ ih
    simpa only [eq,height_comb] using h Nat op (fun _ _ _ ↦ rfl) 0
  · intro ht
    induction t generalizing n with
    | gen =>
      subst n
      exact fun _ _ _ _ ↦ rfl
    | app a b _ ih =>
      rw [rightHeight] at ht
      subst n
      rw [depth] at fit
      intro X op ld x
      rw [eval,ih (by omega) rfl X op ld x]
      exact absorb ld x _ _ (by omega)

/-- In a surviving table, at depth at most n the largest value is u_n.
Its entire fiber is the equational class of u_n. -/
theorem ceiling (live : Live n d) (fit : t.depth ≤ n) :
    val d t ≤ val d (comb n) ∧
    (val d t = val d (comb n) ↔ rightHeight t = n) := by
  induction n generalizing d t with
  | zero =>
    cases t with
    | gen => exact ⟨le_rfl,iff_of_true rfl rfl⟩
    | app a b => simp [depth] at fit
  | succ n ih =>
    by_cases h : rightHeight t = n+1
    · have eq : val d t = val d (comb (n+1)) :=
        (rightClass fit).mpr h _ _ (tables d).mul_distrib _
      exact ⟨eq.le,iff_of_true eq h⟩
    suffices lt : val d t < val d (comb (n+1)) from ⟨lt.le,iff_of_false lt.ne h⟩
    cases t with
    | gen =>
      rw [← actComb (a:=gen) (Nat.zero_le n)]
      exact ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left
        (fun z ↦ live ((actComb (a:=gen) (Nat.zero_le n)).symm.trans z))
    | app a b =>
      rw [depth] at fit
      have left : a.depth ≤ n := by omega
      have right : b.depth ≤ n := by omega
      obtain ⟨e,le,ok,hp⟩ := scale live left
      obtain ⟨lte,eq⟩ := ih ok right
      have lt := Nat.lt_of_le_of_ne lte (fun same ↦ h (congrArg Nat.succ (eq.mp same)))
      rw [← actComb left]
      change (tables d).mul (val d a) (val d b) < _
      have proj (u : LDTerm) : val d u % 2^e = val e u := tableEval_project tables le u
      rw [(tables d).reduce_period hp.2.1 (val d b),
        (tables d).reduce_period hp.2.1 (val d (comb n)),proj,proj]
      exact (tables d).firstZero_strict hp (Nat.pos_of_ne_zero (ok.protect right)) lt
        (tableEval_lt ..)

theorem uniqueRight (fit : nodes t = n) : rightHeight t = n ↔ t = comb n := by
  refine ⟨?_,fun h ↦ h ▸ height_comb n⟩
  intro eq
  induction t generalizing n with
  | gen => subst n; rfl
  | app a b _ ih =>
    rw [nodes] at fit
    rw [rightHeight] at eq
    have := (height_fit b).trans (atDepth b)
    cases a with
    | app u v => rw [nodes] at fit; omega
    | gen =>
      rw [nodes] at fit
      rw [ih (n:=nodes b) rfl (by omega),show n = nodes b + 1 by omega]
      rfl

/-- With exactly n+1 leaves, the two extremizers are syntactically unique. -/
theorem extrema (live : Live n d) (fit : nodes t = n) :
    n+1 ≤ val d t ∧ val d t ≤ val d (comb n) ∧
    (val d t = n+1 ↔ t = LDTerm.numeral n) ∧
    (val d t = val d (comb n) ↔ t = comb n) := by
  have dep := (atDepth t).trans fit.le
  obtain ⟨hi,eq⟩ := ceiling live dep
  refine ⟨?_,hi,?_,eq.trans (uniqueRight fit)⟩
  · rcases gap live dep with ⟨i,le,rfl⟩|large
    · rw [nodes_L] at fit
      exact (value live le).symm ▸ (by omega)
    · by_cases h : 2 ≤ n
      · exact (edge live h).le.trans large
      · cases t with
        | gen => rw [live.gen]; simp [nodes] at fit; omega
        | app a b =>
          cases a <;> cases b <;> simp only [nodes] at fit
          · exact (value live (i:=1) (by omega)).ge.trans' (by omega)
          all_goals omega
  · rw [← value live (i:=n) le_rfl]
    exact ⟨recognize live (dep.trans (Nat.le_succ _)) le_rfl,fun e ↦ congrArg _ e⟩

end Initial
end Period32.Power
