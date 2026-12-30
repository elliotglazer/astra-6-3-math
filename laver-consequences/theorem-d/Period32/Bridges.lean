import Period32.Fourteen
import Period32.Marked

/-! Strict comparisons for the exceptional pairs. -/
namespace Period32.Power.Fourteen
open Q5Bounds LDTerm FiniteTable
variable {d n : Nat} {a b c : LDTerm}

/-- Strict comparison of surviving columns in the table of the row period. -/
theorem lift_lt (live : Live (n+1) d) (fit : a.depth ≤ n) (small : b.depth ≤ n)
    (lt : ∀ e, Live n e → val e b < val e c) : val d (a ◇ b) < val d (a ◇ c) := by
  let t := tables d
  obtain ⟨l,hp⟩ := t.exists_firstZero (val d a)
  obtain ⟨e,le,rfl⟩ := period_is_power_two tables d _ l hp
  have proj (u : LDTerm) : val d u % 2^e = val e u := tableEval_project tables le _
  have ok : Live n e := by
    intro bad
    apply live
    rw [← actComb fit]
    exact (t.firstZero_iff_mod hp _).mpr ((proj _).trans bad)
  change t.mul (val d a) (val d b) < t.mul (val d a) (val d c)
  rw [t.reduce_period hp.2.1 (val d b),t.reduce_period hp.2.1 (val d c),
      proj b,proj c]
  exact t.firstZero_strict hp (Nat.pos_of_ne_zero (ok.protect small)) (lt _ ok)
    (tableEval_lt ..)

private theorem overTwo (live : Live 10 d) :
    val d (comb 2) < val d r :=
  Marked.strict live le_rfl
    [1,1,1,2,2,4,8]
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16,16,32,64,128]
    (by decide +kernel)

private theorem overThree (live : Live 10 d) :
    val d (comb 3) < val d (num 5 ◇ s) :=
  Marked.strict live le_rfl
    [1,1,1,2,2,4,8,3,3,5,9]
    [3,1,1,1,2]
    (by decide +kernel)

private theorem large (live : Live 11 d) :
    val d r < val d (gen ◇ (gen ◇ num 4)) :=
  Marked.strict live (by decide : 10 ≤ 11)
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16]
    [1,1,1,2,2,4,8,3,5,9,9,17,33,1,2,2,2,4,8,16,16,32,64,128,256,33024,256,512,1024,2048,
      4096,8192,16384]
    (by decide +kernel)

private theorem last (live : Live 11 d) :
    val d q < val d p :=
  Marked.strict live (by decide : 10 ≤ 11)
    [18,2,4,8]
    [1,5,1,2,18,2,4,8,8,16,32,64]
    (by decide +kernel)

private theorem square (live : Live 11 d) :
    val d (s ◇ comb 2) < val d (comb 4) :=
  Marked.strict live (by decide : 10 ≤ 11)
    [3,3,3,5,5,9,17,1,2,4,8,40,8,16]
    [1,1,1,2,2,4,3,3,5,7,3,1,1,1,2,4,4,8,16,32,2080,32,64,128,256,512,1024]
    (by decide +kernel)

private theorem five (live : Live 11 d) :
    val d r < val d (comb 5) :=
  Marked.strict live (by decide : 10 ≤ 11)
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16]
    [1,1,1,2,2,4,8,3,3,5,9,7,3,1,1,1,2,4,8,8,16,32,64,128,16512,128,256,512,1024,2048,4096,8192]
    (by decide +kernel)

private theorem third (live : Live 11 d) :
    val d (gen ◇ (w ◇ gen ◇ gen ◇ gen ◇ gen)) < val d (comb 3) :=
  Marked.strict live (by decide : 10 ≤ 11)
    []
    [3,3,3,3,5,9,9,17,33,65,65,129,257,513,1025,1025,2049,4097,8193,16385,32769,1,2,4,8,
      16,32,64,128,256,512,1024,2048,4096,8192,16384]
    (by decide +kernel)

private theorem four (live : Live 11 d) :
    val d r < val d (comb 4) :=
  Marked.strict live (by decide : 10 ≤ 11)
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16]
    [1,1,1,2,2,4,8,3,3,5,9,7,3,1,1,1,2,4,8,8,16,32,64,128,16512,128,256,512,1024,2048,4096,8192]
    (by decide +kernel)

private theorem dist (d : Nat) (a b c : LDTerm) :
    val d (a ◇ (b ◇ c)) = val d ((a ◇ b) ◇ (a ◇ c)) :=
  (tables d).mul_distrib ..

/-- Insert 5 * u₃ = 6 * r between 6 * u₂ and u₄. -/
theorem six (live : Live 11 d) : val d (num 6 ◇ comb 2) < val d (comb 4) := by
  calc
    _ < val d (num 6 ◇ r) :=
      lift_lt (n:=10) live (by decide) (by decide) (fun _ ↦ overTwo)
    _ = val d (num 5 ◇ comb 3) := (dist d (num 5) gen (comb 2)).symm
    _ < val d (num 5 ◇ (num 5 ◇ s)) :=
      lift_lt (n:=10) live (by decide) (by decide) (fun _ ↦ overThree)
    _ = val d (num 5 ◇ (num 4 ◇ comb 2)) :=
      congrArg ((tables d).mul (val d (num 5))) (dist d (num 4) gen (num 2)).symm
    _ = val d (num 4 ◇ comb 3) := (dist d (num 4) gen (comb 2)).symm
    _ = val d (comb 4) := actComb (a:=num 4) (n:=3) (by decide)

private theorem grows (live : Live 11 d) (h : (a ◇ b).depth ≤ 11) :
    val d a < val d (a ◇ b) :=
  ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left (live.protect h)

theorem separate (live : Live 11 d) (mem : (a,b) ∈ extra) : val d a ≠ val d b := by
  have low := overTwo live.down
  have high := four live
  have eq : val d (num 2 ◇ comb 2) = val d (comb 3) :=
    actComb (a:=num 2) (n:=2) (by decide)
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  · exact (low.trans (grows live (by decide))).ne
  · exact (low.trans ((grows live (b:=gen) (by decide)).trans (grows live (by decide)))).ne
  · exact (third live).ne'
  · exact (square live).ne'
  · exact (six live).ne'
  · exact (five live).ne'
  · have e : val d (num 2 ◇ num 2) = val d (comb 2) := (dist d gen gen gen).symm
    exact (high.trans_eq (congrArg ((tables d).mul (val d gen))
      (congrArg ((tables d).mul (val d gen)) e.symm))).ne'
  · exact (large live).ne'
  · exact (high.trans_eq (congrArg ((tables d).mul (val d gen)) eq.symm)).ne'
  · exact (high.trans_eq (actComb (a:=num 2) (n:=3) (d:=d) (by decide)).symm).ne'
  · exact (last live).ne'
  · exact (last live).ne

end Period32.Power.Fourteen
