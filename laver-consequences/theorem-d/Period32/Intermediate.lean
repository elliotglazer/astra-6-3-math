import Period32.Residual

/-! Intermediate comparisons for the fifteen-leaf layer. Moving one column
comparison to the period table avoids large common expansions. -/
namespace Period32.Power.Fifteen
open Q5Bounds LDTerm Fourteen

variable {d n : Nat} {a b t : LDTerm}

/-- Compare (a*x)*t with a*(x*b) by comparing t with a*b one level down. -/
theorem successor_lt (live : Live (n+1) d) (fit : (a ◇ gen).depth ≤ n)
    (small : t.depth ≤ n) (h : ∀ e, Live n e → val e t < val e (a ◇ b)) :
    val d (a ◇ gen ◇ t) < val d (a ◇ (gen ◇ b)) := by
  have eq : val d (a ◇ (gen ◇ b)) = val d (a ◇ gen ◇ (a ◇ b)) :=
    (tables d).mul_distrib ..
  rw [eq]
  exact lift_lt live fit small h

theorem lt_successor (live : Live (n+1) d) (fit : (a ◇ gen).depth ≤ n)
    (small : (a ◇ b).depth ≤ n) (h : ∀ e, Live n e → val e (a ◇ b) < val e t) :
    val d (a ◇ (gen ◇ b)) < val d (a ◇ gen ◇ t) := by
  have eq : val d (a ◇ (gen ◇ b)) = val d (a ◇ gen ◇ (a ◇ b)) :=
    (tables d).mul_distrib ..
  rw [eq]
  exact lift_lt live fit small h

private theorem columnTwo (live : Live 11 d) :
    val d (w ◇ gen ◇ gen ◇ num 2) < val d (comb 2 ◇ gen) :=
  Marked.strict live le_rfl
    []
    [2,2,2,2,4,8,8,16,32,64,64,128,256,512]
    (by decide +kernel)

private theorem rowTwo (live : Live 12 d) :
    val d (comb 2) < val d (w ◇ gen ◇ gen ◇ comb 2) :=
  Marked.strict live le_rfl
    [1,1,1,1,2,4,4,8,16,32,24]
    [3,3,3,3,5,9,9,17,33,65,1,2,4,8,16,32,32,32,32,64,128,128,256,512,1024,2048,2048,4096,
     8192,16384,32768,65536]
    (by decide +kernel)

private theorem lowerTwo (live : Live 11 d) :
    val d (comb 2) < val d (comb 3) :=
  Marked.strict live le_rfl
    []
    [3,1]
    (by decide +kernel)

private theorem postSeven (live : Live 12 d) :
    val d (num 6 ◇ comb 2) < val d (num 7 ◇ (gen ◇ num 3)) :=
  Marked.strict live le_rfl
    [1]
    [3,5,5,5,9,9,17,33,33,65,129,257,257,513,1025,2049,1,2,4,8,16,32,64,128,256,512,1024]
    (by decide +kernel)

private theorem rowFive (live : Live 11 d) :
    val d (comb 3) < val d (r) :=
  Marked.strict live le_rfl
    [1,1,1,2,2,4,8,3,3,5,9]
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16]
    (by decide +kernel)

private theorem rowSix (live : Live 11 d) :
    val d (comb 3) < val d (num 6 ◇ comb 2) :=
  Marked.strict live le_rfl
    [1,1,1,2,2,4,8,8,16,32,64,3,3,5,9,9,17,33,65,3,5,9,17,1,2,4,8]
    [3,3,3,5,5,9,17,17,33,65,129,1,2,4,8,16,32,64,64,64,128,128,256,512,512,1024,2048,4096,
     8192,8192,16384,32768,65536,131072,262144,393216,196608,98304,49152]
    (by decide +kernel)

private theorem rowSquare (live : Live 11 d) :
    val d (comb 2) < val d (s ◇ comb 2) :=
  Marked.strict live le_rfl
    [1,1,1,2,2,4]
    [3,3,3,5,5,9,17,1,2,4,8,40,8,16,16,32,64]
    (by decide +kernel)

private theorem rowShift (live : Live 11 d) :
    val d (comb 2) < val d (w ◇ gen ◇ comb 2) :=
  Marked.strict live le_rfl
    [1,1,1,1,2,4]
    [3,3,3,3,5,9,1,2,4,4,4,8]
    (by decide +kernel)

private theorem squareBound (live : Live 12 d) :
    val d (s ◇ comb 3) < val d (comb 4) :=
  Marked.strict live le_rfl
    [3,3,3,5,5,9,17,1,2,4,8,40,8,16,7,7,11,19,3,5,9,41,9,17,11,3,5,1,2]
    [1,1,1,2,2,4,3,3,5,7,3,1,1,1,2,4,4,8,16,32,48,24]
    (by decide +kernel)

private theorem shiftBound (live : Live 12 d) :
    val d (w ◇ gen ◇ comb 3) < val d (comb 4) :=
  Marked.strict live le_rfl
    [3,3,3,3,5,9,1,2,4,4,7,3,3]
    [1,1,1,1,2,4,3,7,3,3,1,1,2,2]
    (by decide +kernel)

private theorem cutBound (live : Live 12 d) :
    val d (gen ◇ (gen ◇ num 3)) < val d (comb 4) :=
  Marked.strict live le_rfl
    []
    [7,7,3,1]
    (by decide +kernel)

private theorem fiveBound (live : Live 12 d) :
    val d (num 5 ◇ comb 3) < val d (gen ◇ (gen ◇ num 3)) :=
  Marked.strict live le_rfl
    [3,3,3,5,5,9,17,1,2,4,8,8,8,16,7,7,11,19,3,5,9,9,9,17,3,1,5,1,2]
    [1,1,1,2,2,4,8,3,5,5,9,17,1,1,1,2,4,8,8,16,32,64,128,96,160,48,80]
    (by decide +kernel)

private theorem squareCut (live : Live 12 d) :
    val d (s ◇ comb 2) < val d (gen ◇ (gen ◇ num 3)) :=
  Marked.strict live le_rfl
    [3,3,3,5,5,9,17,1,2,4,8,40,8,16]
    [1,1,1,2,2,4,3,5,5,9,1,1,1,2,4,4,8,16,32,2080,32,64,128,256,512,1024]
    (by decide +kernel)

private theorem beforeFive (live : Live 12 d) :
    val d (r) < val d (num 5 ◇ comb 3) :=
  Marked.strict live le_rfl
    []
    [7,3,1]
    (by decide +kernel)

private theorem otherFive (live : Live 12 d) :
    val d (num 5 ◇ (num 2 ◇ num 2)) < val d (num 5 ◇ comb 3) :=
  Marked.strict live le_rfl
    []
    [3,7,3,1]
    (by decide +kernel)

private theorem sixBound (live : Live 12 d) :
    val d (num 6 ◇ comb 2) < val d (num 5 ◇ comb 3) :=
  Marked.strict live le_rfl
    [3,3,3,5,5,9,17]
    [1,7,7,7,11,11,19,35,3,5,9,17,17,17,33,33,65,129,257,1,2,4,8,16,32,64,128]
    (by decide +kernel)

private theorem fiveProduct (live : Live 12 d) :
    val d (num 5 ◇ num 2 ◇ comb 2) < val d (num 5 ◇ comb 3) :=
  Marked.strict live le_rfl
    [3,3,3,5,5,9,17]
    [3,1,7,7,7,11,11,19,35,3,5,9,17,17,17,33,33,65,129,257,1,2,4,8,16,32,64,128]
    (by decide +kernel)

def cut := gen ◇ (gen ◇ num 3)

theorem cut_lt (live : Live 12 d) : val d cut < val d (comb 4) := cutBound live

theorem shiftedColumn (live : Live 12 d) :
    val d (comb 2) < val d (w ◇ gen ◇ gen ◇ gen ◇ (comb 2 ◇ gen)) :=
  (rowTwo live).trans (lt_successor (n:=11) (a:=w ◇ gen ◇ gen) (b:=num 2)
    live (by decide) (by decide) (fun _ ↦ columnTwo))

theorem sevenColumn (live : Live 12 d) :
    val d (comb 3) < val d (num 7 ◇ (gen ◇ num 3)) :=
  (rowSix live.down).trans (postSeven live)

/-- The same two strict comparisons handle every tree above the cut. -/
theorem belowCut (live : Live 12 d) :
    val d r < val d cut ∧
    val d (num 5 ◇ (num 2 ◇ num 2)) < val d cut ∧
    val d (num 6 ◇ comb 2) < val d cut ∧
    val d (num 5 ◇ num 2 ◇ comb 2) < val d cut ∧
    val d (num 5 ◇ comb 3) < val d cut ∧
    val d (s ◇ comb 2) < val d cut := by
  have lt := fiveBound live
  exact ⟨(beforeFive live).trans lt,(otherFive live).trans lt,(sixBound live).trans lt,
    (fiveProduct live).trans lt,lt,squareCut live⟩

theorem sixThree (live : Live 12 d) :
    val d (num 6 ◇ comb 3) < val d (comb 4) := by
  apply lt_trans _ ((fiveBound live).trans (cutBound live))
  exact successor_lt (n:=11) (a:=num 5) (b:=comb 2) (t:=comb 3)
    live (by decide) (by decide) (fun _ ↦ rowFive)

theorem sixSquare (live : Live 12 d) :
    val d (num 6 ◇ (num 2 ◇ num 2)) < val d (comb 4) := by
  have eq : val d (num 2 ◇ num 2) = val d (comb 2) := actComb (a:=num 2) (n:=1) (by decide)
  change (tables d).mul (val d (num 6)) (val d (num 2 ◇ num 2)) < _
  rw [eq]
  exact (sixBound live).trans ((fiveBound live).trans (cutBound live))

theorem nextSquare (live : Live 12 d) :
    val d (s ◇ gen ◇ comb 2) < val d (comb 4) :=
  lt_trans (successor_lt (n:=11) (a:=s) (b:=comb 2) (t:=comb 2)
    live (by decide) (by decide) (fun _ ↦ rowSquare)) (squareBound live)

theorem nextShift (live : Live 12 d) :
    val d (w ◇ gen ◇ gen ◇ comb 2) < val d (comb 4) :=
  lt_trans (successor_lt (n:=11) (a:=w ◇ gen) (b:=comb 2) (t:=comb 2)
    live (by decide) (by decide) (fun _ ↦ rowShift)) (shiftBound live)

theorem sevenTwo (live : Live 12 d) :
    val d (num 7 ◇ comb 2) < val d (comb 4) :=
  lt_trans (successor_lt (n:=11) (a:=num 6) (b:=comb 2) (t:=comb 2)
    live (by decide) (by decide) (fun _ h ↦ (lowerTwo h).trans (rowSix h))) (sixThree live)

theorem bothFourth : Valid (gen ◇ (num 3 ◇ comb 2)) (num 4 ◇ comb 3) := by
  intro X op ld x
  have e : (num 3 ◇ comb 2).eval op x = (comb 3).eval op x :=
    absorb ld x (num 3) 2 (by decide)
  exact (congrArg (op x) e).trans (absorb ld x (num 4) 3 (by decide)).symm

end Period32.Power.Fifteen
