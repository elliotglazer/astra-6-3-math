import Period32.OrbitTests

/-! Reading a bracketing obtained by adding one generator at a time. -/
namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

namespace Spine
variable {n d i j : Nat} {a b : LDTerm}

/-- The next positive first-row entry after v, if there is one, is v * 2. -/
private theorem next (h : (tables d).mul 1 i < (tables d).mul 1 j)
    (nz : (tables d).mul 1 i ≠ 0) :
    (tables d).mul 1 i < (tables d).mul ((tables d).mul 1 i) 2 ∧
    (tables d).mul ((tables d).mul 1 i) 2 ≤ (tables d).mul 1 j := by
  let t := tables d
  obtain ⟨p,hp⟩ := t.exists_firstZero 1
  change t.mul 1 i < t.mul 1 j at h
  change t.mul 1 i ≠ 0 at nz
  change t.mul 1 i < t.mul (t.mul 1 i) 2 ∧ t.mul (t.mul 1 i) 2 ≤ t.mul 1 j
  rw [t.reduce_period hp.2.1 i,t.reduce_period hp.2.1 j] at h ⊢
  have pos := Nat.pos_of_ne_zero (mt (t.firstZero_iff_mod hp i).mpr nz)
  have posj := Nat.pos_of_ne_zero (mt (t.firstZero_iff_mod hp j).mpr
    (show t.mul 1 j ≠ 0 by have := t.reduce_period hp.2.1 j; omega))
  have hi := Nat.mod_lt i hp.1
  have hj := Nat.mod_lt j hp.1
  have lt : i % p < j % p := by
    rcases Nat.lt_trichotomy (i%p) (j%p) with l|e|g
    · exact l
    · rw [e] at h; omega
    · exact (h.not_ge (t.firstZero_strict hp posj g hi).le).elim
  rw [← t.row_recurrence 1 (i%p)]
  refine ⟨t.firstZero_strict hp pos (by omega) (by omega),?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with eq|gt
  · exact le_of_eq (congrArg (t.mul 1) eq)
  · exact (t.firstZero_strict hp (by omega) gt hj).le

private theorem skip {v : Nat} (small : v < 2^d) (nz : (tables d).mul v 2 ≠ 0) :
    v+1 < (tables d).mul v 2 := by
  obtain ⟨p,hp⟩ := (tables d).exists_firstZero v
  have two : 2 < p := by
    have pos := hp.1
    have h : 2 % p ≠ 0 := mt ((tables d).firstZero_iff_mod hp 2).mpr nz
    by_contra! low
    have : p = 1 ∨ p = 2 := by omega
    rcases this with rfl|rfl <;> simp at h
  have room := FiniteTable.period_bound _ small hp
  have lt := (tables d).firstZero_strict hp (by decide : 0 < 1) (by decide) two
  rwa [mul_one,Nat.mod_eq_of_lt (by omega : v+1 < 2^d)] at lt

theorem succValue (live : Live n d) (fit : (app a gen).depth ≤ n) :
    val d (app a gen) = val d a + 1 := by
  have h := live.protect fit
  change (tables d).mul (val d a) (val d gen) ≠ 0 at h
  change (tables d).mul (val d a) (val d gen) = _
  rw [live.gen,mul_one] at h ⊢
  have bound : val d a < 2^d := tableEval_lt ..
  exact Nat.mod_eq_of_lt (by
    by_contra! high
    rw [show val d a + 1 = 2^d by omega,Nat.mod_self] at h
    exact h rfl)

private theorem step (live : Live (n+1) d) (fit : (app a gen).depth ≤ n)
    : (tables d).mul (val d (app a gen)) 2 ≤ (tables d).mul (val d a) 2 := by
  have succ := succValue live.down fit
  obtain ⟨e,le,small,hp⟩ := Initial.scale live fit
  have proj : val d (app a gen) % 2^e = val e (app a gen) :=
    tableEval_project tables le _
  have eq : (tables d).mul (val d a) 2 =
      (tables d).mul (val d (app a gen)) (val e (app a gen)) := by
    rw [(tables d).row_recurrence (val d a) 1,
      show (tables d).mul (val d a) 1 = val d (app a gen) by
        change _ = (tables d).mul (val d a) (val d gen)
        rw [live.gen],← succ,(tables d).reduce_period hp.2.1,proj]
  have gt : 1 < val e (app a gen) := by
    rw [succValue small fit]
    have h := small.protect (a:=a) (by simp only [depth] at fit; omega)
    omega
  rw [eq]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt gt) with h|h
  · exact le_of_eq (congrArg ((tables d).mul _) h)
  · exact ((tables d).firstZero_strict hp (by decide) h (tableEval_lt ..)).le

/-- Start with x*x. Each additional bit attaches a fresh leaf to one side. -/
def word : List Bool → LDTerm
  | [] => app gen gen
  | true :: bits => app gen (word bits)
  | false :: bits => app (word bits) gen

theorem shape (bits : List Bool) :
    (word bits).depth = bits.length + 1 ∧ nodes (word bits) = bits.length + 1 := by
  induction bits with
  | nil => exact ⟨rfl,rfl⟩
  | cons side bits ih =>
    cases side <;> simp [word,depth,nodes,ih.1,ih.2]

variable {bits : List Bool}

private theorem finish {v : Nat} (bound : v < (tables d).mul v 2 ∧
    (tables d).mul v 2 ≤ (tables d).mul 1 j) :
    v+1 < (tables d).mul 1 j ∧ (tables d).mul v 2 ≤ (tables d).mul 1 j :=
  ⟨(skip (bound.1.trans ((tables d).mul_lt ..))
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) bound.1))).trans_le bound.2,bound.2⟩

private theorem start (live : Live n d) (fit : (app gen a).depth ≤ n)
    (h : val d (app gen a) < (tables d).mul 1 j) :
    val d (app gen a)+1 < (tables d).mul 1 j ∧
    (tables d).mul (val d (app gen a)) 2 ≤ (tables d).mul 1 j := by
  have nz := live.protect fit
  have eq : val d (app gen a) = (tables d).mul 1 (val d a) :=
    congrArg (fun v ↦ (tables d).mul v (val d a)) live.gen
  rw [eq] at nz h ⊢
  exact finish (next h nz)

/-- A word below a first-row entry cannot reach that entry by one more
successor, provided the depth budget pays for the successor. -/
theorem spacing (live : Live n d) (fit : bits.length+2 ≤ n)
    (h : val d (word bits) < (tables d).mul 1 j) :
    val d (word bits)+1 < (tables d).mul 1 j ∧
    (tables d).mul (val d (word bits)) 2 ≤ (tables d).mul 1 j := by
  induction bits with
  | nil =>
    exact start live (a:=gen) (by simp [depth]; simp at fit; omega) h
  | cons side bits ih =>
    cases side with
    | true =>
      exact start live (a:=word bits) (by rw [depth,(shape _).1,depth]; simp at fit; omega) h
    | false =>
      simp only [List.length_cons] at fit
      have dep : (app (word bits) gen).depth + 1 ≤ n := by
        rw [depth,(shape _).1]; simp only [depth]; omega
      have plus : val d (word (false::bits)) = val d (word bits) + 1 :=
        succValue live (by omega : (app (word bits) gen).depth ≤ n)
      have smaller := ih (by omega) (by omega)
      apply finish
      have lower : val d (word (false::bits)) < (tables d).mul (val d (word (false::bits))) 2 := by
        have dep2 : (app (word (false::bits)) (comb 1)).depth ≤ n := by
          rw [depth,(shape _).1,comb_depth,List.length_cons]; omega
        have nz := live.protect dep2
        have two : val d (comb 1) = 2 := Initial.value live (i:=1) (by omega)
        change (tables d).mul (val d (word (false::bits))) (val d (comb 1)) ≠ 0 at nz
        rw [two] at nz
        exact ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left nz
      cases n with
      | zero => omega
      | succ n =>
        exact ⟨lower,(step live (a:=word bits) (by omega)).trans smaller.2⟩

end Spine
end Period32.Power
