import TheoremB.Bounds

/-! Equations for the paper's lexicographic recursion, for any number of coordinates. -/
namespace TheoremB

def run : List Nat → Op
  | [] => id
  | h :: v => fun f ↦ run v ((reset (full v.length))^[h] f)

def down : List Nat → Nat → List Nat
  | [], _ => []
  | h :: v, s =>
    if v = List.replicate v.length 0 then
      if h = 0 then h :: v else (h-1) :: List.replicate v.length s
    else h :: down v s

def P (v : List Nat) (i n : Nat) := (run v id)^[i] n

theorem run_full (k t : Nat) (f : Fn) : run (List.replicate k t) f = full k f t := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, run, List.length_replicate, ih, full]

theorem run_zero (k : Nat) (f : Fn) : run (List.replicate k 0) f = f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,run,Function.iterate_zero_apply,ih]

theorem run_step {v : List Nat} (hv : v ≠ List.replicate v.length 0) (f : Fn) (m : Nat) :
    run v f m = E ((run (down v (E m)) f)^[E m] (E m)) := by
  induction v generalizing f with
  | nil => exact (hv rfl).elim
  | cons h v ih =>
    simp only [down,run]
    split
    next hz =>
      cases h with
      | zero => exact (hv (by rw [List.length_cons,List.replicate_succ,← hz])).elim
      | succ h =>
        simp only [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one,run,List.length_replicate,
          run_full]
        rw [Function.iterate_succ_apply']
        have z (g : Fn) : run v g = g := by
          calc
            _ = run (List.replicate v.length 0) g := congrArg (fun w ↦ run w g) hz
            _ = g := run_zero _ _
        rw [z]
        rfl
    next hn =>
      have len : (down v (E m)).length = v.length := by
        clear ih hv hn
        induction v with
        | nil => rfl
        | cons a v hv =>
          rw [down]
          split
          · split <;> simp
          · simp [hv]
      rw [run,len]
      exact ih hn _

theorem P_base (v : List Nat) (n : Nat) : P v 0 n = n := rfl

theorem P_zero (k i n : Nat) : P (List.replicate k 0) i n = n := by
  simp [P,run_zero]

theorem P_step {v : List Nat} (hv : v ≠ List.replicate v.length 0) (i n : Nat) :
    P v (i+1) n = E (P (down v (E (P v i n))) (E (P v i n)) (E (P v i n))) := by
  unfold P
  rw [Function.iterate_succ_apply']
  exact run_step hv _ _

theorem formula : Mstar = E (P (List.replicate 200 T) 2 T) := by
  rw [P, run_full]
  rfl

end TheoremB
