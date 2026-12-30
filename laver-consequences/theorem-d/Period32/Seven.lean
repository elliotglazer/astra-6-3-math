import Period32.Power

/-! Check all pairs of one-variable terms with at most seven leaves in total.
The test is at the distinguished generator of the 32-element table. -/
namespace Period32.Power
open Q5Bounds LDTerm

def nodes : LDTerm → Nat
  | gen => 0
  | app a b => nodes a + nodes b + 1

def leaves (a : LDTerm) := nodes a + 1

def EitherWay (a b u v : LDTerm) : Prop := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

def Obvious (a b : LDTerm) : Prop :=
  a = b ∨ EitherWay a b (comb 2) (app (comb 1) (comb 1))

def Exceptional (a b : LDTerm) := EitherWay a b lhs gen

theorem obvious {a b : LDTerm} (h : Obvious a b) {X : Type} {op : X → X → X}
    (ld : LD op) (x : X) : a.eval op x = b.eval op x := by
  rcases h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact ld x x x
  · exact (ld x x x).symm

namespace Check

/-- With fuel greater than n, enumerate the trees with n internal nodes. -/
def trees : Nat → Nat → List LDTerm
  | 0, _ => []
  | _+1, 0 => [gen]
  | k+1, n+1 => (List.range (n+1)).flatMap fun i ↦
      (trees k i).flatMap fun a ↦ (trees k (n-i)).map (app a)

theorem mem (t : LDTerm) (k : Nat) (fit : nodes t < k) :
    t ∈ trees k (nodes t) := by
  induction t generalizing k with
  | gen =>
    cases k with
    | zero => omega
    | succ k => exact List.mem_singleton.mpr rfl
  | app a b ha hb =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [nodes] at fit ⊢
      rw [trees,List.mem_flatMap]
      refine ⟨nodes a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
        ⟨a,ha _ (by omega),List.mem_map.mpr ⟨b,?_,rfl⟩⟩⟩
      rw [Nat.add_sub_cancel_left]
      exact hb _ (by omega)

private def same : LDTerm → LDTerm → Bool
  | gen, gen => true
  | app a b, app c d => same a c && same b d
  | _, _ => false

private theorem same_iff (a b : LDTerm) : same a b = true ↔ a = b := by
  induction a generalizing b with
  | gen => cases b <;> simp [same]
  | app a b ia ib => cases b <;> simp [same,ia,ib]

private def both (a b u v : LDTerm) :=
  (same a u && same b v) || (same a v && same b u)

private def test (a b : LDTerm) :=
  (Small.value a != Small.value b) || same a b ||
    both a b (comb 2) (app (comb 1) (comb 1)) || both a b lhs gen

private theorem checked :
    (List.range 6).all (fun i ↦ (List.range (6-i)).all (fun j ↦
      (trees 6 i).all (fun a ↦ (trees 6 j).all (test a)))) = true := by decide +kernel

theorem classify {a b : LDTerm} (fit : leaves a + leaves b ≤ 7)
    (eq : a.tableEval (tables 5) = b.tableEval (tables 5)) :
    Obvious a b ∨ Exceptional a b := by
  unfold leaves at fit
  have h := List.all_eq_true.mp checked (nodes a) (List.mem_range.mpr (by omega))
  have k := List.all_eq_true.mp h (nodes b) (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp (List.all_eq_true.mp k a (mem a _ (by omega))) b
    (mem b _ (by omega))
  rw [Small.eval,Small.eval] at eq
  simpa only [test,eq,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,both,
    Bool.and_eq_true,same_iff,Obvious,Exceptional,EitherWay] using t

end Check

theorem six {a b : LDTerm} (fit : leaves a + leaves b ≤ 6)
    (eq : a.tableEval (tables 5) = b.tableEval (tables 5)) : Obvious a b := by
  rcases Check.classify (by omega) eq with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact False.elim ((by decide : ¬ leaves lhs + leaves gen ≤ 6) fit)
  · exact False.elim ((by decide : ¬ leaves gen + leaves lhs ≤ 6) fit)

end Period32.Power
