import Period32.Relaxed

/-! Attach an initial path of t new points to the generator cycle.
All products except steps along the path land in the original table. -/
namespace Period32.Power.Relaxed
open Q5Bounds LDTerm

variable {t s : Nat}

def index (t i : Nat) := if i < t then i+1 else i-t

def extend (t : Nat) (f : Nat → Nat → Nat) (i j : Nat) :=
  if j = 0 ∧ i+1 < t then i+1 else t + f (index t i) (index t j)

variable (T : FiniteTable s)

def liftOp (t : Nat) (i j : Fin (t+s)) : Fin (t+s) :=
  ⟨extend t T.mul i j,by
    unfold extend
    split
    · omega
    · exact Nat.add_lt_add_left (T.mul_lt ..) t⟩

variable (pos : 0 < t)

include pos in
private theorem projects (i j : Fin (t+s)) :
    T.numeral (index t (liftOp T t i j)) = T.op (T.numeral (index t i)) (T.numeral (index t j)) := by
  change T.numeral (index t (extend t T.mul i j)) = _
  unfold extend
  split
  · next h =>
    rw [index,if_pos h.2,index,if_pos (show i.val < t by omega),index,
      h.1,if_pos pos]
    exact Fin.ext (T.mul_one (i.val+1)).symm
  · rw [index,if_neg (Nat.not_lt_of_ge (Nat.le_add_right ..)),Nat.add_sub_cancel_left]
    exact T.numeral_val _

include pos in
private theorem positive (i j : Fin (t+s)) : (liftOp T t i j).val ≠ 0 := by
  change extend t T.mul i j ≠ 0
  unfold extend
  split <;> omega

include pos in
theorem liftLD : LD (liftOp T t) := by
  intro i j k
  apply Fin.ext
  change extend t T.mul i (liftOp T t j k) = extend t T.mul (liftOp T t i j) (liftOp T t i k)
  rw [extend,if_neg (fun h ↦ positive T pos _ _ h.1),extend,if_neg (fun h ↦ positive T pos _ _ h.1)]
  simp only [FiniteTable.mul,projects T pos]
  rw [T.left_distrib]

/-- Project to the smaller table using Goucher's checked low products.
Here d ≤ 5, so the original table need not be recomputed by reduction. -/
def low (d i j : Nat) := Small.tab i j % 2^d

theorem low_eq {d : Nat} (le : d ≤ 5) (i j : Nat) : (tables d).mul i j = low d i j := by
  rw [← (tables 5).projection (tables d) (Nat.pow_dvd_pow 2 le),Small.lookup]
  rfl

theorem buildTest {d k : Nat} (le : d ≤ 5) (i j : Fin (t+2^d)) (ne : i ≠ j)
    (equal : extend t (low d) i 0 = extend t (low d) j 0)
    (unique : collision (t+2^d) i j (extend t (low d)) = true)
    (ok : check k (extend t (low d)) = true) (ht : 0 < t) :
    OneCollision k (t+2^d) := by
  let x : Fin (t+2^d) := ⟨0,by omega⟩
  have e (a b : Fin (t+2^d)) :
      (liftOp (tables d) t a b).val = extend t (low d) a b := by
    change extend t (tables d).mul a b = _
    rw [show (tables d).mul = low d from funext fun i ↦ funext (low_eq le i)]
  exact ⟨_,x,liftLD (tables d) ht,single ne equal unique rfl e,tests ok rfl e⟩

/-- Four new points feed into the eight-element table. -/
theorem seven : OneCollision 7 12 :=
  buildTest (t:=4) (d:=3) (by decide) 3 8 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

/-- Two new points feed into the 32-element table. -/
theorem eight : OneCollision 8 34 :=
  buildTest (t:=2) (d:=5) (by decide) 1 4 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)

end Period32.Power.Relaxed
