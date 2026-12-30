import TheoremE.Loop

/-! A small evaluator for Goucher's finite-type diagonal iteration.
The data stack consists of suspended applications and counted iterations.
Only ten polynomial transition patterns are needed, independently of the level. -/

namespace TheoremE.Machine

def pair (x y : Nat) := (x+y)*(x+y) + x + 1

private theorem order {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  have le := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at le
  unfold pair
  omega

@[simp] theorem pair_eq {a b c d : Nat} :
    pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have eq : a+b = c+d := by
      rcases lt_trichotomy (a+b) (c+d) with l|e|l
      · exact False.elim ((order l).ne h)
      · exact e
      · exact False.elim ((order l).ne h.symm)
    unfold pair at h
    rw [eq] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

@[simp] theorem nonzero (a b : Nat) : pair a b ≠ 0 := Nat.succ_ne_zero _
@[simp] theorem zero_ne (a b : Nat) : 0 ≠ pair a b := (nonzero a b).symm

def op (i : Nat) := pair 0 i
def diagonal (i e : Nat) := pair 1 (pair i e)
def power (f : Nat) := pair 0 f
def feed (e a : Nat) := pair 1 (pair e a)
def applyTo (x k : Nat) := pair 0 (pair x k)
def repeatAt (f n k : Nat) := pair 1 (pair f (pair n k))

def call (f x k : Nat) := pair 0 (pair f (pair x k))
def ret (y k : Nat) := pair 1 (pair y k)
def select (e n x k : Nat) := pair 2 (pair e (pair n (pair x k)))
def times (f n x k : Nat) := pair 3 (pair f (pair n (pair x k)))

inductive Edge : Nat → Nat → Prop
  | inc (x k) : Edge (call 0 x k) (ret (x+1) k)
  | openOp (i f k) : Edge (call (op i) f k) (ret (diagonal i (power f)) k)
  | arg (i e a k) : Edge (call (diagonal (i+1) e) a k) (ret (diagonal i (feed e a)) k)
  | base (e x k) : Edge (call (diagonal 0 e) x k) (select e x x k)
  | pow (f n x k) : Edge (select (power f) n x k) (times f (n+1) x k)
  | feedArg (e a n x k) : Edge (select (feed e a) n x k) (select e n a (applyTo x k))
  | done (f x k) : Edge (times f 0 x k) (ret x k)
  | more (f n x k) : Edge (times f (n+1) x k) (call f x (repeatAt f n k))
  | resume (g x k) : Edge (ret g (applyTo x k)) (call g x k)
  | count (y f n k) : Edge (ret y (repeatAt f n k)) (times f n y k)

variable {u v w : Nat}

theorem Edge.unique (a : Edge u v) (b : Edge u w) : v = w := by
  generalize eq : u = z at b
  cases a <;> cases b <;>
    simp [call, ret, select, times, op, diagonal, power, feed, applyTo, repeatAt] at eq
  all_goals obtain ⟨_,_⟩ := eq; simp_all

theorem terminal (x : Nat) (h : Edge (ret x 0) v) : False := by
  generalize eq : ret x 0 = z at h
  cases h <;> simp [call, ret, select, times, applyTo, repeatAt] at eq

abbrev Run (x y : Nat) := ∃ n, Loop Edge n x y

theorem single (h : Edge u v) : Run u v := ⟨1,.step h (.nil _)⟩

theorem chain (a : Run u v) (b : Run v w) : Run u w := by
  obtain ⟨n,h⟩ := a
  induction h with
  | nil => exact b
  | step step _ ih =>
    obtain ⟨_,tail⟩ := ih b
    exact ⟨_,.step step tail⟩

theorem result (a : Run u (ret v 0)) (b : Run u (ret w 0)) : v = w := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,g⟩ := b
  generalize eq : ret v 0 = z at h
  induction h generalizing m with
  | nil x =>
    subst x
    generalize e : ret w 0 = t at g
    cases g with
    | nil => exact (pair_eq.mp (pair_eq.mp e).2).1.symm
    | step s _ => exact False.elim (terminal _ s)
  | @step n x y z s _ ih =>
    generalize e : ret w 0 = t at g
    cases g with
    | nil => subst x; exact False.elim (terminal _ s)
    | step r tail =>
      obtain rfl := s.unique r
      subst t
      exact ih _ tail eq

end TheoremE.Machine
