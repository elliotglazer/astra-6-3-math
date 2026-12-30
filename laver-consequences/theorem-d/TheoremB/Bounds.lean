import TheoremD.Comparison

/-! Numerical majorization of the polynomial progression recursion in §5.3.
A suffix of k equal entries is evaluated relative to an arbitrary prefix step. -/

namespace TheoremB
open Q5Bounds.Q5.Lower.Hierarchy TheoremD.Comparison
set_option exponentiation.threshold 1000

abbrev Fn := Nat → Nat
abbrev Op := Fn → Fn
def E (x : Nat) := 2^((x+1)^1000)
def tower (n : Nat) := (fun x : Nat ↦ 2^x)^[n] 1
def T := tower 250

/-- To advance the preceding coordinate, reset k trailing coordinates. -/
def reset (suffix : Fn → Nat → Fn) (f : Fn) (x : Nat) :=
  E ((suffix f (E x))^[E x] (E x))

def full : Nat → Fn → Nat → Fn
  | 0, f, _ => f
  | k+1, f, n => full k ((reset (full k))^[n] f) n

def H := (full 200 id T)^[2] T
def Mstar := E H

/-- The finite-type hierarchy of operators, starting with diagonal iteration. -/
def op (k : Nat) : Op := (step 1 : Op → Op)^[k] (step 0)

def Good (f : Fn) := (dom 1).ok f ∧ ∀ x, 120 ≤ x → E x ≤ f x
def Below (n : Nat) (f g : Fn) := ∀ x y, n ≤ y → x ≤ y → f x ≤ g y

variable {f g : Fn} {k x y n i j : Nat}

theorem op_ok (k : Nat) : (dom 2).ok (op k) :=
  (iter_ok (dom 2) (step_ok 1) k).1 _ (step_ok 0)

theorem op_le (h : i ≤ j) : (dom 2).rel (op i) (op j) :=
  iter_le (dom 2) (step_ok 1) (step_ok 1) ((dom 3).refl (step_ok 1)) h _ (step_ok 0)

theorem op_next (k : Nat) (g : Fn) (x : Nat) :
    op (k+1) g x = (op k)^[x+1] g x := by
  have h : op (k+1) = (step 1 : Op → Op) (op k) := Function.iterate_succ_apply' _ _ _
  rw [h]
  rfl

theorem op_reps (hg : (dom 1).ok g) (h : i ≤ x+1) :
    (op k)^[i] g x ≤ op (k+1) g x := by
  rw [op_next]
  exact iter_le (dom 1) (op_ok k) (op_ok k) ((dom 2).refl (op_ok k)) h g hg x trivial

theorem op_base (hg : (dom 1).ok g) (h : i ≤ x+1) : g^[i] x ≤ op k g x := by
  have m : g^[i] x ≤ g^[x+1] x :=
    iter_le (dom 0) hg hg ((dom 1).refl hg) h x trivial
  exact m.trans (op_le (Nat.zero_le k) g hg x trivial)

theorem Good.lift (h : Good g) (o : Op) (ok : (dom 2).ok o) : Good (o g) :=
  ⟨ok.1 _ h.1,fun t ht ↦ (h.2 t ht).trans (ok.2.1 _ h.1 t trivial)⟩

theorem Good.op (h : Good g) (k : Nat) : Good (TheoremB.op k g) :=
  h.lift _ (op_ok k)

theorem Good.mono (h : Good g) (xy : x ≤ y) : g x ≤ g y :=
  h.1.2.2 x y trivial trivial xy

theorem Good.grows (h : Good g) (x : Nat) : x ≤ g x := h.1.2.1 _ trivial

theorem E_mono (xy : x ≤ y) : E x ≤ E y :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (Nat.succ_le_succ xy) _)

theorem E_gt (x : Nat) : x < E x :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_refl x) (Nat.lt_succ_self x))
    (Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide : 1000 ≠ 0) _) (Nat.lt_two_pow_self))

theorem Good.iter (hg : Good g) (i x : Nat) : x ≤ g^[i] x :=
  (iter_ok (dom 0) hg.1 i).2.1 _ trivial

theorem belowIter (hg : Good g) (le : Below n f g) (lo : n ≤ y) (xy : x ≤ y) (i : Nat) :
    f^[i] x ≤ g^[i] y := by
  induction i with
  | zero => exact xy
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact le _ _ (lo.trans (hg.iter i _)) ih

def Major (k a : Nat) : Prop :=
  ∀ {f g : Fn}, Below 120 f g → Good g → ∀ {t x y}, 120 ≤ y → t ≤ y → x ≤ y →
    full k f t x ≤ op a g y

theorem reset_bound {a : Nat} (ih : Major k a) (le : Below 120 f g) (hg : Good g) :
    Below 120 (reset (full k) f) (op (a+2) g) := by
  intro x y hy xy
  have h := hg.op a
  have v := hy.trans (E_gt y).le
  have uv := E_mono xy
  have small : Below (E y) (full k f (E x)) (op a g) :=
    fun _ _ hY hX ↦ ih le hg (v.trans hY) (uv.trans hY) hX
  have z := hg.op (a+1)
  have two : 2 ≤ y+1 := by omega
  calc
    _ ≤ E ((op a g)^[E x] (E y)) := E_mono (belowIter h small le_rfl uv _)
    _ ≤ op a g ((op a g)^[E x] (E y)) := h.2 _ (v.trans (h.iter _ _))
    _ = (op a g)^[E x+1] (E y) := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ op a (op a g) (E y) := op_base h.1 (Nat.succ_le_succ uv)
    _ ≤ op (a+1) g (E y) := op_reps (i := 2) hg.1 (by omega)
    _ ≤ op (a+1) g (op (a+1) g y) := z.mono (z.2 _ hy)
    _ ≤ op (a+1) (op (a+1) g) y := op_base (i := 2) z.1 two
    _ ≤ op (a+2) g y := op_reps (k := a+1) (i := 2) hg.1 two

theorem full_bound (k : Nat) : Major k (3*k) := by
  induction k with
  | zero =>
    intro f g le hg t x y hy _ xy
    exact (le _ _ hy xy).trans ((op_ok 0).2.1 g hg.1 y trivial)
  | succ k ih =>
    intro f g le hg t x y hy ty xy
    let a := 3*k
    have good (i : Nat) := hg.lift _ (iter_ok (dom 1) (op_ok (a+2)) i)
    have it (i : Nat) : Below 120 ((reset (full k))^[i] f) ((op (a+2))^[i] g) := by
      induction i with
      | zero => exact le
      | succ i hi =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        exact reset_bound ih hi (good i)
    rw [full, Nat.mul_succ]
    let G := (op (a+2))^[t] g
    calc
      _ ≤ op a G y := ih (it t) (good t) hy ty xy
      _ ≤ op (a+2) G y := op_le (Nat.le_add_right a 2) G (good t).1 y trivial
      _ = (op (a+2))^[t+1] g y := congrFun (Function.iterate_succ_apply' _ _ _).symm _
      _ ≤ op (a+3) g y := op_reps hg.1 (Nat.succ_le_succ ty)

end TheoremB
