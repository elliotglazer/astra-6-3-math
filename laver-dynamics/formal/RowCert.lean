import Square

/-! A kernel checker for sparse prefixes of rows. Only the selected cells
and their dependencies must be supplied. The index and values are untrusted. -/
namespace Laver.Dynamics.Cert

def all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => all f n && f n

theorem at_all {f : Nat → Bool} {n i : Nat} (h : all f n = true) (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    by_cases eq : i = n
    · exact eq.symm ▸ h.2
    exact ih h.1 (by omega)

structure Data where
  size : Nat
  key : Nat → Nat
  index : Nat → Nat
  len : Nat → Nat
  cell : Nat → Nat → Nat
  bound : Nat → Nat
  aligned : Nat → Nat → Nat

namespace Data
variable (D : Data) {s : Nat}

def present (a : Nat) := D.index a < D.size && D.key (D.index a) == a

def stride (a : Nat) :=
  if D.cell a (D.len a) == 0 then D.len a else D.bound a

def read (a b : Nat) : Nat :=
  if a % 256 == 0 then D.aligned a b
  else if b % D.stride a == 0 then 0 else D.cell a (b % D.stride a)

def known (a b : Nat) : Bool :=
  a % 256 == 0 || (D.present a && b % D.stride a ≤ D.len a)

def checkCell (s a i : Nat) : Bool :=
  if i == 0 then D.cell a 1 == (a+1) % 2^s
  else
    let x := D.cell a i
    D.known x (a+1) && D.cell a (i+1) == D.read x (a+1)

def check (s : Nat) : Bool :=
  all (fun i ↦ all (D.checkCell s (D.key i)) (D.len (D.key i))) D.size

structure Valid (s : Nat) : Prop where
  zero : D.present 0 ≠ true
  check : D.check s = true
  aligned : ∀ a b, a < 2^s → a % 256 = 0 → D.aligned a b = table s a b
  bound : ∀ a, a < 2^s → a % 256 ≠ 0 → table s a (D.bound a) = 0

def Correct (s a : Nat) : Prop :=
  D.present a = true → ∀ j, 0 < j → j ≤ D.len a → D.cell a j = table s a j

theorem read_correct (ok : D.Valid s) {a b : Nat} (fit : a < 2^s)
    (h : D.known a b = true) (ih : D.Correct s a) : D.read a b = table s a b := by
  by_cases div : a % 256 = 0
  · simpa [read, div] using ok.aligned a b fit div
  simp [known, div] at h
  have cells := ih h.1
  have hz : table s a (D.stride a) = 0 := by
    unfold stride
    split
    next e =>
      by_cases pos : 0 < D.len a
      · rw [← cells _ pos (Nat.le_refl _)]
        exact eq_of_beq e
      rw [show D.len a = 0 by omega, table_col_zero]
    · exact ok.bound a fit div
  have reduced : table s a (b % D.stride a) = table s a b :=
    reduce (Nat.mod_lt a (Nat.two_pow_pos s)) hz b
  refine Eq.trans ?_ reduced
  simp only [read, beq_iff_eq, div, ↓reduceIte]
  split
  next he => rw [he, table_col_zero]
  next he => exact cells _ (by omega) h.2

theorem correct (ok : D.Valid s) : ∀ a, a < 2^s → D.Correct s a := by
  refine down (Nat.two_pow_pos _) (P := D.Correct s) ?_ ?_
  · intro pr
    exact False.elim (ok.zero pr)
  intro a _ fit ih pr j hj le
  simp [present] at pr
  have chk := at_all ok.check pr.1
  rw [pr.2] at chk
  induction j with
  | zero => omega
  | succ j prev =>
    have c := at_all chk le
    cases j with
    | zero => simpa [checkCell, table_one] using c
    | succ j =>
      simp only [checkCell, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Bool.and_eq_true] at c
      rw [prev (by omega) (by omega)] at c
      rw [c.2, table_step s a (j+1)]
      exact D.read_correct ok (table_lt ..) c.1 (ih _ (table_lt ..) (table_rise fit _))

end Data
end Laver.Dynamics.Cert
