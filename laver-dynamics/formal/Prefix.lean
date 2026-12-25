import Insertion
import RowCert

/-! Sparse rows at level 20. The sentinel N indicates an unavailable entry. -/
namespace Laver.Dynamics.Cert
open Words Gamma11
structure Prefix where
  size : Nat
  key : Nat → Nat
  index : Nat → Nat
  len : Nat → Nat
  cell : Nat → Nat → Nat

namespace Prefix
abbrev N : Nat := 1048576

variable (D : Prefix)

def get (a b : Nat) : Nat :=
  let i := D.index a
  let n := D.len i
  if i < D.size ∧ D.key i = a ∧ 0 < n ∧
      (b ≤ n ∨ D.cell i (n-1) = 0) then D.cell i ((b-1)%n) else N

def insert (a b B : Nat) : Nat :=
  let z := D.get (a+B-1) ((b-1)/B+1)
  if z < N then (z + N - (B-1-(b-1)%B)) % N else N

def read (a b : Nat) : Nat :=
  if a%16 ≠ 0 then D.get a b
  else if a%65536 = 0 ∧ D.get (a+65536-1) 16 = 0 then D.insert a b 65536
  else if a%256 = 0 ∧ D.get (a+256-1) 256 = 0 then D.insert a b 256
  else if D.get (a+16-1) 16 = 0 then D.insert a b 16
  else D.get a b

def check (i : Nat) : Bool :=
  let a := D.key i
  all (fun j ↦
    let y := D.cell i j
    y < N && y == (if j = 0 then (a+1)%N else if D.cell i (j-1) = 0 then N else D.read (D.cell i (j-1)) (a+1))) (D.len i)

def Correct (a : Nat) := ∀ i, i < D.size → D.key i = a →
  ∀ j, j < D.len i → D.cell i j = table 20 a (j+1)

theorem get_eq {a b : Nat} (cor : D.Correct a) (pos : 0 < b)
    (ok : D.get a b < N) : D.get a b = table 20 a b := by
  unfold get at ok ⊢
  dsimp only at ok ⊢
  split at ok
  next h =>
    rw [ite_eq_left h]
    obtain ⟨hi,key,ln,room⟩ := h
    rw [cor _ hi key _ (Nat.mod_lt _ ln)]
    rcases room with h|h
    · rw [Nat.mod_eq_of_lt (by omega : b-1 < D.len (D.index a)), Nat.sub_add_cancel pos]
    rw [cor _ hi key _ (by omega),Nat.sub_add_cancel ln] at h
    have e : ∀ j, table 20 a (j % D.len (D.index a)) = table 20 a j := reduce (Nat.mod_lt a (Nat.two_pow_pos 20)) h
    rw [← e, ← e b, Nat.mod_add_mod, Nat.sub_add_cancel pos]
  · exact False.elim (Nat.lt_irrefl _ ok)

private theorem inserted {a b s p : Nat} (dy : IsDyadic p) (mult : p ∣ s)
    (room : s ≤ 20) (align : a % 2^s = 0) (hit : D.get (a+2^s-1) (2^p) = 0)
    (pos : 0 < b) (cor : D.Correct (a+2^s-1)) (ok : D.insert a b (2^s) < N) :
    D.insert a b (2^s) = table 20 a b := by
  have ht := D.get_eq cor (Nat.two_pow_pos p) (by rw [hit]; decide)
  have bp := Nat.two_pow_pos s
  have md := Nat.mod_lt (b-1) bp
  have h := insertion_block dy mult room (Nat.dvd_of_mod_eq_zero align) (ht.symm.trans hit)
    ((b-1)/2^s) (Nat.succ_pos ((b-1)%2^s)) md
  rw [Nat.add_succ, Nat.div_add_mod, show (b-1).succ = b by omega] at h
  unfold insert at ok ⊢
  dsimp only at ok ⊢
  split at ok
  next hz =>
    rw [ite_eq_left hz, D.get_eq cor (Nat.succ_pos _) hz, ← h]
    have step := Nat.pow_le_pow_right (by decide : 0 < 2) room
    have fit := table_lt 20 a b
    change table 20 a b < N at fit
    change 2^s ≤ N at step
    change ((table 20 a b + _) % N + N - _) % N = _
    rw [show 2^s-1-(b-1)%2^s = 2^s-((b-1)%2^s).succ by omega]
    generalize hdef : 2^s-((b-1)%2^s).succ = z at *
    have hz : z ≤ N := by omega
    rw [Nat.add_sub_assoc hz, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hz,
      Nat.add_mod_right, Nat.mod_eq_of_lt fit]
  · exact False.elim (Nat.lt_irrefl _ ok)

theorem read_eq {a b : Nat} (pos : 0 < b) (fit : a < N)
    (cor : ∀ c, c < N → a ≤ c → D.Correct c) (ok : D.read a b < N) :
    D.read a b = table 20 a b := by
  have size : N = 1048576 := rfl
  unfold read at ok ⊢
  split
  next h => rw [ite_eq_left h] at ok; exact D.get_eq (cor a fit (by omega)) pos ok
  next h =>
    rw [ite_eq_right h] at ok
    split
    next g =>
      rw [ite_eq_left g] at ok
      exact D.inserted (s := 16) (p := 4) ⟨2,rfl⟩ (by decide) (by decide) g.1 g.2 pos
        (cor _ (by omega) (by omega)) ok
    next g =>
      rw [ite_eq_right g] at ok
      split
      next k =>
        rw [ite_eq_left k] at ok
        exact D.inserted (s := 8) (p := 8) ⟨3,rfl⟩ (by decide) (by decide) k.1 k.2 pos
          (cor _ (by omega) (by omega)) ok
      next k =>
        rw [ite_eq_right k] at ok
        split
        next u =>
          rw [ite_eq_left u] at ok
          exact D.inserted (s := 4) (p := 4) ⟨2,rfl⟩ (by decide) (by decide) (by omega) u pos
            (cor _ (by omega) (by omega)) ok
        next u =>
          rw [ite_eq_right u] at ok
          exact D.get_eq (cor a fit (by omega)) pos ok

theorem correct (valid : all D.check D.size = true) :
    ∀ a, a < N → 0 < a → D.Correct a := by
  refine down (Nat.two_pow_pos 20) (P := fun a ↦ 0 < a → D.Correct a) (by omega) ?_
  intro a _ fit ih _ i hi key j hj
  have hh := at_all valid hi
  unfold check at hh
  dsimp only at hh
  rw [key] at hh
  induction j with
  | zero =>
    have c := at_all hh hj
    simp only [Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at c
    exact c.2.trans (table_one 20 a).symm
  | succ j prev =>
    have c := at_all hh hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel] at c
    have ne : D.cell i j ≠ 0 := by intro h; rw [ite_eq_left h] at c; omega
    rw [ite_eq_right ne] at c
    rw [c.2, prev (by omega), table_step 20 a (j+1)]
    rw [prev (by omega)] at ne
    have large := table_rise fit (j+1)
    apply D.read_eq (by omega) (table_lt 20 a (j+1)) (fun x hx ge ↦ ih x hx (by omega) (by omega))
    rw [← prev (by omega), ← c.2]
    exact c.1

end Prefix
end Laver.Dynamics.Cert
