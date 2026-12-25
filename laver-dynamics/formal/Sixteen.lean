import Minimum

/-! A four-bit certificate. Each hexadecimal digit is one output, with
column zero at the low end. Check the successor equation at all 256 cells. -/
namespace Laver.Dynamics.Braid

private def packed : List Nat := [
  0xfedcba9876543210, 0xec20ec20ec20ec20, 0xfc30fc30fc30fc30, 0xc840c840c840c840,
  0xfed87650fed87650, 0xe860e860e860e860, 0xf870f870f870f870, 0x8080808080808080,
  0xfedcba90fedcba90, 0xeca0eca0eca0eca0, 0xfcb0fcb0fcb0fcb0, 0xc0c0c0c0c0c0c0c0,
  0xfed0fed0fed0fed0, 0xe0e0e0e0e0e0e0e0, 0xf0f0f0f0f0f0f0f0, 0x0000000000000000]

private def lookup (a b : Nat) := packed[a]?.getD 0 / 16^(b%16) % 16

private theorem cells : ∀ a b : Fin 16,
    lookup a (b.val+1) = lookup (lookup a b) (a.val+1) := by decide +kernel

private theorem step (a b : Nat) (ha : a < 16) :
    lookup a (b+1) = lookup (lookup a b) (a+1) := by
  have e := cells ⟨a,ha⟩ ⟨b%16,Nat.mod_lt _ (by decide)⟩
  simpa only [lookup, Nat.mod_add_mod, Nat.mod_mod] using e

private theorem check_table : ∀ a, a < 16 → ∀ b, table 4 a b = lookup a b := by
  refine down (by decide : 0 < 16) (P := fun a => ∀ b, table 4 a b = lookup a b) ?_ ?_
  · intro b
    have e : ∀ j : Fin 16, lookup 0 j = j.val := by decide +kernel
    rw [table_zero]
    simpa only [lookup, Nat.mod_mod] using (e ⟨b%16,Nat.mod_lt _ (by decide)⟩).symm
  intro a _ ha ih b
  induction b with
  | zero =>
    rw [table_col_zero]
    exact (show ∀ i : Fin 16, 0 = lookup i 0 by decide +kernel) ⟨a,ha⟩
  | succ b hb =>
    rw [table_step, step a b ha, ih _ (table_lt ..) (table_rise ha b), hb]

theorem level_four : R 4 1 3 = 0 := by
  simp only [R, check_table 1 (by decide)]
  decide +kernel

end Laver.Dynamics.Braid
