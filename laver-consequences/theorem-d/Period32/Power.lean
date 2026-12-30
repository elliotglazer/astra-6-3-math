import Period32.Orbit
import Q5Bounds.Tables.TermBounds
import Q5Bounds.Q5.Lower.AtlasProducts

/-! The short equation (x * (x * (x * (x * x)))) * x = x.
The powers here are the right combs of Dougherty and Jech. -/
open private entry from Q5Bounds.Q5.Lower.AtlasProducts
private def atlasEntry := entry

namespace Period32.Power
open Q5Bounds LDTerm FiniteTable

/-- Left multiplication by 1 removes exactly one layer of the comb
if the table is changed to the first-row period. -/
theorem peel {d e : Nat} (h : period d 1 = 2^e) (n : Nat) :
    (comb (n+1)).tableEval (tables d) = 0 ↔ (comb n).tableEval (tables e) = 0 := by
  have le : e ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h ▸ Nat.le_of_dvd (tables d).positive ((tables d).firstZero_dvd_size (period_spec d 1)))
  change (tables d).mul (1 % 2^d) ((comb n).tableEval (tables d)) = 0 ↔ _
  rw [mul_mod_left,(tables d).firstZero_iff_mod (period_spec d 1),h,tableEval_project tables le]

/-- Once a term is nonzero it stays nonzero. -/
theorem persists {d e : Nat} (h : d ≤ e) {t : LDTerm}
    (nz : t.tableEval (tables d) ≠ 0) : t.tableEval (tables e) ≠ 0 := by
  intro bad
  apply nz
  rw [← tableEval_project tables h,bad,Nat.zero_mod]

namespace Small
open private correct from Q5Bounds.Q5.Lower.AtlasProducts

/-- Project Goucher's checked 512-element lookup table. -/
def tab (i j : Nat) := atlasEntry (i % 32) j % 32

theorem lookup (i j : Nat) : (tables 5).mul i j = tab i j := by
  rw [← (tables 5).mul_mod_left i j,← (tables 9).projection (tables 5) (by decide)]
  exact congrArg (· % 32) (correct (tables 9) (i % 32)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) j)

def value (t : LDTerm) := t.eval tab 1

theorem eval (t : LDTerm) : t.tableEval (tables 5) = value t := by
  induction t with
  | gen => rfl
  | app a b ia ib =>
    change (tables 5).mul (a.tableEval _) (b.tableEval _) = _
    rw [lookup,ia,ib]
    rfl

end Small

theorem third (d : Nat) : (comb 3).tableEval (tables d) ≠ 0 ↔ 5 ≤ d := by
  have v : (comb 3).tableEval (tables 5) = 16 := by rw [Small.eval]; decide +kernel
  refine ⟨fun ne ↦ Nat.le_of_not_gt fun lt ↦ ne ?_,fun le ↦ persists le (by omega)⟩
  rw [← tableEval_project tables lt.le,v]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show d ≤ 4 by omega))

theorem fourth (d : Nat) : (comb 4).tableEval (tables d) ≠ 0 ↔ 32 ≤ period d 1 := by
  obtain ⟨e,_,eq⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
  rw [Ne,peel eq 3,← Ne,third,eq]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).symm

def lhs := app (comb 4) gen

theorem restore (d : Nat) (t : LDTerm) :
    (app t gen).tableEval (tables d) = gen.tableEval (tables d) ↔
      t.tableEval (tables d) = 0 := by
  change (tables d).mul (t.tableEval (tables d)) (1 % 2^d) = 1 % 2^d ↔ _
  rw [mul_mod_right,mul_one]
  constructor
  · intro h
    have eq : t.tableEval (tables d) ≡ 0 [MOD 2^d] :=
      Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h
    exact (Nat.mod_eq_of_lt (tableEval_lt _ _)).symm.trans eq
  · intro h; rw [h,Nat.zero_add]

theorem fails (d : Nat) :
    lhs.tableEval (tables d) ≠ gen.tableEval (tables d) ↔ 32 ≤ period d 1 :=
  (not_congr (restore d (comb 4))).trans (fourth d)

end Period32.Power
