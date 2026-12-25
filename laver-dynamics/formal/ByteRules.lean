import RowCert

/-! Shortcuts for certifying the rows used in the eight-bit reset count. -/
namespace Laver.Dynamics.Cert
open Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
open Laver.Dynamics.Words

def bound16 (a : Nat) :=
  if (0 < a%16 && a%16 < 15) || (a%16 == 15 && 15 < a%256 && a%256 < 255) then 16 else 256

def aligned16 (D : Data) (a b : Nat) :=
  (256 * D.read (a/256) ((b+255)/256) + 65536 - (256-b%256)%256) % 65536

theorem byte_period {a : Nat} (nz : a % 256 ≠ 0) : table 16 a 256 = 0 := by
  have anchors := dyadic_anchors tables 3 17 (by decide)
  have top := (anchors_to_bound tables 17 3 (by decide) anchors a nz).1
  have zero := (le_act_iff tables 17 a 8 16 (by decide)).mp top
  rw [tables_agree] at zero
  exact zero

theorem bound16_ok (a : Nat) (_ : a < 2^16) (nz : a % 256 ≠ 0) :
    table 16 a (bound16 a) = 0 := by
  have short (s x : Nat) (hs : s = 0 ∨ s = 4) (lo : 0 < x) (hi : x ≤ 14)
      (word : a%2^(s+4) = 2^s*x+(2^s-1)) : table 16 a 16 = 0 := by
    have ds : 4 ∣ s := by rcases hs with rfl|rfl <;> decide
    have hit := shifted_period_bound (m := 16) (h := 16) (by decide : 2 ≤ 4)
      ⟨2,rfl⟩ ds (by omega) (by decide) (by decide) (by omega)
      (double_width_bridges 1 16 (by decide)) a x lo hi word (by omega)
    have zero := (le_act_iff tables 16 a 4 16 (by decide)).mp hit
    rw [tables_agree] at zero
    exact zero
  unfold bound16
  split
  next h =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h|h
    · exact short 0 (a%16) (.inl rfl) h.1 (by omega) (by simp)
    · apply short 4 (a%256/16) (.inr rfl) (by omega) (by omega)
      change a%256 = 16*(a%256/16)+15
      omega
  · exact byte_period nz

/-- In an aligned row, nonzero column residues give successive entries until the next cut. -/
theorem next_cell {a b : Nat} (da : a%256 = 0) (nz : b%256 ≠ 0) :
    table 16 a (b+1) = (table 16 a b+1)%65536 := by
  have proj : table 16 a b % 256 = b % 256 := by
    have h := project (by decide : 8 ≤ 16) a b
    rw [← table_mod_left 8 a, show a % 2^8 = 0 from da, table_zero] at h
    exact h
  have hz := byte_period (show table 16 a b % 256 ≠ 0 by rwa [proj])
  have r : table 16 (table 16 a b) ((a+1)%256) = table 16 (table 16 a b) (a+1) :=
    reduce (Nat.mod_lt _ (Nat.two_pow_pos _)) hz _
  rw [table_step, ← r, show (a+1)%256 = 1 by omega, table_one]

theorem run_to_cut {a b : Nat} (da : a%256 = 0) (k : Nat)
    (room : k ≤ (256-b%256)%256) :
    table 16 a (b+k) = (table 16 a b+k)%65536 := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt (table_lt ..)]
  | succ k ih =>
    rw [← Nat.add_assoc, next_cell da (by omega), ih (by omega), Nat.mod_add_mod, Nat.add_assoc]

theorem aligned16_ok (D : Data) (small : ∀ i j, i < 256 → D.read i j = table 8 i j)
    (a b : Nat) (fit : a < 2^16) (da : a%256 = 0) : aligned16 D a b = table 16 a b := by
  let k := (256-b%256)%256
  let c := (b+255)/256
  have eq : b+k = 256*c := by unfold c k; omega
  have ia : a/256 < 256 := by omega
  have hom := aligned_shift (show IsDyadic 8 from ⟨3,rfl⟩) (Nat.dvd_refl 8)
    (a/256) (c%256) ia (Nat.mod_lt _ (by decide))
  rw [tables_agree, tables_agree, table_mod_right 8,
    show 2^8*(a/256) = a by omega] at hom
  have hh : 256*table 8 (a/256) c = table 16 a (b+k) := by
    rw [eq, ← table_mod_right 16 a (256*c)]
    rw [show 256*c%2^16 = 256*(c%256) by omega]
    exact hom
  rw [run_to_cut da k (Nat.le_refl _)] at hh
  unfold aligned16
  rw [small _ _ ia]
  change (256*table 8 (a/256) c + 65536 - k)%65536 = _
  rw [hh]
  have ht := table_lt 16 a b
  unfold k
  omega

end Laver.Dynamics.Cert
