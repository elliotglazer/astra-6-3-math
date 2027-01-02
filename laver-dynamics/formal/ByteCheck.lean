import ByteData

/-! Check the generated prefixes and all lookups needed for the reset test.
The kernel evaluates the certificates. No native decision procedure is used. -/
namespace Laver.Dynamics.Cert

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem small_valid : Small.data.Valid 8 where
  zero := by decide +kernel
  check := by decide +kernel
  aligned := by
    intro a b ha div
    have : a = 0 := by omega
    subst a
    exact (table_zero 8 b).symm
  bound := by
    intro a _ _
    exact (zero_iff 8 a 256).mpr (rowPeriod_dvd 8 a)

private theorem complete : all (fun a ↦ a == 0 ||
    (Small.data.present a && 0 < Small.data.len a &&
      Small.data.stride a == Small.data.len a)) 256 = true := by decide +kernel

theorem read_small (a b : Nat) (ha : a < 256) : Small.data.read a b = table 8 a b := by
  apply Small.data.read_correct small_valid ha _ (Small.data.correct small_valid a ha)
  by_cases e : a = 0
  · subst a; rfl
  have c := at_all complete ha
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
  obtain ⟨⟨pr, pos⟩, eq⟩ := c.resolve_left e
  simp only [Data.known, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, eq]
  exact Or.inr ⟨pr, Nat.le_of_lt (Nat.mod_lt _ pos)⟩

theorem wide_valid : Wide.data.Valid 16 where
  zero := by decide +kernel
  check := by decide +kernel
  aligned := aligned16_ok Small.data read_small
  bound := bound16_ok

def byteLength (a : Nat) := if a == 0 then 256 else Small.data.len a

private theorem firstZero_test : all (fun a ↦
    0 < byteLength a && Small.data.read a (byteLength a) == 0 &&
    all (fun j ↦ Small.data.read a (j+1) != 0) (byteLength a - 1)) 256 = true := by
  decide +kernel

theorem byteLength_eq (a : Nat) (ha : a < 256) : byteLength a = rowPeriod 8 a := by
  have h := at_all firstZero_test ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, read_small a _ ha] at h
  refine FirstZero.unique ⟨h.1.1,h.1.2,?_⟩ (period_spec 8 a)
  intro j pos lt
  have nz := at_all h.2 (show j-1 < byteLength a - 1 by omega)
  rw [Nat.sub_add_cancel pos] at nz
  exact bne_iff_ne.mp nz

private theorem available : all (fun a ↦ Wide.data.known a (byteLength a)) 256 = true := by
  decide +kernel

theorem read_wide (a : Nat) (ha : a < 256) :
    Wide.data.read a (byteLength a) = table 16 a (rowPeriod 8 a) := by
  rw [← byteLength_eq a ha]
  have lt : a < 2^16 := by omega
  have h := at_all available ha
  exact Wide.data.read_correct wide_valid lt h
    (Wide.data.correct wide_valid a lt)

end Laver.Dynamics.Cert
