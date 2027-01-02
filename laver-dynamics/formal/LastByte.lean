import TwentyData
import ByteStats
import TwoBytes

/-! The high byte is all ones. Only the 256 smallest row indices are queried. -/
namespace Laver.Dynamics.Words
open Cert Cert.Twenty

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def fourth (a : Nat) := if a = 0 then 4 else data.read a 4

private theorem available : all (fun a ↦ decide (fourth a < Prefix.N)) 256 = true := by
  decide +kernel

private theorem fourth_eq (valid : all data.check data.size = true) {a : Nat} (ha : a < 256) :
    fourth a = table 20 a 4 := by
  unfold fourth
  split
  next h => rw [h, table_zero]
  next h =>
    have fit : a < Prefix.N := by unfold Prefix.N; omega
    have ok := of_decide_eq_true (at_all available ha)
    rw [fourth, ite_eq_right h] at ok
    exact data.read_eq (by decide) fit (fun c hc le ↦ data.correct valid c hc (by omega)) ok

private def lastTest (t i : Nat) := fourth (255-i) % 2^(t+16) == 0

private theorem last_eq (valid : all data.check data.size = true) {t : Nat} (ht : t ≤ 4) :
    exception t = tallyByte (lastTest t) 256 := by
  apply tally_eq
  intro i hi
  have shift : (2^t-1)*2^16 = 2^(t+16)-65536 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.pow_add]
  have room : 65536 ≤ 2^(t+16) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ t+16)
  have per := actual (m := t+16) (w := (2^t-1)*2^16+(256*255+i)) (by omega)
  rw [show 2^(t+16)-1-((2^t-1)*2^16+(256*255+i)) = 255-i by omega] at per
  rw [lastTest, beq_iff_eq, fourth_eq valid (by omega), project (show t+16 ≤ 20 by omega),
    zero_iff, per, show 4 = 2^2 by rfl, Nat.pow_dvd_pow_iff_le_right (by decide)]
  rfl

theorem last_byte (valid : all data.check data.size = true) :
    exception 0 = 135 ∧ exception 1 = 132 ∧ exception 4 = 132 := by
  rw [last_eq valid (by decide : 0 ≤ 4), last_eq valid (by decide : 1 ≤ 4),
    last_eq valid (by decide : 4 ≤ 4)]
  decide +kernel

end Laver.Dynamics.Words
