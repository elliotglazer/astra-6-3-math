import FourBytes

/-! Exact small-exponent frequencies and a uniform upper tail for a single byte. -/
namespace Laver.Dynamics.Words

open Laver.Dynamics.Cert Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem columns :
    all (fun a ↦ Wide.data.known a 4 && Wide.data.known a 16) 256 = true := by
  decide +kernel

private def hit (t k i : Nat) : Bool :=
  Wide.data.read (255-i) (2^k) % 2^(t+8) == 0

private theorem hit_iff {t i k : Nat} (ht : t ≤ 8) (hi : i < 256) (hk : k = 2 ∨ k = 4) :
    hit t k i = true ↔ T 8 i t ≤ k := by
  have fit : 255-i < 2^16 := by omega
  have both := at_all columns (show 255-i < 256 by omega)
  simp only [Bool.and_eq_true] at both
  have known : Wide.data.known (255-i) (2^k) = true := by
    rcases hk with rfl | rfl
    · exact both.1
    · exact both.2
  have shift : (2^t-1)*2^8 = 2^(t+8)-256 := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.pow_add]
  have room : 256 ≤ 2^(t+8) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ t+8)
  have per := actual (m := t+8) (w := (2^t-1)*2^8+i) (by omega)
  rw [show 2^(t+8)-1-((2^t-1)*2^8+i) = 255-i by omega] at per
  rw [hit, beq_iff_eq, Wide.data.read_correct wide_valid fit known
    (Wide.data.correct wide_valid _ fit), project (show t+8 ≤ 16 by omega),
    zero_iff, per, Nat.pow_dvd_pow_iff_le_right (by decide)]
  rfl

def tallyByte (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => tallyByte b n + if b n then 1 else 0

theorem tally_eq {p : Nat → Prop} {b : Nat → Bool}
    (h : ∀ i, i < 256 → (b i = true ↔ p i)) :
    count p 256 = tallyByte b 256 := by
  suffices ∀ n ≤ 256, count p n = tallyByte b n from this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, tallyByte, ih (by omega)]
    simp only [h n hn]

private theorem few {t : Nat} (ht : t ≤ 8) :
    count (fun i ↦ T 8 i t ≤ 2) 256 = tallyByte (hit t 2) 256 :=
  tally_eq fun _ hi ↦ hit_iff ht hi (Or.inl rfl)

theorem byte_le_two {t : Nat} (ht : t ≤ 8) :
    count (fun i ↦ T 8 i t ≤ 2) 256 =
      if t = 0 then 145 else if t = 1 ∨ t = 2 then 136 else 135 := by
  by_cases h : t = 0 ∨ t = 1 ∨ t = 2
  · rw [few ht]
    rcases h with rfl | rfl | rfl <;> decide +kernel
  rw [ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : ¬(t = 1 ∨ t = 2))]
  have upper : count (fun i ↦ T 8 i 3 ≤ 2) 256 = 135 := by
    rw [few (by decide : 3 ≤ 8)]
    decide +kernel
  have lower : count (fun i ↦ T 8 i 8 ≤ 2) 256 = 135 := by
    rw [few (by decide : 8 ≤ 8)]
    decide +kernel
  apply Nat.le_antisymm
  · rw [← upper]
    exact mono fun _ hi le ↦ Nat.le_trans (T_mono hi (by omega : 3 ≤ t)) le
  · rw [← lower]
    exact mono fun _ hi le ↦ Nat.le_trans (T_mono hi ht) le

theorem byte_gt_four {t : Nat} (ht : t ≤ 8) :
    count (fun i ↦ 4 < T 8 i t) 256 ≤ 18 := by
  apply Nat.le_trans (m := count (fun i ↦ 4 < T 8 i 8) 256)
  · exact mono fun _ hi lt ↦ Nat.lt_of_lt_of_le lt (T_mono hi ht)
  rw [tally_eq (b := fun i ↦ !hit 8 4 i) (by
    intro i hi
    simp only [Bool.not_eq_true', Bool.eq_false_iff, Ne, hit_iff (by decide : 8 ≤ 8) hi
      (Or.inr rfl : 4 = 2 ∨ 4 = 4), Nat.not_le])]
  decide +kernel

end Laver.Dynamics.Words
