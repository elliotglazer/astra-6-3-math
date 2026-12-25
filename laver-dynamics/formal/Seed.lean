import ByteCheck

/-! Certified counts for the starting step of Lemma 9. -/
namespace Laver.Dynamics.Words
open Laver.Dynamics.Cert Classical

def byteTest (y : Nat) :=
  Wide.data.read (255-y) (byteLength (255-y)) != 0

theorem byteTest_iff {y : Nat} (hy : y < 256) : byteTest y = true ↔ Fails 8 y := by
  have p0 := actual (m := 8) (w := y) hy
  have p8 := actual (m := 16) (w := 65280+y) (by omega)
  rw [show 2^16-1-(65280+y) = 255-y by omega] at p8
  change rowPeriod 8 (255-y) = 2^(ell y) at p0
  have eq : table 16 (255-y) (rowPeriod 8 (255-y)) = 0 ↔ ell y = ell (65280+y) := by
    rw [zero_iff, p0, p8, Nat.pow_dvd_pow_iff_le_right (by decide)]
    have le := T_mono (d := 8) hy (Nat.zero_le 8)
    change ell (0+y) ≤ ell (65280+y) at le
    rw [Nat.zero_add] at le
    omega
  unfold byteTest Fails T
  rw [read_wide (255-y) (by omega), bne_iff_ne, Ne, Ne, eq]
  change (¬ell y = ell (65280+y)) ↔ ¬ell (0+y) = ell (65280+y)
  rw [Nat.zero_add]

private def tally : Nat → Nat
  | 0 => 0
  | n+1 => tally n + if byteTest n then 1 else 0

set_option maxRecDepth 4096 in
private theorem computed : tally 256 = 48 := by decide +kernel

theorem bad_byte : bad 8 = 48 := by
  suffices ∀ n, n ≤ 256 → count (Fails 8) n = tally n from
    (this 256 (Nat.le_refl _)).trans computed
  intro n h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, tally, ih (by omega)]
    simp only [byteTest_iff (y := n) (by omega)]

private theorem same_byte {i j : Nat} (hi : i < 256) (hj : j < 256)
    (hm : Mixed 4 (i%16)) (ok : ¬Fails 8 j) :
    ¬Fails 16 (256*i+j) := by
  let X := (2^16-1)*2^16
  have erase (B : Nat) (div : 2^16 ∣ B) (le : B ≤ X) :
      ell (B + 256*i+j) = ell j := by
    have digit := low_digit (a := 8) (d := 8) div hi
    have mix : Mixed 4 ((B+256*i)/2^8 % 2^4) := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 2^4 ∣ 2^8), digit]
      exact hm
    have aligned : 256 ∣ B+256*i :=
      Nat.dvd_add (Nat.dvd_trans (by decide : 256 ∣ 2^16) div) (Nat.dvd_mul_right _ _)
    have high : ell (B+256*i) ≤ 8 :=
      (lemma6 1 (d := 4) rfl (by decide : 4 ∣ 8) aligned mix).2.1
        (by unfold X at le; omega)
    have h := block (d := 8) ⟨3,rfl⟩ (Nat.dvd_zero _) (X := B+256*i)
      (by rw [Nat.zero_add]; exact aligned) hj high
    simpa using h.trans (reset hj ok high)
  intro fail
  apply fail
  change ell (0+(256*i+j)) = ell (X+(256*i+j))
  rw [← Nat.add_assoc, ← Nat.add_assoc, erase 0 (Nat.dvd_zero _) (Nat.zero_le _),
    erase X (Nat.dvd_mul_left ..) (Nat.le_refl _)]

theorem bad_sixteen : bad 16 ≤ 18944 := by
  have h := grid (m := 256) (n := 256) (p := Fails 16)
    (q := fun i ↦ ¬Mixed 4 (i%16)) (a := 48) (b := 208)
  have rows : ∀ i, i < 256 →
      count (fun j ↦ Fails 16 (256*i+j)) 256 ≤ 48 +
        @ite Nat (¬Mixed 4 (i%16)) (Classical.propDecidable _) 208 0 := by
    intro i hi
    split
    · exact count_le _ _
    next hm =>
      rw [Nat.add_zero, ← bad_byte]
      apply mono
      intro j hj fail
      exact Classical.byContradiction fun ok ↦
        same_byte hi hj (Classical.byContradiction hm) ok fail
  have miss : count (fun i ↦ ¬Mixed 4 (i%16)) 256 ≤ 32 := misses 4
  have lim := Nat.add_le_add_left (Nat.mul_le_mul_right 208 miss) (256*48)
  exact Nat.le_trans (h rows) lim

end Laver.Dynamics.Words
