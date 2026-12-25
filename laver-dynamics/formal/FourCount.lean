import FourBytes
import RowTail

/-! A period-four lower bound from just two sixteen-bit blocks. Count failures on each
grid of bytes before summing over the high part. -/
namespace Laver.Dynamics.Words
open Classical

theorem neg_count (p : Nat → Prop) (n : Nat) :
    count (fun i ↦ ¬p i) n + count p n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    by_cases h : p n <;> simp [h] <;> omega

variable {r i j : Nat}

theorem middle (hr : r ≤ 16) (hi : i < 256)
    (good : Mixed 4 (i%16) ∨ (r ≤ 8 ∧ i < 255)) :
    ell ((2^r-1)*65536 + 256*i) ≤ 8 := by
  let B := (2^r-1)*65536
  have div : 2^(8+8) ∣ B := Nat.dvd_mul_left ..
  rcases good with mix|⟨lo,sm⟩
  · have digit := low_digit (a := 8) (d := 8) div hi
    have hm : Mixed 4 ((B+256*i)/2^8 % 2^4) := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 2^4 ∣ 2^8), digit]
      exact mix
    have da : 256 ∣ B+256*i :=
      Nat.dvd_add (Nat.dvd_trans (by decide : 256 ∣ 2^16) div) (Nat.dvd_mul_right _ _)
    have len := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    exact (lemma6 1 (d := 4) rfl (by decide : 4 ∣ 8) da hm).2.1 (by unfold B; omega)
  · have hb : ell B = r := run (d := 8) (s := 16) ⟨3,rfl⟩ (by decide) lo
    have eq := block (d := 8) ⟨3,rfl⟩ (Nat.dvd_refl _) div hi (by omega)
    rw [hb] at eq
    exact Nat.le_trans (Nat.le_of_eq eq) (small ⟨3,rfl⟩ (by omega) lo)

theorem finish_byte (hr : r ≤ 16) (hi : i < 256)
    (good : Mixed 4 (i%16) ∨ (r ≤ 8 ∧ i < 255)) (hj : j < 256) :
    T 16 (256*i+j) r = T 8 j (ell ((2^r-1)*65536 + 256*i)) := by
  let B := (2^r-1)*65536 + 256*i
  have div : 256 ∣ B :=
    Nat.dvd_add (Nat.dvd_trans (by decide : 256 ∣ 65536) (Nat.dvd_mul_left ..))
      (Nat.dvd_mul_right _ _)
  have eq := block (d := 8) ⟨3,rfl⟩ (Nat.dvd_zero _) (X := B)
    (by rw [Nat.zero_add]; exact div) hj (middle hr hi good)
  rw [Nat.pow_zero, Nat.one_mul] at eq
  unfold B at eq
  rw [Nat.add_assoc] at eq
  exact eq

private theorem last_grid {q : Nat → Prop} (hr : r ≤ 16)
    (ok : ∀ i, i < 256 → ¬q i → Mixed 4 (i%16) ∨ (r ≤ 8 ∧ i < 255)) :
    count (fun y ↦ T 16 y r ≠ 2) 65536 ≤ 256*121 + count q 256*135 := by
  apply grid (m := 256) (n := 256) (q := q) (a := 121) (b := 135)
  intro i hi
  split
  next h => exact count_le _ _
  next h =>
    have eq := ok i hi h
    have le := middle hr hi eq
    have cnt := four_bytes le
    have neg := neg_count (fun y ↦ T 8 y (ell ((2^r-1)*65536 + 256*i)) = 2) 256
    refine Nat.le_trans (mono (q := fun y ↦ ¬ T 8 y (ell ((2^r-1)*65536 + 256*i)) = 2)
      (fun j hj bad ↦ ?_)) (by omega)
    rwa [finish_byte hr hi eq hj] at bad

theorem above_eight (hr : r ≤ 16) :
    count (fun y ↦ 8 < T 16 y r) 65536 ≤ 8416 := by
  have h := grid (m := 256) (n := 256) (p := fun y ↦ 8 < T 16 y r)
    (q := fun i ↦ ¬Mixed 4 (i%16)) (a := 1) (b := 255)
  have hh : count (fun i ↦ ¬Mixed 4 (i%16)) 256 ≤ 32 := misses 4
  refine Nat.le_trans (h ?_) (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 255 hh))
  intro i hi
  split
  · exact count_le _ _
  next h =>
    have good : Mixed 4 (i%16) := by exact Classical.byContradiction h
    refine Nat.le_trans (mono (n := 256) (q := fun j ↦ j = 255) ?_) (single 255 256)
    intro j hj big
    rw [finish_byte hr hi (.inl good) hj] at big
    by_cases eq : j = 255
    · exact eq
    have := small (d := 8) (y := j) ⟨3,rfl⟩ (by omega) (middle hr hi (.inl good))
    omega

private theorem bad_last (hr : r ≤ 16) :
    count (fun y ↦ T 16 y r ≠ 2) 65536 ≤ 31111 + @ite Nat (8 < r) (Classical.propDecidable _) 4185 0 := by
  split
  · have miss : count (fun i ↦ ¬Mixed 4 (i%16)) 256 ≤ 32 := misses 4
    exact Nat.le_trans (last_grid (q := fun i ↦ ¬Mixed 4 (i%16)) hr
      (fun _ _ h ↦ .inl (Classical.byContradiction h)))
      (show _ ≤ 256*121 + 32*135 from Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 135 miss))
  · exact Nat.le_trans (last_grid (q := fun i ↦ i = 255) hr
      (fun i hi h ↦ .inr ⟨by omega,by omega⟩))
      (show _ ≤ 256*121 + 1*135 from Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 135 (single 255 256)))

private def loss := 65535*31111 + 8416*4185 + 65536

private theorem two_blocks {X : Nat} (div : 2^32 ∣ X) (le : ell X ≤ 16) :
    count (fun i ↦ ell (X+i) ≠ 2) (2^32) ≤ loss := by
  let p := fun i ↦ ell (X+i) ≠ 2
  let q := fun i ↦ 8 < T 16 i (ell X)
  have qbound : count q 65535 ≤ 8416 := by
    refine Nat.le_trans ?_ (above_eight le)
    change count q 65535 ≤ count q (65535+1)
    rw [count.eq_2 q 65535]
    exact Nat.le_add_right _ _
  have h := grid (p := p) (q := q) (m := 65536) (n := 65535) (a := 31111) (b := 4185)
  rw [show 2^32 = 65536*65535+65536 by decide,split_count]
  refine Nat.add_le_add (Nat.le_trans (h ?_)
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ qbound))) (count_le _ _)
  intro i hi
  have dy : Gamma11.IsDyadic 16 := ⟨4,rfl⟩
  have mid := block (s := 16) dy (Nat.dvd_refl _) div (by omega : i < 2^16) le
  have lo := small (y := i) dy (by omega) le
  refine Nat.le_trans (mono ?_) (bad_last lo)
  intro j hj he
  have align : 2^16 ∣ X+2^16*i :=
    Nat.dvd_add (Nat.dvd_trans (by decide : 2^16 ∣ 2^32) div) (Nat.dvd_mul_right ..)
  have eq := block dy (Nat.dvd_zero _) (X := X+2^16*i)
    (by rw [Nat.zero_add]; exact align) hj (by rwa [mid])
  rw [Nat.pow_zero,Nat.one_mul,mid,Nat.add_assoc] at eq
  rw [← eq]
  exact he

set_option exponentiation.threshold 300 in
theorem four_count :
    51704 * 2^256 ≤ count (fun a ↦ rowPeriod 256 a = 2^2) (2^256) * 100000 := by
  let p := fun w ↦ ell w = 2
  let q := fun i ↦ ¬Mixed 16 (i%65536)
  have high : count q (2^224) ≤ 2^208 * 2 := by
    refine Nat.le_trans (product_le (m := 2^16) (n := 2^208) (q := fun _ ↦ True)
      (r := fun i ↦ ¬Mixed 16 i) ?_) (Nat.mul_le_mul (count_le _ _) (homogeneous 16))
    intro i _ j hj h
    change ¬Mixed 16 ((2^16*i+j)%2^16) at h
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj] at h
    exact ⟨trivial,h⟩
  have bound : count (fun i ↦ ¬p i) (2^256) ≤ 2^224*loss + 2^208*2*2^32 := by
    refine Nat.le_trans (grid (q := q) (a := loss) (b := 2^32) (m := 2^32) (n := 2^224)
      ?_) (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ high))
    intro i hi
    split
    · exact Nat.le_trans (count_le _ _) (Nat.le_add_left _ _)
    next h =>
      have div : 2^32 ∣ 2^32*i := Nat.dvd_mul_right ..
      have mix : Mixed 16 (2^32*i / 2^32 % 2^16) := by
        rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        exact Classical.byContradiction h
      have le := (lemma6 2 (d := 16) rfl (by decide : 16 ∣ 32) div mix).1 (by omega)
      rw [Nat.add_zero]
      exact two_blocks div le
  rw [← reverse_count]
  have le : count p (2^256) ≤ count (fun i ↦ rowPeriod 256 (2^256-1-i) = 2^2) (2^256) :=
    mono fun i hi he ↦ by rw [actual hi,show ell i = 2 from he]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right 100000 le)
  have neg := neg_count p (2^256)
  unfold loss at bound
  omega

end Laver.Dynamics.Words
