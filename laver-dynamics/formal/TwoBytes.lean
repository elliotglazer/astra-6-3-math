import FourCount

/-! Sixteen-bit period thresholds by splitting the word into two bytes.
For inputs at most eight only the all-ones high byte needs a separate count. -/
namespace Laver.Dynamics.Words
open Classical

noncomputable def exception (r : Nat) :=
  count (fun j ↦ T 16 (256*255+j) r ≤ 2) 256

private theorem byte_zero {i r : Nat} (hi : i < 256) (hr : r ≤ 8) :
    T 8 i r = 0 ↔ r = 0 ∧ i = 0 := by
  let w := (2^r-1)*256+i
  have fit : w < 2^16 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    unfold w
    omega
  constructor
  · intro z
    have h := actual fit
    change ell w = 0 at z
    rw [z, Nat.pow_zero] at h
    have one := (zero_iff 16 (2^16-1-w) 1).mpr (by simp [h])
    rw [table_one, show 2^16-1-w+1 = 2^16-w by omega] at one
    have eq : w = 0 := by
      apply Classical.byContradiction
      intro nz
      rw [Nat.mod_eq_of_lt (by omega)] at one
      omega
    unfold w at eq
    by_cases rz : r = 0
    · exact ⟨rz, by omega⟩
    have := Nat.one_lt_two_pow rz
    omega
  · rintro ⟨rfl, rfl⟩
    exact ell_zero

private theorem high_byte {r i : Nat} (hr : r ≤ 8) (hi : i < 256) :
    ell ((2^r-1)*65536 + 256*i) = T 8 i r := by
  have div : 2^(8+8) ∣ (2^r-1)*65536 := Nat.dvd_mul_left ..
  have hb : ell ((2^r-1)*65536) = r := run (d := 8) (s := 16) ⟨3,rfl⟩ (by decide) hr
  have eq := block (d := 8) ⟨3,rfl⟩ (Nat.dvd_refl _) div hi (by omega)
  rwa [hb] at eq

private theorem byte_row
    (bytes : ∀ t, t ≤ 8 → count (fun i ↦ T 8 i t ≤ 2) 256 =
      if t = 0 then 145 else if t = 1 ∨ t = 2 then 136 else 135)
    {r i : Nat} (hr : r ≤ 8) (hi : i < 255) :
    count (fun j ↦ T 16 (256*i+j) r ≤ 2) 256 =
      135 + (if T 8 i r ≤ 2 then 1 else 0) + (if r = 0 ∧ i = 0 then 9 else 0) := by
  have fit : i < 256 := by omega
  have eq (j : Nat) (hj : j < 256) : T 16 (256*i+j) r = T 8 j (T 8 i r) :=
    (finish_byte (by omega) fit (.inr ⟨hr,hi⟩) hj).trans (by rw [high_byte hr fit])
  have cnt : count (fun j ↦ T 16 (256*i+j) r ≤ 2) 256 =
      count (fun j ↦ T 8 j (T 8 i r) ≤ 2) 256 :=
    Nat.le_antisymm (mono fun j hj h ↦ by rwa [← eq j hj])
      (mono fun j hj h ↦ by rwa [eq j hj])
  rw [cnt, bytes _ (small (d := 8) ⟨3,rfl⟩ (by omega) hr)]
  have := byte_zero fit hr
  split <;> split <;> split <;> first | omega | split <;> omega

theorem two_bytes
    (bytes : ∀ t, t ≤ 8 → count (fun i ↦ T 8 i t ≤ 2) 256 =
      if t = 0 then 145 else if t = 1 ∨ t = 2 then 136 else 135)
    {r : Nat} (hr : r ≤ 8) :
    count (fun y ↦ T 16 y r ≤ 2) 65536 =
      (if r = 0 then 34579 else if r = 1 ∨ r = 2 then 34561 else 34560) + exception r := by
  have rows (n : Nat) (hn : n ≤ 255) :
      count (fun y ↦ T 16 y r ≤ 2) (256*n) =
        n*135 + count (fun i ↦ T 8 i r ≤ 2) n + (if r = 0 ∧ 0 < n then 9 else 0) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [Nat.mul_succ, split_count, ih (by omega), byte_row bytes hr hn,
        count.eq_2 (fun i ↦ T 8 i r ≤ 2) n, Nat.succ_mul]
      by_cases test : T 8 n r ≤ 2 <;>
        simp only [test, ↓reduceIte] <;> split <;> split <;> split <;> omega
  have cnt := bytes r hr
  have last : T 8 255 r = r+8 := full 8 r
  rw [count.eq_2 _ 255, ite_eq_right (show ¬T 8 255 r ≤ 2 by omega), Nat.add_zero] at cnt
  rw [show 65536 = 256*255+256 by decide, split_count, rows _ (by decide), cnt]
  unfold exception
  by_cases z : r = 0 <;> by_cases h : r = 1 ∨ r = 2 <;> simp [z,h] <;> omega

theorem two_bytes_lower
    (bytes : ∀ t, t ≤ 8 → count (fun i ↦ T 8 i t ≤ 2) 256 =
      if t = 0 then 145 else if t = 1 ∨ t = 2 then 136 else 135)
    {r : Nat} (hr : r ≤ 8) :
    34560 ≤ count (fun y ↦ T 16 y r ≤ 2) 65536 := by
  rw [two_bytes bytes hr]
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  split
  · decide
  split <;> decide

theorem two_above_four (bytes : ∀ t, t ≤ 8 → count (fun i ↦ 4 < T 8 i t) 256 ≤ 18)
    {r : Nat} (hr : r ≤ 16) :
    count (fun y ↦ 4 < T 16 y r) 65536 ≤ 19*256 + (if 8 < r then 32*256 else 0) := by
  have bound {q : Nat → Prop}
      (ok : ∀ i, i < 256 → ¬q i → Mixed 4 (i%16) ∨ (r ≤ 8 ∧ i < 255)) :
      count (fun y ↦ 4 < T 16 y r) 65536 ≤ 256*18 + count q 256*256 := by
    apply grid (m := 256) (n := 256) (q := q) (a := 18) (b := 256)
    intro i hi
    split
    · exact Nat.le_trans (count_le _ _) (by decide)
    next h =>
      have good := ok i hi h
      refine Nat.le_trans (mono ?_) (bytes _ (middle hr hi good))
      intro j hj big
      rwa [finish_byte hr hi good hj] at big
  split
  · have miss : count (fun i ↦ ¬Mixed 4 (i%16)) 256 ≤ 32 := misses 4
    have b := bound (q := fun i ↦ ¬Mixed 4 (i%16))
      (fun _ _ h ↦ .inl (Classical.byContradiction h))
    exact Nat.le_trans b (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right 256 miss) _) (by decide))
  · have miss : count (fun i ↦ i = 255) 256 ≤ 1 := single 255 256
    have b := bound (q := fun i ↦ i = 255) (fun i hi h ↦ .inr ⟨by omega,by omega⟩)
    exact Nat.le_trans b (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right 256 miss) _) (by decide))

theorem two_above_eight {r : Nat} (hr : r ≤ 16) :
    count (fun y ↦ 8 < T 16 y r) 65536 ≤ if 8 < r then 8416 else 511 := by
  split
  · exact above_eight hr
  have miss : count (fun i ↦ i = 255) 256 ≤ 1 := single 255 256
  refine Nat.le_trans (grid (m := 256) (n := 256) (q := fun i ↦ i = 255)
    (a := 1) (b := 255) ?_) (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 255 miss))
  intro i hi
  split
  · exact count_le _ _
  have good : Mixed 4 (i%16) ∨ (r ≤ 8 ∧ i < 255) := .inr ⟨by omega,by omega⟩
  refine Nat.le_trans (mono (q := fun j ↦ j = 255) ?_) miss
  intro j hj big
  rw [finish_byte hr hi good hj] at big
  by_cases eq : j = 255
  · exact eq
  have := small (d := 8) (y := j) ⟨3,rfl⟩ (by omega) (middle hr hi good)
  omega

end Laver.Dynamics.Words
