import TwoBytes
import ByteStats
import FiveSteps
import SmallPeriods

/-! Finite bounds on the frequency of period at most four at levels 32 and 256. -/
namespace Laver.Dynamics.Words
open Classical

private theorem coarse_two {r : Nat} (hr : r ≤ 16) :
    count (fun y ↦ 2 < T 16 y r) 65536 ≤ 35296 := by
  have miss : count (fun i ↦ ¬Mixed 4 (i%16)) 256 ≤ 32 := misses 4
  refine Nat.le_trans (grid (m := 256) (n := 256) (q := fun i ↦ ¬Mixed 4 (i%16))
    (a := 121) (b := 135) ?_) (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 135 miss))
  intro i hi
  split
  · exact count_le _ _
  next h =>
    have mix : Mixed 4 (i%16) := Classical.byContradiction h
    have le := middle hr hi (.inl mix)
    have cnt := four_bytes le
    have neg := neg_count (fun y ↦ T 8 y (ell ((2^r-1)*65536 + 256*i)) = 2) 256
    refine Nat.le_trans (mono (q := fun y ↦ ¬ T 8 y (ell ((2^r-1)*65536 + 256*i)) = 2)
      (fun j hj bad ↦ ?_)) (by omega)
    rw [finish_byte hr hi (.inl mix) hj] at bad
    omega

private theorem step_two (h4 : exception 4 = 132) (r : Nat) (hr : r ≤ 16) :
    count (fun y ↦ 2 < T 16 y r) 65536 ≤
      65536-34692 + (if 4 < r then 132 else 0) + (if 8 < r then 4320 else 0) := by
  by_cases hi : 8 < r
  · rw [ite_eq_left hi, ite_eq_left (by omega : 4 < r)]
    exact coarse_two hr
  rw [ite_eq_right hi]
  have neg := neg_count (fun y ↦ T 16 y r ≤ 2) 65536
  simp only [Nat.not_le] at neg
  split
  · have := two_bytes_lower (@byte_le_two) (by omega : r ≤ 8)
    omega
  · have cnt : count (fun y ↦ T 16 y 4 ≤ 2) 65536 = 34692 := by
      rw [two_bytes (@byte_le_two) (by decide : 4 ≤ 8), h4]
      decide
    have le : count (fun y ↦ T 16 y 4 ≤ 2) 65536 ≤ count (fun y ↦ T 16 y r ≤ 2) 65536 :=
      mono fun _ hj h ↦ Nat.le_trans (T_mono hj (by omega : r ≤ 4)) h
    omega

private theorem split_word {i j : Nat} (hi : i < 65536) (hj : j < 65536) :
    ell (65536*i+j) = T 16 j (ell i) := by
  have dy : Gamma11.IsDyadic 16 := ⟨4,rfl⟩
  have shift : ell (2^16*i) = ell i := by
    have eq := block dy (Nat.dvd_refl 16) (Nat.dvd_zero _) hi (by rw [ell_zero]; decide)
    simpa only [ell_zero, T, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add] using eq
  have mid := block dy (Nat.dvd_zero _) (Nat.dvd_mul_right (2^(0+16)) i) hj
    (by rw [Nat.zero_add, shift]; exact width hi)
  rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, shift] at mid
  exact mid

private theorem word_pos {i : Nat} (hi : i < 65536) (nz : i ≠ 0) : 1 ≤ ell i := by
  have per := actual (m := 16) (w := i) hi
  by_cases eq : ell i = 0
  · rw [eq, Nat.pow_zero] at per
    have one := (zero_iff 16 (2^16-1-i) 1).mpr (by simp [per])
    rw [table_one, Nat.mod_eq_of_lt (by omega)] at one
    omega
  omega

private theorem zero_count (h0 : exception 0 = 135) :
    count (fun y ↦ ell y ≤ 2) 65536 = 34714 := by
  have eq := two_bytes (@byte_le_two) (by decide : 0 ≤ 8)
  rw [h0] at eq
  simpa only [T, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.zero_add, ↓reduceIte] using eq

private theorem row_bound (h0 : exception 0 = 135) (h1 : exception 1 = 132)
    {i : Nat} (hi : i < 65536) :
    count (fun j ↦ ell (65536*i+j) ≤ 2) 65536 ≤
      34692 + (if ell i ≤ 2 then 1 else 0) + (if i = 0 then 21 else 0) := by
  by_cases z : i = 0
  · subst i
    simp only [Nat.mul_zero, Nat.zero_add, zero_count h0, ell_zero]
    decide
  rw [ite_eq_right z]
  have bound (t : Nat) (le : t ≤ ell i) :
      count (fun j ↦ ell (65536*i+j) ≤ 2) 65536 ≤ count (fun j ↦ T 16 j t ≤ 2) 65536 := by
    apply mono
    intro j hj good
    rw [split_word hi hj] at good
    exact Nat.le_trans (T_mono hj le) good
  split
  · refine Nat.le_trans (bound 1 (word_pos hi z)) ?_
    rw [two_bytes (@byte_le_two) (by decide : 1 ≤ 8), h1]
    decide
  · have exc : exception 3 ≤ exception 1 :=
      mono fun j hj good ↦ Nat.le_trans
        (T_mono (d := 16) (y := 256*255+j) (by omega) (by decide : 1 ≤ 3)) good
    refine Nat.le_trans (bound 3 (by omega)) ?_
    rw [two_bytes (@byte_le_two) (by decide : 3 ≤ 8)]
    rw [h1] at exc
    rw [ite_eq_right (by decide : ¬3 = 0), ite_eq_right (by decide : ¬(3 = 1 ∨ 3 = 2))]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl 34560) exc) (by decide)

theorem upper32 (h0 : exception 0 = 135) (h1 : exception 1 = 132) :
    count (fun w ↦ ell w ≤ 2) (2^32) ≤ 2273609647 := by
  let p := fun w ↦ ell w ≤ 2
  have rows (n : Nat) (hn : n ≤ 65536) :
      count p (65536*n) ≤ n*34692 + count p n + count (fun i ↦ i = 0) n * 21 := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have next := row_bound h0 h1 (i := n) hn
      change count (fun j ↦ p (65536*n+j)) 65536 ≤
        34692 + (if p n then 1 else 0) + (if n = 0 then 21 else 0) at next
      rw [Nat.mul_succ, split_count, Nat.succ_mul n, count.eq_2 p n,
        count.eq_2 (fun i ↦ i = 0) n, Nat.add_mul]
      have prev := ih (by omega)
      by_cases z : n = 0 <;> by_cases e : p n <;>
        simp only [e, z, ↓reduceIte, Nat.zero_mul, Nat.one_mul] at * <;> omega
  have zero : count (fun i ↦ i = 0) 65536 ≤ 1 := single 0 65536
  refine Nat.le_trans (rows 65536 (Nat.le_refl _)) ?_
  have cnt : count p 65536 = 34714 := zero_count h0
  rw [cnt]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right 21 zero)

set_option exponentiation.threshold 300 in
theorem sharp_count (h0 : exception 0 = 135) (h1 : exception 1 = 132) (h4 : exception 4 = 132) :
    count (fun w ↦ 2 < ell w) (2^256) * 10^8 ≤ 47148985 * 2^256 ∧
    count (fun w ↦ ell w ≤ 2) (2^32) ≤ 2273609647 :=
  ⟨five_steps (@two_above_eight) (fun _ hr ↦ two_above_four (@byte_gt_four) hr)
    (step_two h4), upper32 h0 h1⟩

noncomputable def fourRows (n : Nat) := count (fun b ↦ rowPeriod n b = 4) (2^n)

private theorem split_four (n : Nat) :
    2^n ≤ count (fun w ↦ 2 < ell w) (2^n) + (n+1+(n+1)) +
      fourRows n := by
  unfold fourRows
  let p := fun i ↦ rowPeriod n i = 4
  let q := fun i ↦ rowPeriod n i = 2^0 ∨ rowPeriod n i = 2^1
  have low : count q (2^n) ≤ n+1+(n+1) :=
    Nat.le_trans (union_le _ _ _) (Nat.add_le_add (small_periods n 0 (by decide))
      (small_periods n 1 (by decide)))
  have sub : count (fun w ↦ ¬ 2 < ell w) (2^n) ≤ count q (2^n) + count p (2^n) := by
    rw [← reverse_count q, ← reverse_count p]
    refine Nat.le_trans (mono ?_) (union_le _ _ _)
    intro w hw he
    unfold p q
    rw [actual hw]
    have : ell w = 0 ∨ ell w = 1 ∨ ell w = 2 := by omega
    rcases this with e | e | e <;> rw [e] <;> decide
  have c := neg_count (fun w ↦ 2 < ell w) (2^n)
  unfold p at sub
  omega

set_option exponentiation.threshold 300 in
theorem exact_four (h : count (fun w ↦ 2 < ell w) (2^256) * 10^8 ≤ 47148985 * 2^256) :
    52851014 * 2^256 ≤ fourRows 256 * 10^8 := by
  have aux (N a b : Nat) (size : 514 * 10^8 ≤ N) (ha : a * 10^8 ≤ 47148985 * N)
      (hb : N ≤ a+(256+1+(256+1))+b) : 52851014 * N ≤ b * 10^8 := by omega
  exact aux (2^256) (count (fun w ↦ 2 < ell w) (2^256))
    (fourRows 256) (by decide) h (split_four 256)


set_option exponentiation.threshold 300 in
theorem sharp_rows (h0 : exception 0 = 135) (h1 : exception 1 = 132) (h4 : exception 4 = 132) :
    52851014 * 2^256 ≤ fourRows 256 * 10^8 ∧
    count (fun w ↦ ell w ≤ 2) (2^32) ≤ 2273609647 :=
  ⟨exact_four (sharp_count h0 h1 h4).1, (sharp_count h0 h1 h4).2⟩

end Laver.Dynamics.Words
