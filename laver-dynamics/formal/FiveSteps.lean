import FourCount

/-! Expose the last five 16-bit blocks in order, counting all high prefixes
whose current exponent exceeds a threshold. -/
namespace Laver.Dynamics.Words

private noncomputable def above (s k n : Nat) :=
  count (fun i ↦ k < ell (2^s*i)) n

private theorem add_block {s k a b c : Nat} (align : 16 ∣ s)
    (step : ∀ r, r ≤ 16 → count (fun y ↦ k < T 16 y r) 65536 ≤
      a + (if 4 < r then b else 0) + (if 8 < r then c else 0)) (n : Nat) :
    above s k (65536*n) ≤ n*a + above (s+16) 4 n*b + above (s+16) 8 n*c +
      above (s+16) 16 n*65536 := by
  induction n with
  | zero => simp [above, count]
  | succ n ih =>
    let r := ell (2^(s+16)*n)
    have next :
        count (fun j ↦ k < ell (2^s*(65536*n+j))) 65536 ≤
        a + (if 4 < r then b else 0) + (if 8 < r then c else 0) +
          (if 16 < r then 65536 else 0) := by
      by_cases h : 16 < r <;> simp only [h, ↓reduceIte]
      · exact Nat.le_trans (count_le _ _) (Nat.le_add_left ..)
      ·
        rw [Nat.add_zero]
        refine Nat.le_trans (mono ?_) (step r (by omega))
        intro j hj big
        have eq := block (d := 16) ⟨4,rfl⟩ align (Nat.dvd_mul_right (2^(s+16)) n)
          hj (show r ≤ 16 by omega)
        rw [← eq]
        rw [Nat.mul_add, ← Nat.mul_assoc, show 2^s*65536 = 2^(s+16) by rw [Nat.pow_add]] at big
        exact big
    unfold above at *
    rw [Nat.mul_succ, split_count, Nat.succ_mul n a, count.eq_2 _ n, count.eq_2 _ n, count.eq_2 _ n,
      Nat.add_mul, Nat.add_mul, Nat.add_mul]
    unfold r at next
    split at next <;> split at next <;> split at next <;> simp_all only [↓reduceIte,
      Nat.zero_mul, Nat.one_mul] <;> omega

private theorem initial : above 80 16 (2^176) ≤ 2^160*2 := by
  refine Nat.le_trans (product_le (m := 2^16) (n := 2^160) (q := fun _ ↦ True)
    (r := fun i ↦ ¬Mixed 16 i) ?_) (Nat.mul_le_mul (count_le _ _) (homogeneous 16))
  intro i hi j hj h
  refine ⟨trivial, fun mix ↦ ?_⟩
  let X := 2^80*(2^16*i+j)
  have hm : Mixed 16 (X / 2^80 % 2^16) := by
    unfold X
    rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    exact mix
  have lim := (lemma6 2 (d := 16) rfl (by decide : 16 ∣ 80)
    (Nat.dvd_mul_right _ _) hm).1
  exact Nat.not_le_of_lt h (lim (by omega))

private theorem one_loss (r : Nat) (hr : r ≤ 16) :
    count (fun y ↦ 16 < T 16 y r) 65536 ≤ 1 := by
  refine Nat.le_trans (mono (q := fun j ↦ j = 65535) ?_) (single 65535 65536)
  intro j hj big
  apply Classical.byContradiction
  intro ne
  exact Nat.not_le_of_lt big (small ⟨4,rfl⟩ (by omega) hr)

private theorem two_thresholds {s k a c : Nat} (align : 16 ∣ s)
    (step : ∀ r, r ≤ 16 → count (fun y ↦ k < T 16 y r) 65536 ≤
      a + (if 8 < r then c else 0)) (n : Nat) :
    above s k (65536*n) ≤ n*a + above (s+16) 8 n*c + above (s+16) 16 n*65536 := by
  simpa using add_block (k := k) (a := a) (b := 0) (c := c) align
    (by simpa using step) n

set_option exponentiation.threshold 300 in
theorem five_steps
    (h8 : ∀ r, r ≤ 16 → count (fun y ↦ 8 < T 16 y r) 65536 ≤ (if 8 < r then 8416 else 511))
    (h4 : ∀ r, r ≤ 16 → count (fun y ↦ 4 < T 16 y r) 65536 ≤
      19*256 + (if 8 < r then 32*256 else 0))
    (h2 : ∀ r, r ≤ 16 → count (fun y ↦ 2 < T 16 y r) 65536 ≤
      65536-34692 + (if 4 < r then 132 else 0) + (if 8 < r then 4320 else 0)) :
    count (fun w ↦ 2 < ell w) (2^256) * 10^8 ≤ 47148985 * 2^256 := by
  have discard := fun {s : Nat} (hs : 16 ∣ s) ↦ two_thresholds (k := 16) (a := 1) (c := 0)
    hs (by simpa using one_loss)
  have eight := fun {s : Nat} (hs : 16 ∣ s) ↦ two_thresholds (k := 8) (a := 511) (c := 7905)
    hs (by intro r hr; have := h8 r hr; split at this <;> split <;> omega)
  have start := initial
  have start8 : above 80 8 (2^176) ≤ 2^176 := by unfold above; exact count_le _ _
  have a := discard (by decide : 16 ∣ 64) (2^176)
  have b := discard (by decide : 16 ∣ 48) (2^192)
  have c := discard (by decide : 16 ∣ 32) (2^208)
  have d := discard (by decide : 16 ∣ 16) (2^224)
  have e := eight (by decide : 16 ∣ 64) (2^176)
  have f := eight (by decide : 16 ∣ 48) (2^192)
  have g := eight (by decide : 16 ∣ 32) (2^208)
  have h := eight (by decide : 16 ∣ 16) (2^224)
  have i := two_thresholds (by decide : 16 ∣ 16) (a := 19*256) (c := 32*256) h4 (2^224)
  have j := add_block (by decide : 16 ∣ 0) (a := 65536-34692) (b := 132) (c := 4320) h2 (2^240)
  have eq : count (fun w ↦ 2 < ell w) (2^256) = above 0 2 (2^256) := by simp [above]
  rw [eq]
  simp only [Nat.mul_one, show 65536*2^176 = 2^192 by decide, show 65536*2^192 = 2^208 by decide,
    show 65536*2^208 = 2^224 by decide, show 65536*2^224 = 2^240 by decide,
    show 65536*2^240 = 2^256 by decide, show 64+16 = 80 by decide, show 48+16 = 64 by decide,
    show 32+16 = 48 by decide, show 16+16 = 32 by decide, show 0+16 = 16 by decide]
    at a b c d e f g h i j
  clear eq discard eight h8 h4 h2
  -- Only the linear inequalities between counts remain.
  generalize above = A at *
  omega

end Laver.Dynamics.Words
