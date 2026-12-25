import HaarRows

/-! The two lengths in the cylinder cover are essential. A failed reset is seen at
length d. An unmixed adjacent block requires length 2d but has many fewer choices. -/
namespace Laver.Dynamics.Words
open Classical
noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _

private def cyl (m : ℕ) (p : ℕ → Prop) :=
  (Finset.range (2^m)).filter fun i ↦ p (2^m-1-i)

private theorem cyl_card (m : ℕ) (p : ℕ → Prop) :
    (cyl m p).card = count p (2^m) := by
  have aux (q : ℕ → Prop) (n : ℕ) : ((Finset.range n).filter q).card = count q n := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [Finset.range_add_one, count]
      by_cases h : q n <;> simp [Finset.filter_insert, h, ih]
  rw [cyl, aux, reverse_count]

private def plain (d w : ℕ) := ¬Mixed d (w / 2^d)
private def scale (d : ℕ) := 256 ≤ d ∧ ∃ e : ℕ, d = 2^(2^e)

private theorem plain_count (d : ℕ) : count (plain d) (2^(d+d)) ≤ 2^(d+1) := by
  rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2^d) 2]
  refine (product_le (q := fun i ↦ ¬Mixed d i) (r := fun _ ↦ True) ?_).trans
    (Nat.mul_le_mul (homogeneous d) (count_le _ _))
  intro i _ j hj h
  unfold plain at h
  rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.add_zero] at h
  exact ⟨h,trivial⟩

private def rev (m : ℕ) (x : ℤ_[2]) := 2^m - 1 - residue m x

private theorem rev_lt (m : ℕ) (x : ℤ_[2]) : rev m x < 2^m :=
  by unfold rev; have := Nat.two_pow_pos m; omega

private theorem rev_mod {m n : ℕ} (h : n ≤ m) (x : ℤ_[2]) :
    rev m x % 2^n = rev n x := by
  have eq (l : ℕ) : Gamma11.Backward.neg l (residue l x+1) = rev l x := by
    have := haar_rows.lt l x
    unfold rev
    by_cases e : residue l x+1 = 2^l
    · rw [e, (Gamma11.Backward.neg_eq_zero_iff _ _).mpr (Nat.mod_self _)]
      omega
    rw [Gamma11.Backward.neg_small (Nat.zero_lt_succ _) (by omega : residue l x+1 < 2^l)]
    omega
  rw [← eq, Gamma11.Backward.neg_project h, ← eq n, ← haar_rows.reduce h x]
  simp only [Gamma11.Backward.neg, Nat.mod_add_mod]

private theorem covered {d : ℕ} (e : ℕ) (hd : d = 2^(2^e)) (big : 256 ≤ d)
    (x : ℤ_[2]) (move : Moves d (d*d) (residue (d*d) x)) :
    Fails d (rev d x) ∨ plain d (rev (d+d) x) := by
  have dd : d+d ≤ d*d := by
    rw [← Nat.two_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have fit := rev_lt (d*d) x
  have eq : 2^(d*d)-1-rev (d*d) x = residue (d*d) x := by
    unfold rev; have := haar_rows.lt (d*d) x; omega
  rw [← eq, moves_iff fit (by omega), Change] at move
  rw [← rev_mod (by omega : d ≤ d*d), ← rev_mod dd]
  let w := rev (d*d) x
  have mix : w % 2^(d+d) / 2^d = w / 2^d % 2^d := by
    rw [Nat.pow_add, Nat.mod_mul_right_div_self]
  apply or_iff_not_imp_right.mpr
  intro ok fail
  have m : Mixed d (w / 2^d % 2^d) := by
    rw [← mix]; exact not_not.mp ok
  have eqw := Nat.div_add_mod w (2^d)
  have h := jump ⟨_,hd⟩ (square_estimates e hd).1
    (by rw [eqw]; exact fit : 2^d*(w / 2^d)+w%2^d < 2^(d*d))
    (Nat.mod_lt w (Nat.two_pow_pos d)) m (not_not.mpr fail)
  rw [eqw] at h
  exact move h

theorem jump_cover : ∃ A B : ℕ → Finset ℕ,
    (∀ d, (A d).card ^ 12 ≤ (2^d)^11 ∧ (B d).card ^ 12 ≤ (2^(d+d))^11) ∧
    ∀ x, (¬ ∃ m, ∀ j, m ≤ j → rowPeriod j (residue j x) = rowPeriod m (residue m x)) →
    ∀ n : ℕ, ∃ d ≥ n, residue d x ∈ A d ∨ residue (d+d) x ∈ B d := by
  refine ⟨fun d ↦ if scale d then cyl d (Fails d) else ∅,
    fun d ↦ if scale d then cyl (d+d) (plain d) else ∅, ?_, ?_⟩
  · intro d
    by_cases h : scale d
    · simp only [ite_eq_left h, cyl_card]
      obtain ⟨big,e,hd⟩ := h
      constructor
      · refine (Nat.pow_le_pow_left (dyadic_decay e hd big) 12).trans ?_
        rw [← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · refine (Nat.pow_le_pow_left (plain_count d) 12).trans ?_
        rw [← Nat.pow_mul, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
    simp [h]
  intro x unbounded n
  by_contra missing
  apply unbounded
  refine ⟨n*n+256, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨e,d,hd,big,lo,hi⟩ := bracket (by omega : 256 ≤ k)
    have nd : n ≤ d := by
      by_contra! h
      have := Nat.mul_le_mul (le_of_lt h) (le_of_lt h)
      omega
    have none : ¬ Moves d (d*d) (residue (d*d) x) := by
      intro change
      apply missing
      refine ⟨d,nd,?_⟩
      have s : scale d := ⟨big,e,hd⟩
      simpa only [ite_eq_left s, cyl, Finset.mem_filter, Finset.mem_range, haar_rows.lt, true_and, rev]
        using covered e hd big x change
    have same (i : ℕ) (l : d ≤ i) (h : i ≤ d*d) :
        rowPeriod i (residue i x) = rowPeriod d (residue (d*d) x) := by
      rw [← haar_rows.reduce h x]
      have eq : rowPeriod i (residue (d*d) x) = rowPeriod d (residue (d*d) x) :=
        by_contra fun ne ↦ none ⟨i,l,h,ne⟩
      simpa only [rowPeriod, table, Nat.mod_mod] using eq
    exact (same _ (by omega) hi).trans ((same _ lo (by omega)).symm.trans ih)

end
end Laver.Dynamics.Words
