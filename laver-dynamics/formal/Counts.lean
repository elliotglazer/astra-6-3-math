import Reset

/-! Uniform finite measures as counts, without field division. -/
namespace Laver.Dynamics.Words
open Classical

noncomputable def count (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

variable {p q r : Nat → Prop} {m n a b : Nat}

theorem split_count (p : Nat → Prop) (m n : Nat) :
    count p (m+n) = count p m + count (fun i => p (m+i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [Nat.add_succ, count, ih, count.eq_2 _ n, Nat.add_assoc]

theorem count_le (p : Nat → Prop) (n : Nat) : count p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [count]; split <;> omega

theorem mono (h : ∀ i, i < n → p i → q i) : count p n ≤ count q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun i lt => h i (by omega))
    have := h n (by omega)
    simp only [count]; split <;> split <;> first | omega | contradiction | grind

theorem union_le (p q : Nat → Prop) (n : Nat) :
    count (fun i => p i ∨ q i) n ≤ count p n + count q n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    split <;> split <;> split <;> first | omega | grind

theorem single (x n : Nat) : count (fun i => i = x) n ≤ if x < n then 1 else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; split at ih <;> split <;> split <;> omega

/-- Split by the high digits. The exceptional rows may cost an additional b each. -/
theorem grid (h : ∀ i, i < n →
    count (fun j => p (m*i+j)) m ≤ a + if q i then b else 0) :
    count p (m*n) ≤ n*a + count q n*b := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := ih (fun i lt => h i (by omega))
    have hn := h n (by omega)
    rw [Nat.mul_succ, split_count, Nat.succ_mul, count.eq_2 q n, Nat.add_mul]
    by_cases he : q n <;> simp [he] at hn ⊢ <;> omega

theorem product_le (h : ∀ i, i < n → ∀ j, j < m → p (m*i+j) → q i ∧ r j) :
    count p (m*n) ≤ count q n * count r m := by
  rw [← Nat.zero_add (count q n * _), ← Nat.mul_zero n]
  apply grid
  intro i hi
  by_cases hh : q i
  · simp only [hh, ↓reduceIte, Nat.zero_add]
    exact mono (fun j hj hp => (h i hi j hj hp).2)
  simp only [hh, ↓reduceIte, Nat.add_zero]
  have empty : count (fun _ => False) m = 0 := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih => simp [count, ih]
  rw [← empty]
  exact mono (fun j hj hp => hh (h i hi j hj hp).1)

theorem homogeneous (d : Nat) : count (fun i => ¬Mixed d i) (2^d) ≤ 2 := by
  refine Nat.le_trans (mono (q := fun i => i = 0 ∨ i = 2^d-1)
    (fun i hi h => by unfold Mixed at h; omega)) ?_
  refine Nat.le_trans (union_le _ _ _) ?_
  have hp := Nat.two_pow_pos d
  have a := single 0 (2^d)
  have b := single (2^d-1) (2^d)
  simp [hp, show 2^d-1 < 2^d by omega] at a b
  omega

noncomputable def Acount (d k : Nat) := count (Avoid d k) ((2^d)^k)
noncomputable def bad (d : Nat) := count (Fails d) (2^d)

theorem tail_count (d k : Nat) (p : Nat → Prop) :
    count (fun w => Avoid d k (w / 2^d) ∧ p (w % 2^d)) ((2^d)^(k+1))
      ≤ Acount d k * count p (2^d) := by
  rw [Nat.pow_succ', Acount]
  apply product_le
  intro i _ j hj
  rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact id

theorem avoid_step (d k : Nat) :
    Acount d (k+2) ≤ Acount d (k+1)*bad d + Acount d k*2*2^d := by
  let p := fun w => Avoid d (k+1) (w / 2^d) ∧ Fails d (w % 2^d)
  let q := fun i => Avoid d k (i / 2^d) ∧ ¬Mixed d (i % 2^d)
  let r := fun w => q (w / 2^d) ∧ True
  refine Nat.le_trans (mono (q := fun w => p w ∨ r w) ?_)
    (Nat.le_trans (union_le p r _) (Nat.add_le_add (tail_count d (k+1) _) ?_))
  · intro w _ h
    rw [Avoid] at h
    by_cases hm : Mixed d (w / 2^d % 2^d)
    · exact Or.inl ⟨h.2, h.1 (by omega) hm⟩
    rw [Avoid] at h
    exact Or.inr ⟨⟨h.2.2, hm⟩, trivial⟩
  · have hq : count q ((2^d)^(k+1)) ≤ Acount d k*2 :=
      Nat.le_trans (tail_count d k (fun i => ¬Mixed d i)) (Nat.mul_le_mul_left _ (homogeneous d))
    refine Nat.le_trans ?_ (Nat.mul_le_mul hq (count_le (fun _ => True) (2^d)))
    rw [Nat.pow_succ']
    apply product_le
    intro i _ j hj
    unfold r
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.add_zero]
    exact id


/-- The probability bound for u = U / (2^d * V), with denominators cleared. -/
theorem avoid_bound (d U V : Nat) (unit : U ≤ 2^d*V)
    (root : bad d*V*U + 2*2^d*V^2 ≤ U^2) (k : Nat) :
    Acount d k * V^k * U ≤ 2^d * V * U^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_right U (show Acount d 0 ≤ 1 from count_le _ 1))
        (by simpa)
    | 1 =>
      simp only [Nat.pow_one]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right V
        (by simpa [Acount] using count_le (Avoid d 1) (2^d)))
    | k+2 =>
      have ha := Nat.mul_le_mul_right (bad d * V) (ih (k+1) (by omega))
      have hb := Nat.mul_le_mul_right (2 * 2^d * V^2) (ih k (by omega))
      calc
        _ ≤ (Acount d (k+1)*bad d + Acount d k*2*2^d) * V^(k+2) * U :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (avoid_step d k))
        _ = Acount d (k+1) * V^(k+1) * U * (bad d*V) +
            Acount d k * V^k * U * (2*2^d*V^2) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.pow_succ V (k+1), Nat.pow_succ V k, Nat.pow_two]
          ac_rfl
        _ ≤ _ := Nat.add_le_add ha hb
        _ = 2^d * V * U^k * (bad d*V*U + 2*2^d*V^2) := by
          rw [Nat.mul_add, Nat.pow_succ U k]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ root
        _ = _ := by rw [Nat.pow_add, Nat.mul_assoc (2^d * V)]

end Laver.Dynamics.Words
