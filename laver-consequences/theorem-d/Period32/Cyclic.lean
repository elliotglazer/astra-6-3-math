import Q5Bounds.Q5.Index

/-! The size of a finite Laver table follows from the two laws. -/
namespace Period32.Cyclic
open Q5Bounds

variable {s r : Nat} (T : FiniteTable s)

/-- In the last 2r-1 rows, any column divisible by r can only
return 0 or s-r, by projection and growth along each row. -/
private theorem last (U : FiniteTable r) (div : r ∣ s)
    {x : Nat} (hx : s-2*r < x) (lt : x < s) (n : Nat) :
    T.mul x (r*n) = 0 ∨ T.mul x (r*n) = s-r := by
  have h : T.mul x (r*n) % r = 0 := by
    rw [T.projection U div,← U.mul_mod_right x (r*n),Nat.mul_mod_right,U.mul_zero]
  rcases T.row_grows x (r*n) lt with z|gt
  · exact Or.inl z
  have below := T.mul_lt x (r*n)
  have mult := Nat.dvd_sub div (Nat.dvd_of_mod_eq_zero h)
  have := FiniteTable.multiple_below_twice (show s - T.mul x (r*n) < r*2 by omega)
    (Nat.mod_eq_zero_of_dvd mult)
  omega

private theorem repeatValue {x r : Nat} (eq : T.mul x (r+r) = T.mul x r) (n : Nat) :
    T.mul x (r*n+r) = T.mul x r := by
  have shift (j : Nat) : T.mul x (r+r+j) = T.mul x (r+j) := by
    induction j with
    | zero => exact eq
    | succ j ih => rw [← Nat.add_assoc,← Nat.add_assoc r j,T.row_recurrence,
        T.row_recurrence x (r+j),ih]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show r*n+r+r = r+r+r*n by omega,shift,Nat.add_comm]
    exact ih

include T in
private theorem oddImpossible (U : FiniteTable r) (div : r ∣ s) (big : 2*r < s)
    (b : Nat) (odd : s = 2*r*b+r) : False := by
  have pos := U.positive
  have zero (x : Nat) (h : T.mul x (2*r) = 0) : T.mul x r = 0 := by
    rw [← T.periodic_multiple h b r,← odd,← T.mul_mod_right x s,Nat.mod_self,T.mul_zero]
  -- Rows above a return at r. This forces row a to count all the way
  -- to 2r before returning, contradicting the odd quotient.
  let a := s - 2*r
  have tail (x : Nat) (hx : a < x) (lt : x < s) : T.mul x r = 0 := by
    have h := last T U div hx lt 1
    have k := last T U div hx lt 2
    rw [Nat.mul_one] at h
    rw [Nat.mul_comm] at k
    rcases h with z|eq
    · exact z
    rcases k with z|eq'
    · exact zero x z
    rw [Nat.two_mul] at eq'
    have e := repeatValue T (eq'.trans eq.symm) (2*b)
    rw [show r*(2*b)+r = s by rw [← Nat.mul_assoc,Nat.mul_comm r 2,← odd],
      ← T.mul_mod_right x s,Nat.mod_self,T.mul_zero] at e
    exact e.symm
  have da : r ∣ a := Nat.dvd_sub div (Nat.dvd_mul_left r 2)
  have row (j : Nat) (hj : j ≤ 2*r) : T.mul a j = (a+j) % s ∨ j = 0 := by
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      left
      rcases ih (by omega) with eq|rfl
      · by_cases z : j = 0
        · subst j; exact T.mul_one a
        have lt : a+j < s := by unfold a; omega
        have h := tail (a+j) (by omega) lt
        have ha : T.mul (a+j) a = 0 := by
          rw [T.reduce_period h a,Nat.mod_eq_zero_of_dvd da,T.mul_zero]
        rw [T.row_recurrence,eq,Nat.mod_eq_of_lt lt,T.periodic_of_zero ha,T.mul_one,
          Nat.add_assoc]
      · exact T.mul_one a
  have hz := (row (2*r) le_rfl).resolve_right (by omega)
  rw [show a+2*r = s by unfold a; omega,Nat.mod_self] at hz
  have ha := (row r (by omega)).resolve_right (by omega)
  rw [Nat.mod_eq_of_lt (show a+r < s by unfold a; omega),zero a hz] at ha
  omega

include T in
theorem binary : ∃ d ≤ s, s = 2^d := by
  apply Classical.byContradiction
  intro hn
  have bad (k : Nat) (h : k ≤ s) : s ≠ 2^k := fun eq ↦ hn ⟨k,h,eq⟩
  have pos := T.positive
  have ladder (k : Nat) : 2^k ∣ s := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le := Nat.le_of_dvd pos ih
      have ne := bad k (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) le)
      obtain ⟨m,eq⟩ := ih
      rw [Nat.pow_succ]
      by_cases ev : m % 2 = 0
      · exact ⟨m/2,by rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ev),← eq]⟩
      have three : 3 ≤ m := by
        have one : m ≠ 1 := by intro h; rw [h,Nat.mul_one] at eq; contradiction
        have nz : m ≠ 0 := by intro h; rw [h,Nat.mul_zero] at eq; omega
        omega
      have big : 2 * 2^k < s := by
        have := Nat.mul_le_mul_left (2^k) three
        have p : 0 < 2^k := Nat.pow_pos (by decide)
        omega
      apply (oddImpossible T (tables k) ⟨m,eq⟩ big (m/2) ?_).elim
      calc
        s = 2^k * (2*(m/2)+1) := by rw [show 2*(m/2)+1 = m by omega,← eq]
        _ = _ := by rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (2^k) 2]
  exact Nat.not_lt_of_ge (Nat.le_of_dvd pos (ladder s)) Nat.lt_two_pow_self

end Period32.Cyclic
