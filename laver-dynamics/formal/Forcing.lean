import RowTail

/-! Finite forcing at moving cuts and a lower bound on each frequency above one.

At a cut s of scale t = 2^i, at most a fraction 2/t of the high words have exponent
above t. The next cut costs at most 1/t by induction. The mixed test costs at most
2/2^p ≤ 1/t since the chosen square scale p satisfies i+1 ≤ p. This geometric bound
avoids summing a separate series over square scales.
-/

namespace Laver.Dynamics.Words
open Gamma11 Gamma11.Backward LaverLowerBounds.FiniteTable

private theorem scale_interval {i : Nat} (hi : 2 ≤ i) :
    ∃ e, 2^e ≤ i ∧ i < 2*2^e := by
  obtain ⟨j,hj,min⟩ := least (P := fun j ↦ i < 2^j) ⟨i,Nat.lt_two_pow_self⟩
  cases j with
  | zero => simp at hj; omega
  | succ e =>
    rw [Nat.pow_succ'] at hj
    exact ⟨e, Nat.le_of_not_gt (fun h ↦ by have := min e h; omega), hj⟩

private theorem budget_width {j : Nat} (h : 2 ≤ j) : 2*j ≤ 2^j := by
  induction h with
  | refl => decide
  | @step j hj ih => change 2 ≤ j at hj; rw [Nat.pow_succ']; omega

private theorem next_cut {s t : Nat} (align : t ∣ s) :
    ∃ b, t ≤ b ∧ b ≤ 2*t ∧ 2*t ∣ s+b := by
  obtain ⟨k,rfl⟩ := align
  by_cases he : k%2 = 0
  · refine ⟨2*t,by omega,Nat.le_refl _,?_⟩
    rw [Nat.mul_comm 2, ← Nat.mul_add]
    exact Nat.mul_dvd_mul_left _ (by omega)
  refine ⟨t,Nat.le_refl _,by omega,?_⟩
  rw [Nat.mul_comm 2, ← Nat.mul_succ]
  exact Nat.mul_dvd_mul_left _ (by omega)

/-- Choose the next cut and a test width whose failure cost fits the geometric budget.
For t = 4 and 8, the initial alignment s ≡ t mod 16 allows us to take b = t. -/
private theorem test_width {i s t : Nat} (hi : 2 ≤ i) (ht : t = 2^i) (align : t ∣ s)
    (start : i ≤ 3 → 16 ∣ s+16-t) :
    ∃ b p, t ≤ b ∧ b ≤ 2*t ∧ 2*t ∣ s+b ∧ (i+1 ≤ 3 → 16 ∣ s+b+16-2*t) ∧
      i+1 ≤ p ∧ p ≤ t ∧ ∀ X, 2^s ∣ X → Mixed p (X / 2^s % 2^p) →
        X < 2^(s+b+2*t) → ell X ≤ t := by
  by_cases early : i ≤ 3
  · have step := start early
    have al : 4 ∣ s := Nat.dvd_trans (by rw [ht]; exact Nat.pow_dvd_pow 2 hi) align
    rcases show i = 2 ∨ i = 3 by omega with h | h <;> subst i <;> subst t
    · refine ⟨4,4,by decide,by decide,by omega,by omega,by decide,by decide,?_⟩
      intro X div mix fit
      exact (lemma6 1 rfl al div mix).1
        (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))
    refine ⟨8,4,by decide,by decide,by omega,by omega,by decide,by decide,?_⟩
    intro X div mix fit
    exact (lemma6 1 rfl al div mix).2.1
      (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨b,lo,up,dv⟩ := next_cut align
  obtain ⟨e,h₁,h₂⟩ := scale_interval hi
  have j : 4 ≤ 2^e := by
    have : 2 ≤ e := by
      apply Nat.le_of_not_gt; intro h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 1 by omega)
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) this
  let p := 2^(2^e)
  have big : 16 ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) j
  have pt : p ≤ t := ht.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) h₁
  have ps : p ∣ s := Nat.dvd_trans (ht.symm ▸ Nat.pow_dvd_pow 2 h₁) align
  have cost : i+1 ≤ p := Nat.le_trans h₂ (budget_width (by omega))
  refine ⟨b,p,lo,up,dv,by omega,cost,pt,?_⟩
  intro X div mix fit
  have est := lemma6 e (d := p) rfl ps div mix
  have sq := Nat.mul_le_mul_left p big
  rw [Nat.mul_comm p 16] at sq
  by_cases short : i < 2^e+2
  · have : t ≤ 4*p := by
      rw [ht, Nat.mul_comm 4]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i ≤ 2^e+2 by omega)) (by rw [Nat.pow_add]; exact Nat.le_refl _)
    exact Nat.le_trans (est.1
      (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))) pt
  have low : 4*p ≤ t := by
    rw [ht, Nat.mul_comm 4]
    exact Nat.le_trans (by rw [Nat.pow_add]; exact Nat.le_refl _)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt short))
  have high : 2*t ≤ p*p := by
    rw [ht, ← Nat.pow_succ', show p*p = 2^(2*2^e) by rw [Nat.two_mul, Nat.pow_add]]
    exact Nat.pow_le_pow_right (by decide) h₂
  exact Nat.le_trans (est.2.2
    (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega)))) low

private theorem descend_cut {s b p t i : Nat} (ht : t = 2^i) (dv : 2*t ∣ s+b)
    (pb : p ≤ b) (test : ∀ X, 2^s ∣ X → Mixed p (X / 2^s % 2^p) →
      X < 2^(s+b+2*t) → ell X ≤ t)
    {x y : Nat} (hy : y < 2^b) (high : ell (2^(s+b)*x) ≤ 2*t)
    (mix : Mixed p (y%2^p)) :
    ell (2^s*(2^b*x+y)) ≤ t := by
  let X := 2^(s+b)*x
  have fit := Nat.mul_lt_mul_of_pos_left hy (Nat.two_pow_pos s)
  rw [← Nat.pow_add] at fit
  have dy : IsDyadic (2*t) := ⟨i+1,by rw [Nat.pow_succ',ht]⟩
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
    replace_high dy dv (Nat.dvd_mul_right ..) high fit]
  apply test
  · exact Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right ..))
      (Nat.dvd_mul_left ..)) (Nat.dvd_mul_right ..)
  · rw [Nat.mul_comm _ (2^(s+b)), Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos s)]
    obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 pb
    rw [ha, Nat.mul_assoc, Nat.mul_add_mod]
    exact mix
  refine Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left high (s+b)))
  rw [Nat.add_comm (s+b), Nat.pow_add (2) (ell X), Nat.sub_mul, Nat.one_mul]
  have := Nat.le_mul_of_pos_left (2^(s+b)) (Nat.two_pow_pos (ell X))
  change (2^ell X * 2^(s+b) - 2^(s+b)) + 2^s*y < 2^ell X * 2^(s+b)
  omega

private noncomputable def excess (s t n : Nat) :=
  count (fun x ↦ ¬ell (2^s*x) ≤ t) (2^n)

private theorem step_cost {s b p t i n : Nat} (ht : t = 2^i) (dv : 2*t ∣ s+b)
    (pb : p ≤ b) (cost : i+1 ≤ p) (test : ∀ X, 2^s ∣ X → Mixed p (X / 2^s % 2^p) →
      X < 2^(s+b+2*t) → ell X ≤ t)
    (ih : excess (s+b) (2*t) n * (2*t) ≤ 2*2^n) :
    excess s t (b+n) * t ≤ 2*2^(b+n) := by
  let h := fun x ↦ ¬ell (2^(s+b)*x) ≤ 2*t
  let a := 2^(b-p)*2
  have step : excess s t (b+n) ≤ 2^n*a + excess (s+b) (2*t) n*2^b := by
    unfold excess
    rw [Nat.pow_add]
    apply grid
    intro x _
    by_cases hx : h x
    · rw [ite_eq_left hx]
      exact Nat.le_trans (count_le ..) (Nat.le_add_left ..)
    rw [ite_eq_right hx, Nat.add_zero]
    have high := Classical.byContradiction hx
    refine Nat.le_trans (mono (q := fun y ↦ ¬Mixed p (y%2^p)) ?_) ?_
    · intro y hy bad mix
      exact bad (descend_cut ht dv pb test hy high mix)
    rw [lift_count (fun y ↦ ¬Mixed p y) pb]
    exact Nat.mul_le_mul_left _ (homogeneous _)
  have ha : a*t ≤ 2^b := by
    unfold a
    rw [Nat.mul_assoc, ht, ← Nat.pow_succ', ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : excess (s+b) (2*t) n * t ≤ 2^n := by
    rw [Nat.mul_left_comm] at ih
    omega
  refine Nat.le_trans (Nat.mul_le_mul_right t step) ?_
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_right_comm _ (2^b) t, Nat.pow_add,
    Nat.two_mul (2^b*2^n), Nat.mul_comm (2^b) (2^n)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_right _ hh)

/-- If the last cut would exceed the word length, extend the word up to that cut.
Every extension of a word above the threshold is still above the threshold. -/
private theorem restrict_cost {s t n m : Nat} (le : n ≤ m)
    (h : excess s t m * t ≤ 2*2^m) : excess s t n * t ≤ 2*2^n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m-n))
  rw [← Nat.mul_assoc, Nat.mul_left_comm _ 2, ← Nat.pow_add, Nat.sub_add_cancel le]
  apply Nat.le_trans _ h
  apply Nat.mul_le_mul_right
  unfold excess
  rw [← lift_count _ le]
  apply mono
  intro x _ bad good
  have bound := ell_prefix (2^s*x) (s+n)
  rw [Nat.pow_add, Nat.mul_mod_mul_left] at bound
  exact bad (Nat.le_trans bound good)

private theorem moving_cuts {i s t n : Nat} (hi : 2 ≤ i) (ht : t = 2^i) (align : t ∣ s)
    (start : i ≤ 3 → 16 ∣ s+16-t) : excess s t n * t ≤ 2*2^n := by
  induction n using Nat.strongRecOn generalizing i s t with
  | ind n ih =>
    by_cases stop : n = 0
    · subst n
      simp [excess,count,ell_zero]
    obtain ⟨b,p,lo,_,dv,nextStart,cost,pt,test⟩ := test_width hi ht align start
    have pos : 0 < t := ht.symm ▸ Nat.two_pow_pos i
    have upper := ih (n-b) (by omega) (i := i+1) (t := 2*t) (by omega)
      (by rw [Nat.pow_succ', ht]) dv nextStart
    exact restrict_cost (by omega) (step_cost ht dv (Nat.le_trans pt lo) cost test upper)

private theorem count_compl (P : Nat → Prop) (n : Nat) :
    count P n + count (fun x ↦ ¬P x) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count.eq_2 _ n]
    split <;> omega

/-- A fixed suffix gives one distinct witness per admissible high word. -/
private theorem suffix_count {P Q : Nat → Prop} {m n y : Nat} (hy : y < m)
    (h : ∀ i, i < n → P i → Q (m*i+y)) :
    count P n ≤ count Q (m*n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have prev := ih (fun i hi ↦ h i (by omega))
    rw [Nat.mul_succ, split_count Q, count.eq_2 P]
    apply Nat.add_le_add prev
    split
    · rename_i good
      have eq := h n (by omega) good
      have hm : m = (y+1)+(m-(y+1)) := by omega
      generalize m-(y+1) = z at hm
      conv => rhs; arg 2; rw [hm]
      rw [split_count, count.eq_2 _ y, ite_eq_left eq]
      omega
    exact Nat.zero_le _

private theorem four_five {r : Nat} (hr : r ≤ 4) : T 4 5 r = 2 := by
  let w := (2^r-1)*2^4+5
  have fit : w < 2^8 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    unfold w; omega
  apply (Nat.pow_right_inj (by decide : 1 < 2)).mp
  change 2^ell w = 2^2
  rw [← actual fit, ← Cert.byteLength_eq _ (by omega)]
  unfold w
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega with h|h|h|h|h <;>
    subst r <;> decide +kernel

/-- G14. For any level at least four bits above d, at least 1/32 of its high
words with all lower positions cleared have exponent two. -/
theorem forcing_count {d n : Nat} (align : 16 ∣ d) (len : 4 ≤ n) :
    2^n ≤ count (fun x ↦ ell (2^d*x) = 2) (2^n) * 32 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le len
  let P := fun x ↦ ell (2^(d+4)*x) ≤ 4
  have low : 2^m ≤ count P (2^m)*2 := by
    have h := moving_cuts (s := d+4) (i := 2) (t := 4) (n := m)
      (by decide) rfl (by omega) (by omega)
    change count (fun x ↦ ¬P x) (2^m)*4 ≤ 2*2^m at h
    have := count_compl P (2^m)
    omega
  rw [Nat.pow_add]
  have step : count P (2^m) ≤ count (fun x ↦ ell (2^d*x) = 2) (2^4*2^m) := by
    apply suffix_count (y := 5) (by decide)
    intro x _ hx
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add,
      block (d := 4) ⟨2,rfl⟩ (by omega) (Nat.dvd_mul_right ..) (by decide) hx]
    exact four_five hx
  omega

/-- The scaled row reaches the smaller cap precisely at index k. -/
theorem scaled_period (e : Nat) {p k : Nat} (hp : p = 2^(2^e)) (big : 16 ≤ p)
    (lo : 2 ≤ k) (hi : k ≤ p) : rowPeriod (p*(k-1)+2) (2^p-2) = 2^k := by
  let s := p*(k-1)
  have eq : p*k = s+p := by
    unfold s
    rw [← Nat.mul_succ, show (k-1).succ = k by omega]
  have room : s+2 ≤ p*p+1 := by
    have := Nat.mul_le_mul_left p hi
    omega
  obtain ⟨r,_,hr⟩ := rowPeriod_power (s+2) (2^p-2)
  have hit (j : Nat) (hj : j ≤ p) : s+2 ≤ p*j ↔ r ≤ j := by
    rw [← scaling e hp (m := p*p+1) (by omega) hj, ← action_agree,
      le_act_iff _ _ _ _ _ room, tables_agree, zero_iff, hr,
      Nat.pow_dvd_pow_iff_le_right (by decide)]
  have h₁ := hit (k-1) (by omega)
  change s+2 ≤ s ↔ r ≤ k-1 at h₁
  have h₂ := hit k hi
  exact hr.trans (congrArg (fun i ↦ 2^i) (by omega : r = k))

/-- G15. The finite frequency bound holds for any eligible square scale p. -/
theorem positive_count (e : Nat) {p k n : Nat} (hp : p = 2^(2^e)) (big : 16 ≤ p)
    (lo : 2 ≤ k) (hi : k ≤ p) (len : p*(k-1)+4 ≤ n) :
    2^n ≤ count (fun b ↦ rowPeriod n b = 2^k) (2^n) * 2^(p*(k-1)+5) := by
  let s := p*(k-1)
  have ps : p ≤ s := Nat.le_mul_of_pos_right _ (by omega)
  have align : 16 ∣ s := by
    have dp : 16 ∣ p := by
      rw [hp] at big ⊢
      exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (show 2^4 ≤ 2^(2^e) from big))
    exact Nat.dvd_trans dp (Nat.dvd_mul_right ..)
  let a := 2^p-2
  have fit : a < 2^s := by
    have := Nat.two_pow_pos p
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ps
    unfold a; omega
  let y := 2^s-1-a
  have fy : y < 2^s := by unfold y; omega
  have model : ell (3*2^s+y) = k := by
    have shift : 2^(s+2) = 2^s*4 := Nat.pow_add ..
    have ha := actual (m := s+2) (w := 3*2^s+y) (by omega)
    rw [show 2^(s+2)-1-(3*2^s+y) = a by unfold y; omega,
      scaled_period e hp big lo hi] at ha
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp ha.symm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  have good := forcing_count (n := m) align (by omega)
  rw [← reverse_count]
  let Q := fun w ↦ rowPeriod (s+m) (2^(s+m)-1-w) = 2^k
  have lift : count (fun x ↦ ell (2^s*x) = 2) (2^m) ≤ count Q (2^(s+m)) := by
    rw [Nat.pow_add]
    apply suffix_count fy
    intro x hx high
    have size : 2^s*x+y < 2^(s+m) := by
      rw [Nat.pow_add]
      have := Nat.mul_le_mul_left (2^s) hx
      rw [Nat.mul_succ] at this
      omega
    unfold Q
    rw [actual size, replace_high (d := 2) ⟨1,rfl⟩ (by omega)
      (Nat.dvd_mul_right ..) (Nat.le_of_eq high) fy, high, model]
  change 2^(s+m) ≤ count Q (2^(s+m))*2^(s+5)
  calc
    _ = 2^s*2^m := Nat.pow_add ..
    _ ≤ 2^s*(count Q (2^(s+m))*32) :=
      Nat.mul_le_mul_left _ (Nat.le_trans good (Nat.mul_le_mul_right _ lift))
    _ = _ := by rw [Nat.pow_add 2 s 5, Nat.mul_left_comm]

end Laver.Dynamics.Words
