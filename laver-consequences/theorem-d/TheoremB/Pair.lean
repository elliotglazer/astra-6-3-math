import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite forcing argument of B(1), starting from the red shifts.
The hypotheses describe a single progression in a given coloring. -/

namespace TheoremB.Pair

variable {b R M U A y t p v r e c z a f : ℕ} {χ : ℕ → Bool}

def Solution (χ : ℕ → Bool) (b R M : ℕ) : Prop :=
  ∃ x y : ℕ, b ∣ x ∧ b ∣ y ∧ R < x ∧ 2*R*x < y ∧ x ≤ M ∧ y ≤ M ∧
    x+y ≤ M ∧ x*y ≤ M ∧ χ y = χ x ∧ χ (x+y) = χ x ∧ χ (x*y) = χ x

structure Small (b R U x : ℕ) : Prop where
  dvd : b ∣ x
  big : R < x
  fits : x ≤ U

structure Room (b R M U A : ℕ) : Prop where
  gap : 2 ≤ R
  dvd : b ∣ A
  large : (2*R+1)*(U+1) < A
  fits : (A+1)*(U+1)^3 ≤ M

/-- Red at all three shifts for u. Here w = u/y. -/
def Shift (χ : ℕ → Bool) (b A y u : ℕ) : Prop :=
  ∃ w, y*w = u ∧ b ∣ w ∧ χ (A+u) = χ A ∧ χ (A+w) = χ A ∧ χ (A+w+y) = χ A

structure Row (b R U : ℕ) (offset : ℕ → Prop) (p v : ℕ) : Prop where
  left : Small b R U p
  right : Small b R U v
  fits : p*v ≤ U
  shifts : ∃ r, p*r = v ∧ ∀ u, u = 0 ∨ u = p ∨ u = v ∨ u = p*v ∨ u = r ∨ u = r+p →
    offset u

private theorem other {x y z : Bool} (h : x ≠ z) (k : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem product {x Y : ℕ} (room : Room b R M U A)
    (no : ¬ Solution χ b R M) (sx : Small b R U x)
    (dvd : b ∣ Y) (sep : 2*R*x < Y) (bound : Y ≤ (A+1)*(U+1)^2)
    (same : χ Y = χ x) (add : χ (Y+x) = χ x) :
    χ (Y*x) ≠ χ x := by
  intro mul
  have hx := sx.big
  have h := room.gap
  have hy : 2 ≤ Y := by nlinarith
  have fit : Y*x ≤ M := by
    refine (Nat.mul_le_mul bound (sx.fits.trans (Nat.le_succ U))).trans ?_
    rw [Nat.mul_assoc, ← Nat.pow_succ]; exact room.fits
  have sum : Y+x ≤ Y*x := by nlinarith
  refine no ⟨x,Y,sx.dvd,dvd,hx,sep,by omega,by omega,?_,?_,same,?_,?_⟩
  · omega
  · rw [Nat.mul_comm]; exact fit
  · rw [Nat.add_comm]; exact add
  · rw [Nat.mul_comm]; exact mul

private theorem Room.sep {x Y : ℕ} (room : Room b R M U A) (hx : x ≤ U) (hy : A ≤ Y) :
    2*R*x < Y := by
  exact (Nat.mul_le_mul (Nat.le_succ _) (hx.trans (Nat.le_succ U))).trans_lt
    (room.large.trans_le hy)

private theorem Room.lift (_room : Room b R M U A) {X : ℕ} (h : X ≤ (A+1)*(U+1)) :
    X ≤ (A+1)*(U+1)^2 :=
  h.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem propagate (room : Room b R M U A) (no : ¬ Solution χ b R M)
    (sy : Small b R U y) (red : χ y = χ A) (row : Row b R U (Shift χ b A y) p v)
    (diff : χ p ≠ χ v) : χ (p*v) = χ v := by
  obtain ⟨r,pr,sh⟩ := row.shifts
  have hp := row.left.big
  have hv := row.right.fits
  have hpu := row.left.fits
  have rle : r ≤ U := by nlinarith
  have pos : 0 < y := Nat.zero_lt_of_lt sy.big
  have blue (u : ℕ) (small : u ≤ U) (h : Shift χ b A y u) : χ (A*y+u) ≠ χ A := by
    obtain ⟨w,hw,dw,_,cw,cy⟩ := h
    have wu : w ≤ U := by nlinarith
    have bo : A+w ≤ (A+1)*(U+1) := by nlinarith
    have col := product room no sy (Nat.dvd_add room.dvd dw)
      (room.sep sy.fits (Nat.le_add_right A w)) (room.lift bo)
      (cw.trans red.symm) (cy.trans red.symm)
    rw [Nat.add_mul, Nat.mul_comm w, hw,red] at col
    exact col
  obtain ⟨C,dc,lo,hi,col⟩ : ∃ C, b ∣ C ∧ A ≤ C ∧ C ≤ A*(U+1) ∧
      ∀ u, u ≤ U → Shift χ b A y u → χ (C+u) = χ p := by
    by_cases rp : χ p = χ A
    · exact ⟨A,room.dvd,le_rfl,by nlinarith,fun _ _ h ↦ h.choose_spec.2.2.1.trans rp.symm⟩
    · exact ⟨A*y,dvd_mul_of_dvd_left room.dvd _,by nlinarith,
        Nat.mul_le_mul_left _ (sy.fits.trans (Nat.le_succ U)),fun u small h ↦ other (blue u small h) rp⟩
  have hc : χ C = χ p := by simpa using col 0 (Nat.zero_le _) (sh _ (by simp))
  have bound : C+r ≤ (A+1)*(U+1) := by nlinarith
  have cp := product room no row.left dc (room.sep hpu lo) (room.lift (by omega))
    hc (col p hpu (sh _ (by simp)))
  have rp : r+p ≤ U := by
    have := row.fits
    have := row.right.big
    have := room.gap
    have : r ≤ v := by nlinarith
    nlinarith [Nat.mul_le_mul_left p (show 2 ≤ v by omega),
      Nat.mul_le_mul_right v (show 2 ≤ p by omega)]
  have plus := product room no row.left
    (Nat.dvd_add dc (show b ∣ r by
      obtain ⟨w,hw,dw,_⟩ := sh r (by simp)
      rw [← hw]; exact dvd_mul_of_dvd_right dw _))
    (room.sep hpu (lo.trans (Nat.le_add_right C r))) (room.lift bound)
    (col r rle (sh _ (by simp))) (by rw [Nat.add_assoc]; exact col _ rp (sh _ (by simp)))
  rw [Nat.add_mul,Nat.mul_comm r,pr] at plus
  by_contra ne
  have pv : χ (p*v) = χ p := other ne diff
  have big : R < p*v := by nlinarith [row.right.big]
  have both := product room no (x := p*v) ⟨dvd_mul_of_dvd_left row.left.dvd _,big,row.fits⟩
    dc (room.sep row.fits lo) (room.lift (by omega)) (hc.trans pv.symm)
    ((col _ row.fits (sh _ (by simp))).trans pv.symm)
  rw [pv,← Nat.mul_assoc] at both
  have upper : C*p ≤ (A+1)*(U+1)^2 := by
    rw [Nat.pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact product room no row.right (dvd_mul_of_dvd_left dc _)
    (room.sep hv (by nlinarith)) upper (other cp (Ne.symm diff))
    (other plus (Ne.symm diff)) (other both (Ne.symm diff))

/-- The three rows in the table of §5.3. -/
structure Rows (b R U : ℕ) (offset : ℕ → Prop) (t c : ℕ) : Prop where
  first : ∀ j, 2 ≤ j → j ≤ 24 → Row b R U offset t (t^j)
  second : ∀ z, z = t ∨ z = t^5 → ∀ f, f = c ∨ f = c+1 →
    ∀ a, a = 2 ∨ a = 4 → ∀ j, a ≤ j → j ≤ 2*a → Row b R U offset z (f*z^j)
  third : ∀ z, z = t ∨ z = t^5 → ∀ f, f = c ∨ f = c+1 →
    ∀ a, a = 2 ∨ a = 4 → Row b R U offset (f*z^a) (z^(a+1))

theorem Rows.map {P Q : ℕ → Prop} (rows : Rows b R U P t c)
    (h : ∀ x, P x → Q x) : Rows b R U Q t c := by
  have go {p v} (r : Row b R U P p v) : Row b R U Q p v := by
    obtain ⟨a,ha,sh⟩ := r.shifts
    exact ⟨r.left,r.right,r.fits,a,ha,fun u hu ↦ h u (sh u hu)⟩
  exact ⟨fun j l u ↦ go (rows.first j l u),
    fun z hz f hf a ha j l u ↦ go (rows.second z hz f hf a ha j l u),
    fun z hz f hf a ha ↦ go (rows.third z hz f hf a ha)⟩

private theorem persist {x : ℕ → ℕ} {i j : ℕ} (h : i ≤ j) (diff : χ t ≠ χ (x i))
    (step : ∀ k, i ≤ k → k < j → χ t ≠ χ (x k) → χ (x (k+1)) = χ (x k)) :
    χ (x j) = χ (x i) := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have eq := ih (fun k hk lt ↦ step k hk (Nat.lt_succ_of_lt lt))
    exact (step j h (Nat.lt_succ_self _) (by rw [eq]; exact diff)).trans eq

private theorem five (step : ∀ j : ℕ, 2 ≤ j → j ≤ 24 →
    χ t ≠ χ (t^j) → χ (t*t^j) = χ (t^j)) :
    ∃ z, (z = t ∨ z = t^5) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 5 → χ (z^j) = χ z := by
  by_cases h : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → χ (t^j) = χ t
  · exact ⟨t,Or.inl rfl,h⟩
  push Not at h
  obtain ⟨i,hi,le,ne⟩ := h
  have lo : 2 ≤ i := by
    by_contra! lt
    have : i = 1 := by omega
    simp [this] at ne
  have eq (j : ℕ) (jl : 5 ≤ j) (ju : j ≤ 25) : χ (t^j) = χ (t^i) := by
    apply persist (x := fun k ↦ t^k) (le.trans jl) (Ne.symm ne)
    intro k ik kj d
    rw [Nat.pow_succ']
    exact step k (by omega) (by omega) d
  refine ⟨t^5,Or.inr rfl,?_⟩
  intro j hj uj
  rw [← Nat.pow_mul]
  exact (eq _ (by omega) (by omega)).trans (eq 5 le_rfl (by decide)).symm

private theorem finish (room : Room b R M U A) (no : ¬ Solution χ b R M)
    (hc : c = 2*R+1) (sx : Small b R U t) (cu : c*t ≤ U)
    (h : χ (c*t) = χ t) (s : χ ((c+1)*t) = χ t) (m : χ (c*t^2) = χ t) : False := by
  have sep : 2*R*t < c*t := by rw [hc,Nat.succ_mul (2*R) t]; have := sx.big; omega
  have fits : c*t ≤ (A+1)*(U+1) := by nlinarith
  apply product room no sx (dvd_mul_of_dvd_right sx.dvd c) sep (room.lift fits) h
  · rw [← Nat.succ_mul]; exact s
  · rw [Nat.mul_assoc,← Nat.pow_two]; exact m

theorem from_red (room : Room b R M U A) (hc : c = 2*R+1) (sy : Small b R U y)
    (red : χ y = χ A) (rows : Rows b R U (Shift χ b A y) t c) : Solution χ b R M := by
  by_contra no
  have go := fun {p v} (row : Row b R U (Shift χ b A y) p v) ↦ propagate room no sy red row
  obtain ⟨z,hz,mono⟩ := five (fun j lo hi ↦ go (rows.first j lo hi))
  have force (f : ℕ) (hf : f = c ∨ f = c+1) (a : ℕ) (ha : a = 2 ∨ a = 4) :
      χ (f*z^a) = χ z := by
    by_contra diff
    have eq : χ (f*z^(2*a+1)) = χ (f*z^a) := by
      apply persist (x := fun k ↦ f*z^k) (by omega) (Ne.symm diff)
      intro k ik kj d
      rw [Nat.pow_succ', ← Nat.mul_left_comm z f]
      exact go (rows.second _ hz _ hf _ ha k ik (by omega)) d
    have h := mono (a+1) (by omega) (by omega)
    have e := go (rows.third _ hz _ hf _ ha) (by rw [h]; exact diff)
    rw [Nat.mul_assoc,← Nat.pow_add,show a+(a+1) = 2*a+1 by omega,eq,h] at e
    exact diff e
  have left := (rows.second _ hz c (Or.inl rfl) 2 (Or.inl rfl) 2 le_rfl (by decide)).right
  have two : Small b R U (z^2) := by
    have sz := (rows.second _ hz c (Or.inl rfl) 2 (Or.inl rfl) 2 le_rfl (by decide)).left
    exact ⟨dvd_pow sz.dvd (by decide : 2 ≠ 0),
      sz.big.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _),
      (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans left.fits⟩
  have color := mono 2 (by decide) (by decide)
  refine finish room no hc two left.fits
    ((force c (Or.inl rfl) 2 (Or.inl rfl)).trans color.symm)
    ((force _ (Or.inr rfl) 2 (Or.inl rfl)).trans color.symm) ?_
  rw [← Nat.pow_mul]
  exact (force c (Or.inl rfl) 4 (Or.inr rfl)).trans color.symm

/-- It suffices to have the listed shifts for the four candidates at one step. -/
theorem from_shifts (room : Room b R M U A) (hc : c = 2*R+1)
    (shifts : ∀ y, y = e ∨ y = c*e ∨ y = (c+1)*e ∨ y = c*e^2 →
      Small b R U y ∧ ∃ t, Rows b R U (Shift χ b A y) t c) : Solution χ b R M := by
  by_contra no
  have blue (x) (hx : x = e ∨ x = c*e ∨ x = (c+1)*e ∨ x = c*e^2) : χ x ≠ χ A := by
    obtain ⟨sx,t,rows⟩ := shifts _ hx
    exact fun red ↦ no (from_red room hc sx red rows)
  have ne := blue e (by simp)
  exact finish room no hc (shifts e (by simp)).1 (shifts (c*e) (by simp)).1.fits
    (other (blue _ (Or.inr (Or.inl rfl))) ne)
    (other (blue _ (Or.inr (Or.inr (Or.inl rfl)))) ne)
    (other (blue _ (Or.inr (Or.inr (Or.inr rfl)))) ne)

end TheoremB.Pair
