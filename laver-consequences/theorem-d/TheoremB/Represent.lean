import TheoremB.Descent
import TheoremB.Coloring

/-! Sums of at most three monomials realize the three shifts needed by a row. -/

namespace TheoremB.Polys
open Polynomial

variable {b d n m u v i w y x : ℕ}

/-- An offset divided by b is the value of a small integral polynomial. -/
def Repr (b d n u : ℕ) : Prop :=
  ∃ p : ℤ[X], p.coeff 0 = 0 ∧ p.natDegree ≤ 200 ∧ (∀ i, (p.coeff i).natAbs ≤ n) ∧
    0 ≤ values p d ∧ b*(values p d).toNat = u

theorem repr_zero : Repr b d n 0 := by
  refine ⟨0,by simp,by simp,fun i ↦ by simp,by simp [values],by simp [values]⟩

theorem repr_mono (div : b ∣ u) (bd : u ≤ n) (pos : 0 < i) (deg : i ≤ 200) :
    Repr b d n (u*d^i) := by
  obtain ⟨a,rfl⟩ := div
  by_cases h : b = 0
  · simp only [h,zero_mul]; exact repr_zero
  have ha : a ≤ n := (Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero h)).trans bd
  refine ⟨monomial i (a : ℤ),by simp [coeff_monomial,pos.ne'],
    (natDegree_monomial_le _).trans deg,?_,?_,?_⟩
  · intro j
    rw [coeff_monomial]
    split <;> simp [ha]
  · rw [values,eval_monomial,← Nat.cast_pow,← Nat.cast_mul]; omega
  · rw [values,eval_monomial,← Nat.cast_pow,← Nat.cast_mul,Int.toNat_natCast,Nat.mul_assoc]

theorem Repr.add (hu : Repr b d n u) (hv : Repr b d m v) : Repr b d (n+m) (u+v) := by
  obtain ⟨p,pz,pd,hp,lp,rfl⟩ := hu
  obtain ⟨q,qz,qd,hq,lq,rfl⟩ := hv
  refine ⟨p+q,by simp [pz,qz],(natDegree_add_le _ _).trans (max_le pd qd),?_,?_,?_⟩
  · intro j
    rw [coeff_add]
    have := hp j
    have := hq j
    omega
  · have e : values (p+q) d = values p d + values q d := eval_add
    rw [e]; omega
  · have e : values (p+q) d = values p d + values q d := eval_add
    rw [e,← Nat.mul_add]
    congr 1
    omega

theorem Repr.use (h : Repr b d n u) (le : 2*n+1 ≤ T) :
    Available (allPolys T) b d u := by
  obtain ⟨p,pz,pd,hp,lp,rfl⟩ := h
  by_cases z : p = 0
  · left; simp [z,values]
  exact Or.inr ⟨values p,⟨p,⟨z,pz,pd,fun j ↦ by have := hp j; omega⟩,rfl⟩,lp,rfl⟩

/-- A shift and its quotient after dividing by y. -/
def Split (b d n y u : ℕ) :=
  Repr b d n u ∧ ∃ w, y*w = u ∧ b ∣ w ∧ Repr b d n w

theorem split_zero : Split b d n y 0 :=
  ⟨repr_zero,0,Nat.mul_zero _,dvd_zero _,repr_zero⟩

theorem Split.add (hu : Split b d n y u) (hv : Split b d m y v) :
    Split b d (n+m) y (u+v) := by
  obtain ⟨ru,w,hw,dw,rw⟩ := hu
  obtain ⟨rv,x,hx,dx,rx⟩ := hv
  exact ⟨ru.add rv,w+x,by rw [Nat.mul_add,hw,hx],Nat.dvd_add dw dx,rw.add rx⟩

theorem Split.offset (h : Split b d m y u) (hy : Repr b d n y)
    (size : 2*(m+n)+1 ≤ T) : Offsets (allPolys T) b d y u := by
  obtain ⟨ru,w,hw,dw,rw⟩ := h
  exact ⟨w,hw,dw,ru.use (by omega),rw.use (by omega),(rw.add hy).use size⟩

end TheoremB.Polys
