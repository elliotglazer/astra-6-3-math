import Atoms

/-! Factor a row by taking the last atom at or below its label. -/
namespace Laver.Dynamics.Atoms

variable {s a w : Nat}

private theorem boundary (wp : 0 < w) (fit : w < 2^s) :
    v s w < v s (w+2^v s w) := by
  have hi := (v_ne fit).mpr (Nat.ne_of_gt wp)
  let t := v s w
  obtain ⟨b,hb⟩ := (le_v (v_le s w) w).mp (Nat.le_refl _)
  have odd : ¬ 2 ∣ b := by
    intro e
    have d : 2^(t+1) ∣ w := by
      rw [Nat.pow_succ]; exact hb.symm ▸ Nat.mul_dvd_mul_left (2^t) e
    exact Nat.not_succ_le_self t ((le_v hi w).mpr d)
  have even : 2 ∣ b+1 := by omega
  apply (le_v hi _).mpr
  rw [Nat.pow_succ, show w+2^v s w = 2^v s w*(b+1) by rw [Nat.mul_succ, ← hb]]
  exact Nat.mul_dvd_mul_left _ even

theorem remainder (hp : 0 < a) (ha : a+1 < 2^s) :
    a - last s a < 2^v s (last s a) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => rw [last, Nat.sub_self]; exact Nat.two_pow_pos _
    | succ a =>
      specialize ih (by omega) (by omega)
      have st := (classification hp ha).1
      have old := (classification (s := s) (a := a+1) (by omega) (by omega)).1
      have := old.le
      rw [last] at st ⊢
      split
      · rename_i h
        simp only [ite_eq_left h] at st
        have lim := st.maxV (a+2) (by omega) (Nat.le_refl _)
          ⟨1,(table_one ..).trans (Nat.mod_eq_of_lt ha)⟩
        have b := boundary old.atom.1 (by omega : last s (a+1) < 2^s)
        by_cases e : a+2 = last s (a+1) + 2^v s (last s (a+1))
        · rw [← e] at b; omega
        omega
      · rw [Nat.sub_self]; exact Nat.two_pow_pos _

def factors (s a : Nat) : List Nat :=
  if _h : 0 < a ∧ a+1 < 2^s then
    last s a :: factors s (a - last s a)
  else []
termination_by a
decreasing_by
  have := (classification _h.1 _h.2).1.atom.1
  omega

def product (s : Nat) : List Nat → Nat
  | [] => 0
  | u :: l => comp s u (product s l)

/-- The canonical list multiplies to the row name, hence acts by that
translation by `comp_table`. Every later factor has smaller valuation. -/
theorem factorization {a : Nat} (ha : a+1 < 2^s) :
    product s (factors s a) = a ∧
    (∀ u ∈ factors s a, Atom s u ∧ u ≤ a) ∧
    (factors s a).Pairwise (fun u w ↦ v s w < v s u) := by
  rw [factors]
  split
  · rename_i h
    have st := (classification h.1 ha).1
    have wp := st.atom.1
    have rem := remainder h.1 ha
    obtain ⟨eq,atoms,ord⟩ := factorization (a := a-last s a) (by omega)
    refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,ord⟩⟩
    · rw [product,eq,comp,st.run,show a+1+(2^s-1) = a+2^s by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro u hu
      rcases List.mem_cons.mp hu with e | tail
      · subst u; exact ⟨st.atom,st.le⟩
      exact ⟨(atoms u tail).1,Nat.le_trans (atoms u tail).2 (Nat.sub_le _ _)⟩
    · intro u hu
      obtain ⟨atU,small⟩ := atoms u hu
      by_cases le : v s (last s a) ≤ v s u
      · have := Nat.le_of_dvd atU.1 ((le_v (v_le ..) u).mp le)
        omega
      omega
  · rename_i h
    have : a = 0 := by omega
    simp [product, this]
termination_by a
decreasing_by omega

end Laver.Dynamics.Atoms
