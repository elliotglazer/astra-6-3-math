import LT.Orbit

/-! Greedy classification of maximal proper row images.
All labels here are row labels, one less than the generator. -/

namespace Laver.Dynamics.Atoms

variable {s a u w x : Nat}

def Covers (s u a : Nat) : Prop := ∃ j, table s u j = a+1

def Atom (s a : Nat) : Prop :=
  0 < a ∧ a+1 < 2^s ∧ ∀ u, 0 < u → u < a → ¬ Covers s u a

/-- One comparison of periods per new label. -/
def last (s : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | a+2 => let w := last s (a+1)
           if rowPeriod s (a+2) ∣ w then w else a+2

theorem next_iff (s a u : Nat) :
    table s a (u+1) = table s a 1 ↔ rowPeriod s a ∣ u := by
  rw [← shift_iff]
  constructor
  · intro eq i hi
    cases i with
    | zero => omega
    | succ i =>
      induction i with
      | zero => rwa [Nat.add_comm]
      | succ i ih =>
        rw [Nat.succ_add, table_step, ih (Nat.succ_pos _), ← table_step]
  · intro h
    rw [Nat.add_comm]
    exact h 1 (by decide)

private theorem preceding (hu : u < a) (ha : a+1 < 2^s) (c : Covers s u a) :
    ∃ x, u < x ∧ x ≤ a ∧ Covers s u (x-1) ∧ table s x (u+1) = a+1 := by
  obtain ⟨j,h⟩ := c
  cases j with
  | zero => simp at h
  | succ j =>
    rw [table_step] at h
    have pos : table s u j ≠ 0 := by
      intro e
      rw [e, table_zero, Nat.mod_eq_of_lt (by omega)] at h
      omega
    have lo := (table_rise (s := s) (a := u) (by omega) j).resolve_left pos
    have hi := (table_rise (table_lt s u j) (u+1)).resolve_left (by omega)
    exact ⟨_, lo, by omega, ⟨j, by omega⟩, h⟩

theorem climb {u : Nat} (hp : 0 < u) (hu : u < a) (ha : a+1 < 2^s) (c : Covers s u a) :
    ∃ y, 0 < y ∧ y < a ∧ Covers s y (a-1) ∧ rowPeriod s a ∣ y := by
  obtain ⟨x,lo,hi,cx,eq⟩ := preceding hu ha c
  by_cases e : x = a
  · subst x
    exact ⟨u, hp, hu, cx, (next_iff ..).mp (by rwa [table_one, Nat.mod_eq_of_lt ha])⟩
  exact climb (by omega : 0 < x) (by omega) ha ⟨u+1,eq⟩
termination_by a-u
decreasing_by omega

theorem divides_of_v_le (dvd : rowPeriod s a ∣ u) (le : v s u ≤ v s w) :
    rowPeriod s a ∣ w := by
  obtain ⟨r,hr,eq⟩ := rowPeriod_power s a
  rw [eq, ← le_v hr] at dvd ⊢
  exact Nat.le_trans dvd le

private theorem bound_self (dvd : rowPeriod s a ∣ w) :
    v s a ≤ v s w := by
  have z := (zero_iff s a w).mpr dvd
  by_cases h : v s w < v s a
  · have e := act_fix_below s a _ h
    rw [← act_spec, z, (v_top s 0).mpr (by simp)] at e
    have := v_le s a
    omega
  omega

/-- If a candidate witness has higher valuation than the previous maximum,
its predecessor must actually be the preceding integer. -/
private theorem carry (ha : a+1 < 2^s) (dvd : rowPeriod s a ∣ w)
    (eq : table s x (u+1) = a+1) (hi : x ≤ a) (lt : v s w < v s u) : x = a := by
  have name : comp s x u = a := by
    rw [comp, eq, show a+1+(2^s-1) = a+2^s by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have e := (zero_iff s a w).mpr dvd
  rw [← name, comp_table] at e
  have eqv := act_fix_below s u _ lt
  rw [← act_spec] at eqv
  have div := divides_of_v_le ((zero_iff s x _).mp e)
    (Nat.le_of_lt (eqv ▸ lt) : v s (table s u w) ≤ v s u)
  rw [(next_iff ..).mpr div, table_one, Nat.mod_eq_of_lt (by omega)] at eq
  omega

structure State (s a w : Nat) : Prop where
  atom : Atom s w
  le : w ≤ a
  run : table s w (a-w+1) = a+1
  maxV : ∀ u, 0 < u → u ≤ a → Covers s u a → v s u ≤ v s w

theorem classification (hp : 0 < a) (ha : a+1 < 2^s) :
    State s a (last s a) ∧ (Atom s a ↔ last s a = a) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      have atom : Atom s 1 := ⟨by decide, ha, fun u _ _ ↦ by omega⟩
      rw [last]
      refine ⟨⟨atom, Nat.le_refl _, ?_, ?_⟩, iff_of_true atom rfl⟩
      · exact (table_one s 1).trans (Nat.mod_eq_of_lt ha)
      · intro u lo hi _
        rw [show u = 1 by omega]
        exact Nat.le_refl _
    | succ a =>
      have st := (ih (by omega) (by omega)).1
      let w := last s (a+1)
      have le : w ≤ a+1 := st.le
      have wp : 0 < w := st.atom.1
      rw [last]
      change State s (a+2) (if rowPeriod s (a+2) ∣ w then w else a+2) ∧
        (Atom s (a+2) ↔ (if rowPeriod s (a+2) ∣ w then w else a+2) = a+2)
      by_cases dvd : rowPeriod s (a+2) ∣ w
      · simp only [dvd, ite_eq_left]
        have run : table s w (a+2-w+1) = a+2+1 := by
          rw [show a+2-w = a+1-w+1 by omega, table_step, st.run,
            (next_iff ..).mpr dvd, table_one, Nat.mod_eq_of_lt ha]
        have no : ¬Atom s (a+2) := fun h ↦ h.2.2 w wp (by omega) ⟨_,run⟩
        refine ⟨⟨st.atom, by omega, run, ?_⟩, iff_of_false no (by omega)⟩
        intro u pos ub c
        by_cases e : u = a+2
        · subst u; exact bound_self dvd
        obtain ⟨x,lo,hi,cx,eq⟩ := preceding (by omega : u < a+2) ha c
        by_cases h : v s w < v s u
        · rw [carry ha dvd eq hi h] at cx
          exact st.maxV u pos (by omega) cx
        omega
      · simp only [ite_eq_right dvd]
        have atom : Atom s (a+2) := by
          refine ⟨by omega, ha, ?_⟩
          intro u pos ub c
          obtain ⟨y,yp,yb,cy,dy⟩ := climb pos ub ha c
          exact dvd (divides_of_v_le dy (st.maxV y yp (by omega) cy))
        refine ⟨⟨atom, Nat.le_refl _, ?_, ?_⟩, iff_of_true atom trivial⟩
        · rw [Nat.sub_self, table_one, Nat.mod_eq_of_lt ha]
        · intro u pos ub c
          have : u = a+2 := by
            by_cases e : u < a+2
            · exact False.elim (atom.2.2 u pos e c)
            omega
          subst u; exact Nat.le_refl _

end Laver.Dynamics.Atoms
