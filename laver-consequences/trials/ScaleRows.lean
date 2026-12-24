import Consequences.Scaling
import LTF.HUGE.Natural
import LTF.GROWTH.Small.Complete

namespace LTF.GROWTH.LocalTrial.Long
open scoped LTF.HUGE.Finite
open LTF.A.Model LTF.GROWTH.Small LTF.E.Coded.PAQuery
open Checked
open Consequences
variable {s c i : Nat} (C : Spec s c)

private theorem modelLe {x y : Nat} (h : x ≤ y) : le x y := Nat.lt_or_eq_of_le h

private theorem natLe {x y : Nat} (h : le x y) : x ≤ y := h.elim Nat.le_of_lt Nat.le_of_eq

private theorem bound (a x : Nat) : J C a x ≤ s := natLe (C.table.action_bound a x)

private noncomputable def act (a x : Nat) := if x ≤ s then J C a x else x

private theorem within (a : Nat) {x : Nat} (h : x ≤ s) : act C a x = J C a x := ite_eq_left h

private noncomputable def rows : Rows where
  Row := Nat
  cap := s
  act := act C
  crit := val2 s
  app := C.table.star
  unit := 0
  comp a b := Classical.choose (TOP3.Command.compose C.table a b)
  identity x := by
    by_cases h : x ≤ s
    · rw [within C _ h]
      exact C.table.atZero (modelLe h)
    exact ite_eq_right h
  compose a b x := by
    by_cases h : x ≤ s
    · rw [within C _ h, within C _ h, within C _ (bound C b x)]
      exact (Classical.choose_spec (TOP3.Command.compose C.table a b)).action x
    simp only [act, ite_eq_right h]
  transport a b x := by
    by_cases h : x ≤ s
    · rw [within C a h, within C b h, within C _ (bound C a x), within C _ (bound C b x)]
      exact C.table.act_intertwine a b x
    simp only [act, ite_eq_right h]
  critical a b := by
    rw [within C _ (natLe (val2_bound s b))]
    exact C.table.action_spec a b
  fix a x h := by
    have b := val2_bound s a
    rw [within C _ (Nat.le_trans (Nat.le_of_lt h) (natLe b))]
    exact (C.table.fixed_iff b).mpr (le_refl _) x h
  mono a x y h := by
    by_cases hy : y ≤ s
    · rw [within C _ hy, within C _ (Nat.le_trans h hy)]
      exact natLe (C.table.act_mono (modelLe h))
    rw [show act C a y = y from ite_eq_right hy]
    by_cases hx : x ≤ s
    · rw [within C _ hx]
      exact Nat.le_trans (bound C a x) (by omega)
    rw [show act C a x = x from ite_eq_right hx]; exact h
  strict a x y h b := by
    have hy : y ≤ s := by
      by_cases hn : y ≤ s
      · exact hn
      rw [show act C a y = y from ite_eq_right (by omega)] at b
      omega
    rw [within C _ hy] at b ⊢
    rw [within C _ (by omega : x ≤ s)]
    have m : J C a x ≤ J C a y := natLe (C.table.act_mono (modelLe (Nat.le_of_lt h)))
    exact C.table.act_strict (Nat.lt_of_le_of_lt m b) h

private theorem third (room : 4 < s) : J C 1 2 = 4 := by
  have two : J C 1 1 = 2 := oneTwo C (by change 2 < s; omega)
  have star : C.table.star 1 1 = 2 := by
    change C.op 1 (num 1) = 2
    rw [C.one, resCut]
    exact smallCut (x := 2) (r := s) (pow_lt_pow_two (x := 1) (y := s) (by change 1 < s; omega))
  have u : J C (C.table.star 1 1) (J C 1 1) = J C 1 (J C 1 1) :=
    C.table.act_intertwine 1 1 1
  rw [two, star] at u
  exact u.symm.trans (Small.scale C 0 room 2 rfl 2 (le_refl _))

private theorem squareRow (m : Nat) (room : Scale.size m * Scale.size m < s) :
    ∃ a, val2 s a = 1 ∧ ∀ x, x ≤ Scale.size m → act C a x = Scale.size m * x := by
  let n := Scale.size m
  have hi : 1 < n := sizeLarge m
  have ns : n < s := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n (by omega)) room
  have big : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  let a := 2 ^ n - 2
  have e : S (S a) = P n := by change a + 1 + 1 = 2 ^ n; unfold a; omega
  have h (x : Nat) (l : x ≤ n) : J C a x = n * x :=
    Small.scale C m room a e x (modelLe l)
  refine ⟨a, ?_, fun x l ↦ (within C a (Nat.le_trans l (Nat.le_of_lt ns))).trans (h x l)⟩
  have lo : 1 ≤ val2 s a := by
    apply natLe
    apply (C.table.fixed_iff (modelLe (by omega : 1 ≤ s))).mp
    intro j hj
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact (h 0 (Nat.zero_le _)).trans (Nat.mul_zero _)
  have ne : J C a 1 ≠ 1 := by rw [h 1 (by omega), Nat.mul_one]; omega
  by_cases b : 1 < val2 s a
  · exact (ne ((C.table.fixed_iff (q := a) (val2_bound s a)).mpr (le_refl _) 1 b)).elim
  omega

private theorem sizeSucc (m : Nat) : Scale.size (m + 1) = 4 ^ (2 ^ m) := by
  change 2 ^ (2 ^ (m + 1)) = 4 ^ (2 ^ m)
  rw [Nat.pow_succ 2 m, Nat.mul_comm, Nat.pow_mul]

theorem longLine (top : J C 1 (4 ^ i * 4) < s) :
    Lines.Path (Three C 0) 1 (J C 1 (4 ^ i)) (Rows.Orbit.length i) := by
  have pos : 0 < 4 ^ i := Nat.pow_pos (by decide)
  have room : 4 ^ i * 4 < s := by
    by_cases b : s ≤ 4 ^ i * 4
    · have h : J C 1 (4 ^ i * 4) = s := C.table.action_full (modelLe b) 1
      omega
    omega
  let O : Rows.Orbit (rows C) i := by
    refine ⟨(1 : Nat), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact val2_pow (s := s) (zero_le _)
    · exact (within C 1 (Nat.zero_le _)).trans (firstOne C (by change 0 < s; omega))
    · exact (within C 1 (by omega : 1 ≤ s)).trans (oneTwo C (by change 2 < s; omega))
    · exact (within C 1 (by omega : 2 ≤ s)).trans (third C (by omega))
    · change act C 1 _ < s
      rwa [within C _ (Nat.le_of_lt room)]
    · intro k hk
      obtain ⟨b, u, v, _⟩ := moveIndex C (i := k) (by change k + 1 < s; omega)
      exact ⟨b, (within C b (Nat.zero_le _)).trans u, (within C b (by omega : 1 ≤ s)).trans v⟩
    · intro m E _ h
      change ∃ a, val2 s a = 1 ∧ ∀ x, x ≤ E → act C a x = E * x
      unfold E at *
      rw [← sizeSucc] at h ⊢
      exact squareRow C (m + 1) h
  have path := O.scaled_line i (Nat.le_refl i)
  change Lines.Path ((rows C).Step 0) 1 (act C 1 (4 ^ i)) _ at path
  rw [within C 1 (by omega : 4 ^ i ≤ s)] at path
  refine path.transport (fun _ _ h ↦ h.2.1) id ?_
  rintro x y ⟨_, xy, ys, a, crit, hx, hy⟩ _
  change y < s at ys
  exact ⟨a, crit, (within C a (Nat.zero_le s)).symm.trans hx,
    (within C a (by omega : x ≤ s)).symm.trans hy⟩

#print axioms longLine
end LTF.GROWTH.LocalTrial.Long
