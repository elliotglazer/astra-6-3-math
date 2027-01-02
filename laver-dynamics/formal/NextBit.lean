import Fourth
import Square

/-! The fourth-drop example needs only the action at 256 in the lifted
table. We keep T symbolic to avoid constructing the table or its size. -/
namespace Laver.Dynamics

theorem low_actions {m : Nat} (room : 256*256 < m) :
    act m (2^256-3) 0 = 1 ∧ act m (2^256-3) 1 = 256 := by
  have first : act m (2^256-3) 0 = 1 := by
    rw [act, Nat.pow_zero, table_one, v_mod]
    have lo := (le_v (by omega : 1 ≤ m) (2^256-3+1)).mpr (by decide)
    have hi : ¬2 ≤ v m (2^256-3+1) :=
      fun h ↦ (by decide : ¬ 2^2 ∣ 2^256-3+1) ((le_v (by omega : 2 ≤ m) _).mp h)
    omega
  have one : act m 1 0 = 1 := by
    rw [act, Nat.pow_zero, table_one, v_mod]
    exact v_pow (by omega : 1 ≤ m)
  have h := act_intertwine m (2^256-3) 1 0
  rw [first,one,table_one] at h
  refine ⟨first, h.symm.trans ?_⟩
  rw [act,table_mod_left]
  exact Words.scaling 3 (d := 256) rfl room (i := 1) (by decide)

theorem fourth_of_next_bit {T : Nat} (room : 256*256 ≤ T)
    (hit : act (T+1) (2^256-3) 256 = T) :
    (∀ m, fourth m (2^256-3) ↔ T < m) ∧
    R (T+1) (2^256-3) 3 = 2^T ∧ R (T+1) (2^256-3) 4 = 0 := by
  obtain ⟨first,second⟩ := low_actions (m := T+1) (by omega)
  exact delayed_fourth (by omega) (by decide) first second hit

variable {m r g n : Nat}

private theorem row_shift (s a i t : Nat) :
    table s a i = table s a (i+t) ↔ rowPeriod s a ∣ t := by
  constructor
  · intro eq
    have move (j : Nat) : table s a (i+j) = table s a (i+j+t) := by
      induction j with
      | zero => exact eq
      | succ j ih => rw [Nat.add_succ, Nat.succ_add, table_step, table_step s a (i+j+t), ih]
    have z := move (2^s-i%2^s)
    have dvd : rowPeriod s a ∣ i+(2^s-i%2^s) := by
      apply Nat.dvd_trans (rowPeriod_dvd ..)
      have h := Nat.mod_lt i (Nat.two_pow_pos s)
      have e := Nat.mod_add_div i (2^s)
      exact ⟨1+i/2^s, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
    exact (Nat.dvd_add_right dvd).mp ((zero_iff ..).mp (z.symm.trans ((zero_iff ..).mpr dvd)))
  · intro div
    cases i with
    | zero => rw [Nat.zero_add, (zero_iff ..).mpr div, (zero_iff ..).mpr (Nat.dvd_zero _)]
    | succ i => exact ((shift_iff ..).mpr div _ (Nat.succ_pos i)).symm

theorem row_kernel (s a x y : Nat) :
    table s a x = table s a y ↔ x % rowPeriod s a = y % rowPeriod s a := by
  have ordered (i t : Nat) :
      table s a i = table s a (i+t) ↔ i % rowPeriod s a = (i+t) % rowPeriod s a := by
    rw [row_shift]
    constructor
    · rintro ⟨k,rfl⟩
      rw [Nat.add_mul_mod_self_left]
    · intro eq
      have e := Nat.mod_add_div i (rowPeriod s a)
      have f := Nat.mod_add_div (i+t) (rowPeriod s a)
      exact ⟨(i+t)/rowPeriod s a - i/rowPeriod s a, by rw [Nat.mul_sub]; omega⟩
  rcases Nat.le_total x y with h|h
  · simpa only [Nat.add_sub_of_le h] using ordered x (y-x)
  · rw [eq_comm,eq_comm (a := x % _)]
    simpa only [Nat.add_sub_of_le h] using ordered y (x-y)

/-- The fibers of the nth iterate are the residue classes modulo 2^r. -/
def Fibers (m g n r : Nat) : Prop :=
  r ≤ m ∧ ∀ x y : A m,
    power ⟨g%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ n x =
    power ⟨g%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ n y ↔ x.val%2^r = y.val%2^r

theorem fibers_zero (m g : Nat) : Fibers m g 0 m := by
  refine ⟨Nat.le_refl _, fun x y ↦ ?_⟩
  rw [power,power,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt,Fin.ext_iff]

private theorem power_right (a x : A m) (n : Nat) :
    power a (n+1) x = power a n (row a x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, ← power]

theorem Fibers.step {k : Nat} (h : Fibers m g n r) (per : rowPeriod r g = 2^k) :
    Fibers m g (n+1) k := by
  obtain ⟨j,le,eq⟩ := rowPeriod_power r g
  have e := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (show 2^k ∣ 2^j by rw [← per,← eq]; exact Nat.dvd_refl _)
  refine ⟨Nat.le_trans e (Nat.le_trans le h.1),fun x y ↦ ?_⟩
  rw [power_right,power_right,h.2]
  simp only [row,table_mod_left,project h.1,row_kernel,per]

/-- Cardinality of the image, witnessed by an enumeration without repetitions. -/
def Size (m g n d : Nat) : Prop :=
  ∃ e : Fin d → A m, (∀ i j, e i = e j → i = j) ∧
    ∀ y, (∃ i, e i = y) ↔ ∃ x, power ⟨g%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ n x = y

theorem Fibers.size (h : Fibers m g n r) : Size m g n (2^r) := by
  let lift := fun i : Fin (2^r) ↦ (⟨i.val,Nat.lt_of_lt_of_le i.isLt
    (Nat.pow_le_pow_right (by decide : 0 < 2) h.1)⟩ : A m)
  refine ⟨fun i ↦ power ⟨g%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ n (lift i),?_,?_⟩
  · intro i j eq
    have res := (h.2 _ _).mp eq
    simpa only [lift,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Fin.ext_iff] using res
  · intro y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨lift i,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨⟨x.val%2^r,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,(h.2 _ _).mpr ?_⟩
      exact Nat.mod_mod _ _

private theorem period_at {k : Nat} (le : r ≤ m)
    (hi : r ≤ act m g k) (lo : ∀ i, i < k → act m g i < r) :
    rowPeriod r g = 2^k := by
  obtain ⟨j,_,eq⟩ := rowPeriod_power r g
  have test (i : Nat) : r ≤ act m g i ↔ j ≤ i := by
    rw [act,v_table le,eq,Nat.pow_dvd_pow_iff_le_right (by decide)]
  have upper := (test k).mp hi
  have lower := (test j).mpr (Nat.le_refl _)
  have ge : k ≤ j := Nat.le_of_not_lt fun h ↦ Nat.not_lt_of_le lower (lo j h)
  rw [eq,Nat.le_antisymm upper ge]

private theorem period_succ {k : Nat} (le : r ≤ m)
    (lo : act m g k < r) (hi : r ≤ act m g (k+1)) :
    rowPeriod r g = 2^(k+1) := by
  apply period_at le hi
  intro i lt
  exact Nat.lt_of_le_of_lt (act_mono (by omega : i ≤ k)) lo

def Profile (m g a b c d : Nat) : Prop :=
  Size m g 0 (2^m) ∧ Size m g 1 (2^a) ∧ Size m g 2 (2^b) ∧
  Size m g 3 (2^c) ∧ Size m g 4 (2^d)

set_option exponentiation.threshold 260 in
theorem sizes_of_next_bit {T : Nat} (room : 256*256 ≤ T)
    (hit : act (T+1) (2^256-3) 256 = T) :
    Profile T (2^256-3) 256 1 0 0 ∧ Profile (T+1) (2^256-3) 257 2 1 0 := by
  obtain ⟨first,second⟩ := low_actions (m := T+1) (by omega)
  have prev : act (T+1) (2^256-3) 255 < T := by
    have le := act_mono (s := T+1) (a := 2^256-3) (by decide : 255 ≤ 256)
    have := act_strict (by omega : act (T+1) (2^256-3) 255 < T+1) (by decide : 255 < 256)
    omega
  have up := act_strict (by omega : act (T+1) (2^256-3) 256 < T+1) (by decide : 256 < 257)
  have mid := act_strict (by omega : act (T+1) (2^256-3) 1 < T+1) (by decide : 1 < 2)
  constructor
  · have z := fibers_zero T (2^256-3)
    have a := z.step (period_succ (by omega) prev (by simp only [Nat.reduceAdd]; omega))
    have b := a.step (period_succ (k := 0) (m := T+1) (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega))
    have c := b.step (period_at (k := 0) (m := T+1) (by omega) (by omega) (by omega))
    have d := c.step (period_at (k := 0) (m := T+1) (by omega) (by omega) (by omega))
    exact ⟨z.size,a.size,b.size,c.size,d.size⟩
  · have z := fibers_zero (T+1) (2^256-3)
    have a := z.step (period_succ (k := 256) (m := T+1) (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega))
    have b := a.step (period_succ (k := 1) (m := T+1) (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega))
    have c := b.step (period_succ (k := 0) (m := T+1) (by omega) (by omega) (by simp only [Nat.reduceAdd]; omega))
    have d := c.step (period_at (k := 0) (m := T+1) (by omega) (by omega) (by omega))
    exact ⟨z.size,a.size,b.size,c.size,d.size⟩

/-- Both conclusions of G23, with only the next bit as input. -/
theorem g23 (hit : act (2^2048+1) (2^256-3) 256 = 2^2048) :
    (∀ m, fourth m (2^256-3) ↔ 2^2048 < m) ∧
    Profile (2^2048) (2^256-3) 256 1 0 0 ∧ Profile (2^2048+1) (2^256-3) 257 2 1 0 := by
  have room : 256*256 ≤ 2^2048 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 16 ≤ 2048)
  exact ⟨(fourth_of_next_bit room hit).1,sizes_of_next_bit room hit⟩

end Laver.Dynamics
