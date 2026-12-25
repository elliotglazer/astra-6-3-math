import CubePrefix
import CubeCut

/-! The terminal low digit in T5 at the cubic cap. Locate the first
nonempty dyadic block above it. A full block saves a factor of two
immediately, a mixed block does so after compression at the next cut. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11 Gamma11.Backward LaverLowerBounds
open LaverLowerBounds.FiniteTable hiding act act_le act_mono
local notation "J" => LaverLowerBounds.FiniteTable.act tables

variable {n a : Nat}

private theorem cube_grow {k : Nat} (e : Nat) (hn : n = 2^(2^e))
    (first : J (n*n*n) a 0 = 0) (second : n ≤ J (n*n*n) a 1)
    (small : k < 2^e) (early : table (n*2^k+n*2^k) a (2^(2^k)) = 0) :
    table (n*n*n) a (2^n) = 0 := by
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have room := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at room
  have bound : 2^k < n := by rw [hn]; exact Nat.pow_lt_pow_right (by decide) small
  have limit : n*2^k+n*2^k ≤ n*n := by
    rw [← Nat.mul_add,← Nat.mul_two,← Nat.pow_succ]
    exact Nat.mul_le_mul_left _ (hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) small)
  rw [← tables_agree, ← le_act_iff tables (n*n*n) _ _ _ (by omega)] at early
  by_cases last : k.succ = 2^e
  · rw [← Nat.mul_add,← Nat.mul_two,← Nat.pow_succ,last,← hn] at early
    apply cube_amp e hn
    · rw [← action_agree,first]; omega
    · rw [← action_agree]; omega
    · rw [← action_agree]
      exact Nat.le_trans early (FiniteTable.act_mono tables _ _ (by omega))
  apply cube_grow e hn first second (show k+1 < 2^e by omega)
  have fit : n*2^(k+1)+n*2^(k+1) ≤ n*n*n := by
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]; omega
  rw [← tables_agree, ← le_act_iff tables _ _ _ _ fit,Nat.pow_succ']
  by_cases vis : J (n*n*n) a (2*2^k) < n*n*n
  · have grow := double_gap ⟨k,rfl⟩ vis
    rw [first] at grow
    rw [Nat.mul_left_comm,Nat.two_mul]
    omega
  · rw [Nat.pow_succ'] at fit
    omega
termination_by 2^e-k
decreasing_by omega

private theorem at_scale (e : Nat) (hn : n = 2^(2^e)) (i : Nat) (fit : i ≤ n) :
    table (n*i) (2^n-2) (2^i) = 0 := by
  rw [← tables_agree, ← le_act_iff tables (n*n+1) _ _ _
    (Nat.le_succ_of_le (Nat.mul_le_mul_left n fit)), action_agree,
    scaling e hn (Nat.lt_succ_self _) fit]
  exact Nat.le_refl _

theorem cube_terminal {n : Nat} (e : Nat) (hn : n = 2^(2^e)) (a : Nat)
    (word : a % 2^n = 2^n-2) (bg : 2^n ≤ a % 2^(n*n)) :
    table (n*n*n) a (2^n) = 0 := by
  have width : 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.two_pow_pos e)
  have sq := Nat.mul_le_mul_left n width
  have room := Nat.mul_le_mul_left (n*n) width
  rw [Nat.mul_two] at sq room
  obtain ⟨first,second⟩ := run_after_zero tables (a := a) (by omega : 0 < n)
    (by omega : n ≤ n*n*n) (by rw [word,Nat.pow_zero]; omega)
  obtain ⟨r,small,hit,prior⟩ := least_bounded_hit
    (P := fun j ↦ 2^n ≤ a % 2^(n*2^j)) (2^e) (by rw [← hn]; exact bg)
  cases r with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one,word] at hit
    have := Nat.two_pow_pos n
    omega
  | succ k =>
    let i := 2^k
    let d := n*i
    have dy : IsDyadic d := ⟨2^e+k,by rw [Nat.pow_add,← hn]⟩
    have nd : n ≤ d := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have le : i+i ≤ n := by
      unfold i
      rw [← Nat.mul_two,← Nat.pow_succ,hn]
      exact Nat.pow_le_pow_right (by decide) small
    have fit : d+d ≤ n*n := by unfold d; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ le
    have low : a % 2^d < 2^n := Nat.lt_of_not_ge (prior k (Nat.lt_succ_self _))
    have residue := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 nd)
    rw [Nat.mod_eq_of_lt low,word] at residue
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two] at hit
    have upper : 2^d ≤ a % 2^(d+d) := by
      apply Nat.le_of_not_gt
      intro lt
      have eq := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (Nat.le_add_right d d))
      rw [Nat.mod_eq_of_lt lt] at eq
      change 2^n ≤ a % 2^(d+d) at hit
      omega
    have twice : table (d+d) (a % 2^d) (2^(i+i)) = 0 := by
      rw [residue,show d+d = n*(i+i) by rw [Nat.mul_add]]
      exact at_scale e hn _ le
    rcases cube_cut e hn dy nd fit upper (i := i)
      (by rw [residue]; exact at_scale e hn _ (by omega)) twice with full | mixed
    · exact cube_grow e hn first second small full
    by_cases last : k.succ = 2^e
    · have edge : i+i = n := by unfold i; rw [← Nat.mul_two,← Nat.pow_succ,last,← hn]
      have endpt : d+d = n*n := by unfold d; rw [← Nat.mul_add,edge]
      rwa [ite_eq_left endpt,edge] at mixed
    have ne : d+d ≠ n*n := by
      have strict : i+i < n := by
        unfold i
        rw [← Nat.mul_two,← Nat.pow_succ,hn]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      unfold d
      rw [← Nat.mul_add]
      exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left strict (by omega))
    rw [ite_eq_right ne,Nat.add_assoc (d+d) d d] at mixed
    apply cube_grow e hn first second (show k+1 < 2^e by omega)
    rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    exact mixed

/-- The part of T6 used for both exceptional columns. -/
theorem cube_repeat {n : Nat} (e : Nat) (hn : n = 2^(2^e)) (x : Nat) (fit : x < 2^n) :
    table (n*n*n) (2^n-2) x = repeatBits n n x :=
  cube_prefix e hn (cube_guard e hn (cube_terminal e hn)) x fit

end Laver.Dynamics.Diagonal
