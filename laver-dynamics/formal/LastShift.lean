import SmallStep

/-! The last positive mixed digit in F16. -/
namespace Laver.Dynamics.Diagonal
open Words Gamma11

theorem last_shift {t y : Nat} (room : 257 ≤ t) (pos : 1 ≤ y) (top : y ≤ 65534)
    (guard : ∀ u, 1 ≤ u → u ≤ 65534 → table t (2^240*u+2^240-1) (2^16) = 0)
    (period : table t (2^240-1) (2^32) = 0)
    (small : table 32 y (2^15) = 0 ∨ SmallStep y) :
    table t (2^240*y) (2^255) = 0 ∨ Strict t 256 (2^240*y) := by
  have dy : IsDyadic 16 := ⟨4,rfl⟩
  have mult : 16 ∣ 240 := by decide
  have span : 240+16 ≤ t := by omega
  have fill := low_fill_at (H := 0) dy mult span (Nat.dvd_zero _)
    (by rw [Nat.zero_add]; exact Nat.pow_le_pow_right (by decide) span)
  simp only [Nat.zero_add] at fill
  specialize fill guard
  have rank := (zero_iff ..).mp period
  have point (u : Nat) (p : 1 ≤ u) (h : u ≤ 65534) :
      comp t (2^240-1) u = 2^240*u+2^240-1 := by
    simpa only [Nat.zero_add] using old_comp (H := 0) (l := 240) (w := 16) (t := t)
      (fun i pi hi ↦ by simpa only [Nat.zero_add] using fill i pi (by omega)) p h
  have product (i : Nat) :
      table t (2^240*y) (2^240*i) = table t (2^240-1) (table t y i) := by
    rw [insertion_endpoint dy mult (by omega) (Nat.dvd_mul_right _ _) (guard y pos top),
      ← point y pos top,comp_table]
  rcases small with slack | trans
  · left
    rw [show 255 = 240+15 by rfl,Nat.pow_add,product]
    exact (forget rank (b := 0) (by rw [project (by omega),slack,Nat.zero_mod])).trans
      (table_col_zero ..)
  obtain ⟨b,β,z,bp,bt,beta,inc,zt,bhit,yhit,entry⟩ := trans
  have action (u : Nat) (p : 1 ≤ u) (h : u ≤ 65534) :
      act t (2^240*u) (240+β) = act t (2^240-1) (act t u β) := by
    rw [insertion_action dy mult (by omega) (Nat.dvd_mul_right _ _) (guard u p h),
      ← point u p h,act_comp]
  have hit : act t (2^240-1) 16 = 256 := by
    have last := fill (2^16-1) (by decide) (by decide)
    rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add] at last
    rw [act,← Nat.sub_add_cancel (show 1 ≤ 2^16 by decide),table_step,last,
      Nat.sub_add_cancel (Nat.two_pow_pos 240),act_spec,v_pow (by omega),
      run_action (by decide) span]
  have bound (u : Nat) (h : u ≤ 65534) : 2^240*u < 2^256-2 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h) (by decide)
  right
  refine ⟨2^240*b,240+β,2^240*z,Nat.mul_pos (Nat.two_pow_pos _) bp,
    Nat.le_of_lt (bound b bt),by omega,Nat.mul_lt_mul_of_pos_left inc (Nat.two_pow_pos _),
    bound z zt,?_,?_,?_⟩
  · rw [action b bp bt,persist (by decide) (by omega) bhit,hit]
  · rw [action y pos top,← hit]
    exact act_mono (Nat.le_trans yhit (extend (by omega) y β))
  · rw [product,forget rank (b := z) (by
      rw [project (by omega),← entry,project (by decide)]),fill z (by omega) (by omega)]

end Laver.Dynamics.Diagonal
