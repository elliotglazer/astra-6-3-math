import TheoremB.Layout
import TheoremB.Recurrence
import TheoremB.Start
import Q5Bounds.Q5.Lower.Numerical

/-! Theorem B, including the direct numerical comparison. No reflection theorem is used. -/

namespace TheoremB
open Q5Bounds FiniteTable Q5 Q5.Lower Q5.Lower.Hierarchy TheoremD.Comparison

def G := A (A Nat.succ)
theorem G_good : Good G := start_good.lift A A_ok

theorem envelope : Below T (full 200 id T) G := by
  intro x y ty xy
  have hy := T_large.trans ty
  have h : Below 120 id (A Nat.succ) := fun _ _ _ ab ↦ ab.trans (start_good.grows _)
  exact (full_bound 200 h start_good (by omega) ty xy).trans
    (op_le (by omega : 3*200 ≤ y+1) _ start_good.1 y trivial)

theorem M_upper : Mstar < A G 120 := by
  have ht : 120 ≤ T := (by decide : 120 ≤ 600).trans T_large
  have lt : T ≤ G 120 := (F_T.trans (start le_rfl)).trans (A_ok.2.1 _ start_good.1 (120 : Nat) trivial)
  have hi : H ≤ G^[2] T := belowIter G_good envelope le_rfl le_rfl 2
  have mono : G^[2] T ≤ G^[2] (G 120) :=
    (iter_ok (dom 0) G_good.1 2).2.2 _ _ trivial trivial lt
  have large : 120 ≤ G^[2] (G 120) := ht.trans ((G_good.iter _ _).trans mono)
  have aux (f : Fn) (hg : Good f) (n : Nat) (hn : 120 ≤ n) (m : Nat) (hm : m ≤ f^[2] (f n)) :
      E m < f^[5] n := by
    have bound : E m ≤ f^[4] n := (E_mono hm).trans (hg.2 _ (hn.trans (hg.iter 3 n)))
    exact bound.trans_lt ((E_gt _).trans_le (hg.2 _ (hn.trans (hg.iter 4 n))))
  exact (aux G G_good 120 le_rfl H (hi.trans mono)).trans_le
    (op_base (k := 121) G_good.1 (by decide : 5 ≤ 120+1))

theorem level_three (x : Nat) (hx : 2 ≤ x) : A G x ≤ level 3 x := by
  have b := (step_ok 2).1 _ (step_ok 1)
  have h₁ := iter_le (dom 1) A_ok A_ok ((dom 2).refl A_ok)
    (by omega : 3 ≤ x+1) _ succ_ok x trivial
  have h₂ := iter_le (dom 2) b b ((dom 3).refl b)
    (by omega : 2 ≤ x+1) _ (step_ok 0) _ succ_ok x trivial
  have h₃ := iter_le (dom 3) (step_ok 2) (step_ok 2) ((dom 4).refl (step_ok 2))
    (by omega : 2 ≤ x+1) _ (step_ok 1) _ (step_ok 0) _ succ_ok x trivial
  have mid := (step_ok 2).2.1 _ (step_ok 1) A A_ok _ succ_ok x trivial
  exact Nat.le_trans h₁ (Nat.le_trans mid (Nat.le_trans h₂ h₃))

theorem numerical : Mstar < fastEpsilon 120 := by
  rw [← level_eq]
  exact M_upper.trans_le ((level_three 120 (by decide)).trans (level_le _ (by decide)))

theorem crossing (h : ∃ d, 32 ≤ period d 1) : fastEpsilon 120 < q5 h - 1 := by
  have hm := firstTable h
  obtain ⟨x,g,hx,small⟩ := before_six hm
  have live : theta tables (q5 h) 6 < q5 h :=
    (fanSeed tables _ hm).points.below (i := 6) (by decide)
  have a := (epsilon_le_limit.trans_lt small).trans
    (g.strict (by decide : 493 < 65535) le_rfl)
  exact a.trans_le (Nat.le_sub_one_of_lt (hx.trans live))

theorem theoremB_two (h : ∃ d, 32 ≤ period d 1) : Mstar < q5 h - 1 :=
  numerical.trans (crossing h)

/-- Theorem B(1), with the exact numerical interval of §5.3. -/
theorem theoremB_one {b R : ℕ} (hb : 1 ≤ b) (hb' : b ≤ tower 249)
    (hr : 2 ≤ R) (hr' : R ≤ tower 249) (χ : ℕ → Bool) : Pair.Solution χ b R Mstar :=
  theoremB_one_of_descent Polys.descent
    (Polys.initial ((by decide : 1 ≤ 600).trans T_large)) (Polys.layout hb hb' hr hr') hb hr χ

/-- The coloring consequence at the first table whose period reaches 32. -/
theorem theoremB_at_crossing (h : ∃ d, 32 ≤ period d 1) {b R : ℕ}
    (hb : 1 ≤ b) (hb' : b ≤ tower 249) (hr : 2 ≤ R) (hr' : R ≤ tower 249)
    (χ : ℕ → Bool) : Pair.Solution χ b R (q5 h - 2) := by
  have le : Mstar ≤ q5 h - 2 := by
    have aux {a b : ℕ} (lt : a < b-1) : a ≤ b-2 := by omega
    exact aux (theoremB_two h)
  obtain ⟨x,y,dx,dy,hx,hy,lx,ly,ls,lp,col⟩ := theoremB_one hb hb' hr hr' χ
  exact ⟨x,y,dx,dy,hx,hy,lx.trans le,ly.trans le,ls.trans le,lp.trans le,col⟩

/-- The example on the first page. All four color queries are inside the interval. -/
theorem theoremB_32 (h : ∃ d, 32 ≤ period d 1) (χ : ℕ → Bool) :
    ∃ x y : ℕ, 32 ∣ x ∧ 32 ∣ y ∧ 32 < x ∧ 64*x < y ∧
      x ≤ q5 h - 2 ∧ y ≤ q5 h - 2 ∧ x+y ≤ q5 h - 2 ∧ x*y ≤ q5 h - 2 ∧
      χ y = χ x ∧ χ (x+y) = χ x ∧ χ (x*y) = χ x := by
  have le : 32 ≤ tower 249 := (by decide : 32 ≤ tower 4).trans (tower_mono (by decide))
  exact theoremB_at_crossing h (by decide) le (by decide) le χ

end TheoremB
