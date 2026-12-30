import SelectPath

namespace Consequences.Route
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug)
open TraceFormula Bar Transfer
variable {g u : Ctx}

theorem ren_side (F l b) (ρ : Ren g u) :
    (side F l b).ren ρ = side (ρ F) (ρ l) b := by cases b <;> rfl

theorem advance (F : SetVar g) (i j p l r : VN g) (b : Bool) :
    ∃ k, Frame [(reach F j (lower l r b)).neg,reach F i p,succF i j,split p l r,
      side F l b] k ∧ k = (if b then 20175 else 20204) := by
  apply Exists.intro
  apply And.intro
  · apply Frame.dn List.mem_cons_self
    apply Frame.freshSet List.mem_cons_self
    unfold counter
    apply Frame.pair List.mem_cons_self
    apply Frame.pair (List.mem_cons_of_mem _ List.mem_cons_self)
    routeVars
    simp only [ren_side,wk]
    exact .thin (by cases b <;> simp [lower])
      (fixed (forced (.s F) .z (.s i) (.s j) (.s p) (.s l) (.s r) b))
  cases b <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] <;> routeTotal

theorem both (F : SetVar g) (p l r : VN g) :
    ∃ k, Frame [(fork F).neg,split p l r,(Form.mem F p).neg,Form.mem F l,Form.mem F r] k ∧
      k = 1394 := by
  apply Exists.intro
  apply And.intro
  · unfold fork
    apply Frame.useAt p List.mem_cons_self
    routeVars
    apply Frame.useAt l List.mem_cons_self
    routeVars
    apply Frame.useAt r List.mem_cons_self
    routeVars
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.branch List.mem_cons_self <;> routeClash
  routeTotal <;> rfl

set_option maxHeartbeats 2000000 in
theorem choose (F : SetVar g) (i j p l r : VN g) :
    ∃ k, Frame [(outside F j).neg,reach F i p,(Form.mem F p).neg,succF i j,split p l r,
      (fork F).neg] k ∧ k = 47044 := by
  apply Exists.intro
  apply And.intro
  · unfold outside
    apply Frame.cut (Form.mem F l)
    · apply Frame.useAt r (List.mem_cons_of_mem _ List.mem_cons_self)
      routeVars
      apply Frame.branch List.mem_cons_self
      · exact .thin (by simp [side,lower]) (fixed (advance F i j p l r true))
      apply Frame.dn List.mem_cons_self
      exact .thin (by simp) (fixed (both F p l r))
    apply Frame.useAt l (List.mem_cons_of_mem _ List.mem_cons_self)
    routeVars
    apply Frame.branch List.mem_cons_self
    · exact .thin (by simp [side,lower]) (fixed (advance F i j p l r false))
    apply Frame.dn List.mem_cons_self
    exact .clash (Form.mem F l) List.mem_cons_self (by simp)
  routeTotal <;> rfl

set_option maxHeartbeats 2000000 in
/-- The only candidate excluded by the selector is a left child in F.
If so, the right child is available by closure under forks. -/
theorem next (F : SetVar g) (i j : VN g) :
    ∃ k, Frame [succF i j,outside F i,(outside F j).neg,(fork F).neg] k ∧ k = 52327 := by
  apply Exists.intro
  apply And.intro
  · apply Frame.fresh (List.mem_cons_of_mem _ List.mem_cons_self)
    apply Frame.pair List.mem_cons_self
    apply Frame.eval (.bin .mul LT.two (.v .z))
    apply Frame.eval (.succ (.v .z))
    routeVars
    apply Frame.cut (split (.s (.s .z)) (.s .z) .z)
    · exact .thin (by simp) (fixed (choose (.s (.s (.s F))) (.s (.s (.s i)))
        (.s (.s (.s j))) (.s (.s .z)) (.s .z) .z))
    apply Frame.branch List.mem_cons_self
    · exact .clash _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) List.mem_cons_self
    exact .clash _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)) List.mem_cons_self
  routeTotal <;> rfl

end Consequences.Route
