import Route

namespace Consequences.Route
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug)
open TraceFormula Bar Transfer
variable {g : Ctx}

set_option maxHeartbeats 3000000 in
theorem start (F : SetVar g) (i : VN g) :
    ∃ k, Frame [zeroF i,(outside F i).neg,(atRoot F).neg] k ∧ k = 12174 := by
  apply Exists.intro
  apply And.intro
  · apply Frame.eval LT.one
    change Frame [root .z,zeroF (.s i),(outside (.s F) (.s i)).neg,
      (atRoot (.s F)).neg] _
    unfold outside
    apply Frame.useAt .z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    routeVars
    apply Frame.branch List.mem_cons_self
    · unfold reach
      apply Frame.dn List.mem_cons_self
      apply Frame.freshSet List.mem_cons_self
      unfold counter
      apply Frame.pair List.mem_cons_self
      apply Frame.pair (List.mem_cons_of_mem _ List.mem_cons_self)
      routeVars
      unfold missing
      apply Frame.useAt (.s (.s i))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      routeVars
      apply Frame.useAt (.s .z) List.mem_cons_self
      routeVars
      apply Frame.branch List.mem_cons_self
      · routeClash
      apply Frame.branch List.mem_cons_self
      · routeClash
      routeClash
    apply Frame.dn List.mem_cons_self
    apply Frame.useAt (a := (root .z).conj (.mem (.s (.s F)) .z)) .z (by simp [atRoot])
    routeVars
    apply Frame.branch List.mem_cons_self <;> routeClash
  routeTotal

def side (F : SetVar g) (l : VN g) (b : Bool) :=
  if b then Form.mem F l else (Form.mem F l).neg

def lower (l r : VN g) (b : Bool) := if b then r else l

theorem decideSide (F Z : SetVar g) (j l r : VN g) (b : Bool) :
    ∃ k, Frame [((Form.mem F l).neg.conj (state Z j l).neg).neg,
      ((Form.mem F l).conj (state Z j r).neg).neg,side F l b,
      (state Z j (lower l r b)).neg] k ∧ k = (if b then 240 else 244) := by
  cases b
  · refine ⟨_,.branch List.mem_cons_self (.clash _ (by simp [side]) List.mem_cons_self)
      (.clash _ (by simp [lower]) List.mem_cons_self),?_⟩
    rfl
  refine ⟨_,.branch (List.mem_cons_of_mem _ List.mem_cons_self)
    (.clash _ (by simp [side]) List.mem_cons_self)
    (.clash _ (by simp [lower]) List.mem_cons_self),?_⟩
  rfl

set_option maxHeartbeats 800000 in
theorem forced (F Z : SetVar g) (i j p l r : VN g) (b : Bool) :
    ∃ k, Frame [(missing Z).neg,(broken F Z).neg,reach F i p,succF i j,split p l r,
      side F l b,(state Z j (lower l r b)).neg] k ∧
      k = (if b then 17311 else 17335) := by
  apply Exists.intro
  apply And.intro
  · apply Frame.useSet Z (a := counter (.s F) .z (.s i) (.s p)) (by simp [reach])
    routeVars
    unfold counter
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.dn List.mem_cons_self
    apply Frame.useAt i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
    routeVars
    apply Frame.useAt j List.mem_cons_self
    routeVars
    apply Frame.useAt p List.mem_cons_self
    routeVars
    apply Frame.useAt l List.mem_cons_self
    routeVars
    apply Frame.useAt r List.mem_cons_self
    routeVars
    unfold fail
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.branch List.mem_cons_self
    · routeClash
    apply Frame.branch List.mem_cons_self
    · routeClash
    unfold eitherF
    apply Frame.dn List.mem_cons_self
    apply Frame.pair List.mem_cons_self
    apply Frame.thin (Δ := [((Form.mem F l).neg.conj (state Z j l).neg).neg,
      ((Form.mem F l).conj (state Z j r).neg).neg,side F l b,(state Z j (lower l r b)).neg])
      (by simp)
    exact fixed (decideSide F Z j l r b)
  cases b <;> simp only [side,Bool.false_eq_true,ite_false,ite_true] <;> routeTotal

end Consequences.Route
