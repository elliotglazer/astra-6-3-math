import IteratePath

namespace Consequences.Route
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug)
open TraceFormula Bar Transfer
variable {g : Ctx}

set_option maxHeartbeats 2000000 in
/-- Under the failure of the root and fork alternatives, every time has
a reachable node outside F. -/
theorem induction (F : SetVar g) (i : VN g) :
    ∃ k, Frame [(outside F i).neg,(atRoot F).neg,(fork F).neg] k ∧ k = 65661 := by
  apply Exists.intro
  apply And.intro
  · apply Frame.induction (outside (.s F) .z) i
      (by rw [Form.atV,ren_outside]; exact List.mem_cons_self)
    · routeVars
      exact .thin (by simp) (fixed (start (.s F) .z))
    routeVars
    exact .thin (by simp [FiniteTypes.keepArg,lift,wk]) (fixed (next (.s (.s F)) (.s .z) .z))
  routeTotal


set_option maxHeartbeats 2000000 in
theorem transfer (D : Matrix) :
    ∃ k, Frame [paths D,(bar D).neg] k ∧ k = 304*nodes D + 97232 := by
  apply Exists.intro
  apply And.intro
  · unfold bar paths
    apply Frame.dn (a := .ex n (.neg (.all (pwr n) (conclusion D)))) (by simp [Form.all])
    apply Frame.fresh List.mem_cons_self
    apply Frame.specialize (a := Form.all (pwr n) (hits D (.s .z) .z)) (by simp [more])
    apply Frame.dn (a := .ex (pwr n) (conclusion D).neg)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    apply Frame.freshSet List.mem_cons_self
    apply specializeSet (a := hits D (.s .z) .z) (by simp [more])
    apply Frame.fresh List.mem_cons_self
    apply Frame.dn (a := ((atRoot (.s .z)).neg.conj
      (eitherF (leaf D (.s (.s .z)) (.s .z)) (fork (.s .z))).neg))
      (by simp [more,conclusion,eitherF,Form.up,Form.ren,ren_atRoot,ren_fork,ren_leaf,wk])
    apply Frame.pair List.mem_cons_self
    apply Frame.dn (List.mem_cons_of_mem _ List.mem_cons_self)
    apply Frame.pair List.mem_cons_self
    apply Frame.cut (outside (.s .z) .z)
    · apply Frame.fresh List.mem_cons_self
      apply Frame.pair List.mem_cons_self
      routeVars
      apply Frame.useAt (a := (reach (.s (.s (.s .z))) (.s (.s .z)) .z).conj
        (test D (.s (.s (.s (.s .z)))) .z .z).neg) .z
        (by simp [hitAt,Form.ren,ren_test,ren_reach,lift,wk])
      routeVars
      apply Frame.branch List.mem_cons_self
      · routeClash
      apply Frame.dn List.mem_cons_self
      apply Frame.useAt (a := (test D (.s (.s (.s (.s .z)))) .z .z).conj
        (Form.mem (.s (.s (.s .z))) .z).neg) .z (by simp [leaf])
      routeVars
      apply Frame.branch List.mem_cons_self <;> routeClash
    exact .thin (by simp) (fixed (induction (.s .z) .z))
  routeTotal
  omega

def charge (D : Matrix) (k : Nat) :=
  weight [(bar D).neg] + nodes (paths D) + k + weight [(paths D).neg,(bar D).neg]

theorem reduce (D : Matrix) :
    ∃ k, Frame [paths D,(bar D).neg] k ∧ charge D k = 308*nodes D + 97656 ∧
      (Proves (paths D) → Proves (bar D)) := by
  obtain ⟨k,f,e⟩ := transfer D
  refine ⟨k,f,?_,fun h ↦ ?_⟩
  · rw [e]
    unfold charge
    routeTotal
    omega
  apply Refute.cut (paths D)
  · exact f.refute
  exact Refute.thin (Δ := [(paths D).neg]) (by simp) h

#print axioms induction
#print axioms transfer
#print axioms reduce

end Consequences.Route
