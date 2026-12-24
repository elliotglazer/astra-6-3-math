import Bar

namespace Consequences.Bar
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug keepArg)
open TraceFormula Transfer
variable {g : Ctx} {Γ : Hyps g} {k : Nat}

theorem fixed (h : ∃ i, Frame Γ i ∧ i = k) : Frame Γ k := by
  obtain ⟨_,u,rfl⟩ := h
  exact u

theorem ren_split (p l r) (ρ : Ren g (n::g)) :
    (split p l r).ren ρ = split (ρ p) (ρ l) (ρ r) := by rfl

local macro "moveCtx" : tactic => `(tactic|
  simp only [more,List.map_cons,List.map_nil,Form.up,ren_defn,base_ren,branch_ren,
    none_ren,ren_test,ren_split,Form.ren,wk])

local macro "cost" : tactic => `(tactic|
  simp only [weight,mapped,more_weight,Form.up,Form.atV,nodes,nodes_ren,Form.all,Form.iffF,
    Form.imp,finite,test,hit,eitherF,root,split,link,merge,atom,terms,succF,LT.two,LT.one,
    defn,fork,branchLaw,baseLaw,atRoot,leaf,none,conclusion,bar,first,join,simple,setDef])

set_option maxHeartbeats 4000000 in
theorem fork_case (D) (x : VN g) (S) :
    ∃ k, Frame [fork S,defn D x S,branchLaw D x] k ∧ k = 1252*nodes D + 18165 := by
  apply Exists.intro
  apply And.intro
  · unfold fork
    apply Frame.fresh List.mem_cons_self
    apply Frame.fresh List.mem_cons_self
    apply Frame.fresh List.mem_cons_self
    apply Frame.pair List.mem_cons_self
    apply Frame.pair (List.mem_cons_of_mem _ List.mem_cons_self)
    apply Frame.pair (List.mem_cons_of_mem _ List.mem_cons_self)
    moveCtx
    apply read D (.s (.s (.s x))) (.s .z) (.s (.s (.s S))) (by simp) (by simp)
    moveCtx
    apply read D (.s (.s (.s (.s x)))) (.s .z) (.s (.s (.s (.s S)))) (by simp) (by simp)
    moveCtx
    exact fixed (conflict D (.s (.s (.s (.s (.s x))))) (.s (.s (.s (.s .z))))
      (.s (.s (.s .z))) (.s (.s .z)) (.s .z) .z (.s (.s (.s (.s (.s S)))))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  cost
  omega

def openSet (P : Trial) (D : Matrix) : Hyps [pwr n,n] := [conclusion D,defn D (.s .z) .z,
  none P (.s .z),baseLaw P D (.s .z),branchLaw D (.s .z)]

set_option maxHeartbeats 4000000 in
theorem cases_closed (P D) : ∃ k, Frame (openSet P D) k ∧
    k = 1768*nodes D + 118*nodes P + 26756 := by
  apply Exists.intro
  apply And.intro
  · unfold openSet conclusion
    apply casesF List.mem_cons_self
    · exact fixed (root_case P D (.s .z) .z (by simp) (by simp) (by simp) (by simp))
    apply casesF List.mem_cons_self
    · exact fixed (leaf_case D (.s .z) .z (by simp) (by simp))
    exact .thin (by simp) (fixed (fork_case D (.s .z) .z))
  cost
  omega

def premises (P D) := [bar D,first P D,join D,(simple P).neg]

theorem identify (D) :
    setDef (finite D (.s .z) (.z : VN [n,n])) = defn D (.s .z) .z := by
  simp only [setDef,finite,defn,Form.ren,ren_test]
  rfl

theorem pair_id (P : Trial) : hit P (.s .z) (.z : VN [n,n]) = P := by
  apply Form.ident
  intro i v
  match v with
  | .z | .s .z => rfl

theorem specializeSet {a : Form (pwr n::g)} {Δ : Hyps (pwr n::g)}
    (i : (Form.all (pwr n) a).up (pwr n) ∈ Δ) (h : Frame (a::a.neg.neg::Δ) k) :
    Frame Δ (weight Δ + (weight (a.neg.neg::Δ) + k)) := by
  apply Frame.useSet (a := a.neg.ren (lift (pwr n) (wk (pwr n)))) .z i
  rw [show (a.neg.ren (lift (pwr n) (wk (pwr n)))).atV .z = a.neg from Form.pop _]
  exact .dn List.mem_cons_self h

set_option maxHeartbeats 4000000 in
theorem compact (P D) : ∃ k, Frame (premises P D) k ∧ k = 1928*nodes D + 180*nodes P + 29821 := by
  apply Exists.intro
  apply And.intro
  · unfold premises simple
    apply Frame.dn (a := .ex n (.neg (.ex n P))) (by simp [Form.all])
    apply Frame.fresh List.mem_cons_self
    apply Frame.specialize (a := baseLaw P D .z) (by simp [more,baseLaw,first])
    apply Frame.specialize (a := branchLaw D .z) (by simp [more,branchLaw,join])
    apply Frame.specialize (a := .all (pwr n) (conclusion D)) (by simp [more,bar])
    apply Frame.collect (finite D (.s .z) .z)
    apply specializeSet (a := conclusion D) (by simp [more])
    rw [identify]
    exact .thin (by
      simp only [openSet,more,List.map_cons,List.map_nil,Form.up,branch_ren,base_ren,
        wk,none]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      intro a ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> try simp
      rw [← pair_id P]
      simp only [Form.ren,ren_hit]
      simp [lift,wk,pair_id]) (fixed (cases_closed P D))
  cost
  omega

def costOf (P D) (k : Nat) :=
  let Γ := [first P D,join D,(simple P).neg]
  weight Γ + nodes (bar D) + k + weight ((bar D).neg::Γ)

theorem assemble {P D k} (f : Frame (premises P D) k) (h : Proves (bar D)) :
    Refute [first P D,join D,(simple P).neg] := by
  apply Refute.cut (bar D)
  · exact f.refute
  exact Refute.thin (Δ := [(bar D).neg]) (fun a ha ↦ by simp at ha; simp [ha]) h

theorem total_cost (P D) : ∃ k, Frame (premises P D) k ∧
    costOf P D k = 1940*nodes D + 184*nodes P + 30071 := by
  obtain ⟨k,f,e⟩ := compact P D
  refine ⟨k,f,?_⟩
  rw [e]
  unfold costOf
  cost
  omega

#print axioms compact
#print axioms assemble
#print axioms total_cost

end Consequences.Bar
