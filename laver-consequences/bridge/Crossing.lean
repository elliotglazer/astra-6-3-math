import Wrapper

/-! Locating a crossing by tableau induction, then naming a term at the crossing. -/
namespace Consequences.Crossing
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx keepArg wk lift plug)
open Transfer TraceFormula

def edge (p : Trial) : Matrix :=
  (p.up n).conj ((zeroF (.s .z)).neg.imp
    ((succF .z (.s .z)).conj (p.ren (keepArg n n)).neg))

def locate (p : Trial) := Form.all n (.ex n (.ex n (edge p)))

theorem bounded {p : Trial} (b : Bounded p) : Bounded (edge p) :=
  .conj (b.ren _) (.imp (.neg (.ar _)) (.conj (.ar _) (.neg (b.ren _))))

theorem edge_size (p) : nodes (edge p) = 2*nodes p + 14 := by
  simp only [edge,Form.up,Form.imp,zeroF,succF,nodes,atom,terms,nodes_ren]
  omega

private theorem comp {g d : Ctx} (p : Trial) (r : FiniteTypes.Ren [n,n] g)
    (s : FiniteTypes.Ren g d) :
    (p.ren r).ren s = p.ren (fun v ↦ s (r v)) :=
  Form.comp _ _ _ _ (by intros; rfl)

private theorem same {g : Ctx} (p : Trial) (r s : FiniteTypes.Ren [n,n] g)
    (a : r .z = s .z) (b : r (.s .z) = s (.s .z)) : p.ren r = p.ren s := by
  have e : @r = @s := by
    funext i v
    match v with
    | .z => exact a
    | .s .z => exact b
  rw [e]

local macro "findTrial" : tactic => `(tactic|
  repeat' first
    | exact List.mem_cons_self
    | refine List.mem_cons.mpr (.inl (same _ _ _ rfl rfl))
    | refine List.mem_cons.mpr (.inl (congrArg Form.neg (same _ _ _ rfl rfl)))
    | apply List.mem_cons_of_mem)

set_option maxHeartbeats 4000000 in
theorem cross (p : Trial) :
    ∃ k, Frame [simple p,(locate p).neg] k ∧ k = 381*nodes p + 2744 := by
  apply Exists.intro
  apply And.intro
  · unfold simple locate
    apply Frame.dn (a := .ex n (.neg (.ex n (.ex n (edge p))))) (by simp [Form.all])
    apply Frame.fresh List.mem_cons_self
    apply Frame.specialize (a := .ex n p) (by simp [more])
    apply Frame.fresh List.mem_cons_self
    apply Frame.cut p.neg
    · exact .clash p (by simp) List.mem_cons_self
    apply Frame.induction (p.neg.ren (keepArg n n)) .z (by rw [Form.pop]; simp)
    · apply Frame.dn (a := p.ren (keepArg n n)) (by simp [Form.ren])
      apply Frame.deny (a := (Form.ex n (edge p)).ren (keepArg n n))
        (by simp [more,Form.up,Form.ren,FiniteTypes.keepArg])
      apply Frame.useAt .z List.mem_cons_self
      simp only [Form.atV,edge,Form.imp,Form.up,Form.ren,comp,zeroF,succF,Test.ren,Tm.ren]
      apply Frame.branch List.mem_cons_self
      · refine .clash _ ?_ List.mem_cons_self
        findTrial
      apply Frame.dn List.mem_cons_self
      apply Frame.pair List.mem_cons_self
      exact .clash (zeroF .z) (by simp [zeroF]) List.mem_cons_self
    apply Frame.dn (a := (p.ren (keepArg n n)).ren (keepArg n n)) (by simp [Form.ren])
    apply Frame.deny (a := ((Form.ex n (edge p)).ren (keepArg n n)).ren (keepArg n n))
      (by simp [more,Form.up,Form.ren,FiniteTypes.keepArg])
    apply Frame.useAt (.s .z) List.mem_cons_self
    simp only [Form.atV,edge,Form.imp,Form.up,Form.ren,comp,zeroF,succF,Test.ren,Tm.ren]
    apply Frame.branch List.mem_cons_self
    · refine .clash _ ?_ List.mem_cons_self
      findTrial
    apply Frame.dn List.mem_cons_self
    apply Frame.pair List.mem_cons_self
    apply Frame.branch (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact .clash (succF (.s .z) .z) (by simp [succF]) List.mem_cons_self
    refine .clash _ ?_ List.mem_cons_self
    findTrial
  simp only [weight,more,List.map_cons,List.map_nil,Form.up,nodes,nodes_ren,
    Form.all,edge_size,zeroF,succF,atom,terms]
  omega

def marked (p : Trial) (t : Tm [n,n,n]) : Form [n,n,n,n] :=
  ((edge p).up n).conj (value t)

def demand (p : Trial) (t : Tm [n,n,n]) :=
  Form.all n (.ex n (.ex n (.ex n (marked p t))))

theorem marked_bounded {p : Trial} (b : Bounded p) (t) : Bounded (marked p t) :=
  .conj ((bounded b).ren _) (.ar _)

theorem name (p : Trial) (t) :
    ∃ k, Frame [locate p,(demand p t).neg] k ∧ k = 196*nodes p + 57*terms t + 2039 := by
  apply Exists.intro
  apply And.intro
  · unfold locate demand
    apply Frame.dn (a := .ex n (.neg (.ex n (.ex n (.ex n (marked p t)))))) (by simp [Form.all])
    apply Frame.fresh List.mem_cons_self
    apply Frame.specialize (a := .ex n (.ex n (edge p))) (by simp [more])
    apply Frame.fresh List.mem_cons_self
    apply Frame.deny (a := .ex n (.ex n (marked p t))) (by simp [more])
    apply Frame.fresh (List.mem_cons_of_mem _ List.mem_cons_self)
    apply Frame.deny (a := .ex n (marked p t)) (by simp [more])
    apply Frame.eval t
    apply Frame.deny (a := marked p t) (by simp [more])
    apply Frame.branch (a := (edge p).up n) (b := value t) List.mem_cons_self
    · exact .clash ((edge p).up n) (by simp [more]) List.mem_cons_self
    exact .clash (value t) (by simp) List.mem_cons_self
  simp only [weight,more,List.map_cons,List.map_nil,Form.up,nodes,nodes_ren,
    Form.all,edge_size,marked,value,atom,terms,terms_ren]
  omega

/-- Cut a proved lemma into a one-premise derivation. Count the cut, its
explicit argument and the thinning of the old proof on the other branch. -/
def fee (a b : Form []) (k : Nat) :=
  weight [b.neg] + nodes a + k + weight [a.neg,b.neg]

theorem splice {a b : Form []} {k} (f : Frame [a,b.neg] k) (h : Proves a) : Proves b := by
  apply Refute.cut a
  · exact f.refute
  exact Refute.thin (Δ := [a.neg]) (fun u hu ↦ by simp at hu; simp [hu]) h

def Paid (p : Trial) (t : Tm [n,n,n]) (cost : Nat) :=
  Bounded (marked p t) ∧
  ∃ i j, Frame [simple p,(locate p).neg] i ∧ Frame [locate p,(demand p t).neg] j ∧
    fee (simple p) (locate p) i + fee (locate p) (demand p t) j = cost ∧
    (Proves (simple p) → Proves (demand p t))

theorem paid {p : Trial} (b : Bounded p) (t) :
    Paid p t (591*nodes p + 59*terms t + 4937) := by
  obtain ⟨i,f,e⟩ := cross p
  obtain ⟨j,g,d⟩ := name p t
  refine ⟨marked_bounded b t,i,j,f,g,?_,fun h ↦ splice g (splice f h)⟩
  simp only [fee,weight,nodes,simple_size,locate,demand,Form.all,marked,Form.up,nodes_ren,
    edge_size,value,atom,terms,terms_ren]
  omega

#print axioms cross
#print axioms name
#print axioms paid

end Consequences.Crossing
