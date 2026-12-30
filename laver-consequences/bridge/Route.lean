import Compact

/-! Paths are specified by a set F of left children. Take the right child
exactly when the left one belongs to F. Reachability is impredicative. -/
namespace Consequences.Route
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren wk lift plug)
open TraceFormula Bar Transfer

abbrev SetVar (g : Ctx) := V g (pwr n)
variable {g u : Ctx}

def code (i p : VN g) : Tm g :=
  .bin .add (.bin .pow (.bin .add (.v i) (.v p)) LT.two) (.v i)

def state (Z : SetVar g) (i p : VN g) : Form g :=
  .ex n (.conj (value (code i p)) (.mem (.s Z) .z))

def missing (Z : SetVar g) : Form g :=
  .ex n (.ex n (.conj (zeroF (.s .z)) (.conj (root .z)
    (state (.s (.s Z)) (.s .z) .z).neg)))

/-- A successor step not respected by Z. -/
def fail (F Z : SetVar g) (i j p l r : VN g) :=
  (succF i j).conj ((split p l r).conj ((state Z i p).conj
    (eitherF ((Form.mem F l).neg.conj (state Z j l).neg)
      ((Form.mem F l).conj (state Z j r).neg))))

def broken (F Z : SetVar g) : Form g :=
  .ex n (.ex n (.ex n (.ex n (.ex n
    (fail (.s (.s (.s (.s (.s F))))) (.s (.s (.s (.s (.s Z)))))
      (.s (.s (.s (.s .z)))) (.s (.s (.s .z))) (.s (.s .z)) (.s .z) .z)))))

def counter (F Z : SetVar g) (i p : VN g) :=
  (missing Z).neg.conj ((broken F Z).neg.conj (state Z i p).neg)

def reach (F : SetVar g) (i p : VN g) : Form g :=
  .neg (.ex (pwr n) (counter (.s F) .z (.s i) (.s p)))

def outside (F : SetVar g) (i : VN g) : Form g :=
  .ex n ((reach (.s F) (.s i) .z).conj (Form.mem (.s F) .z).neg)

def hitAt (D : Matrix) (x : VN g) (F : SetVar g) (k : VN g) : Form g :=
  .neg (.ex n ((reach (.s F) (.s k) .z).conj (test D (.s x) .z .z).neg))

def hits (D : Matrix) (x : VN g) (F : SetVar g) : Form g :=
  .ex n (hitAt D (.s x) (.s F) .z)

/-- For each selector there is a time when every node reachable
at that time passes the test. The time can depend on the selector. -/
def paths (D : Matrix) : Form [] :=
  .all n (.all (pwr n) (hits D (.s .z) .z))

theorem ren_state (Z i p) (ρ : Ren g u) :
    (state Z i p).ren ρ = state (ρ Z) (ρ i) (ρ p) := by rfl
theorem ren_counter (F Z i p) (ρ : Ren g u) :
    (counter F Z i p).ren ρ = counter (ρ F) (ρ Z) (ρ i) (ρ p) := by rfl
theorem ren_reach (F i p) (ρ : Ren g u) :
    (reach F i p).ren ρ = reach (ρ F) (ρ i) (ρ p) := by rfl
theorem ren_outside (F i) (ρ : Ren g u) :
    (outside F i).ren ρ = outside (ρ F) (ρ i) := by rfl
theorem ren_broken (F Z) (ρ : Ren g u) :
    (broken F Z).ren ρ = broken (ρ F) (ρ Z) := by rfl
theorem ren_fork (F) (ρ : Ren g u) : (fork F).ren ρ = fork (ρ F) := by rfl
theorem ren_atRoot (F) (ρ : Ren g u) : (atRoot F).ren ρ = atRoot (ρ F) := by rfl
theorem ren_leaf (D x F) (ρ : Ren g u) :
    (leaf D x F).ren ρ = leaf D (ρ x) (ρ F) := by
  simp only [leaf,Form.ren,ren_test]
  rfl

theorem ren_fail (F Z i j p l r) (ρ : Ren g u) :
    (fail F Z i j p l r).ren ρ =
      fail (ρ F) (ρ Z) (ρ i) (ρ j) (ρ p) (ρ l) (ρ r) := by rfl

theorem ren_succ (i j) (ρ : Ren g u) : (succF i j).ren ρ = succF (ρ i) (ρ j) := by rfl
theorem ren_zero (i) (ρ : Ren g u) : (zeroF i).ren ρ = zeroF (ρ i) := by rfl
theorem ren_root (i) (ρ : Ren g u) : (root i).ren ρ = root (ρ i) := by rfl
theorem ren_pair (p l r) (ρ : Ren g u) :
    (split p l r).ren ρ = split (ρ p) (ρ l) (ρ r) := by rfl

theorem reach_size (F : SetVar g) (i p) : nodes (reach F i p) = 138 := by rfl
theorem outside_size (F : SetVar g) (i) : nodes (outside F i) = 144 := by rfl
theorem paths_size (D) : nodes (paths D) = nodes D + 149 := by
  simp only [paths,hits,hitAt,Form.all,nodes,reach_size,test,nodes_ren]
  omega

scoped macro "routeVars" : tactic => `(tactic|
  simp only [Form.atV,Form.up,more,List.map_cons,List.map_nil,
    Form.ren,ren_test,ren_state,ren_counter,ren_reach,ren_outside,ren_broken,ren_fork,
    ren_atRoot,ren_leaf,ren_fail,ren_succ,ren_zero,ren_root,ren_pair,wk,lift,plug])

scoped macro "routeTotal" : tactic => `(tactic|
  simp only [weight,more,List.map_cons,List.map_nil,Form.up,Form.atV,nodes,nodes_ren,
    terms,terms_ren,atom,Form.all,Form.imp,value,zeroF,succF,LT.one,LT.two,
    atRoot,root,fork,leaf,split,eitherF,test,conclusion,bar,paths,hits,hitAt,
    state,code,Nat.reduceAdd,outside,reach,counter,broken,fail,missing])

scoped macro "routeClash" : tactic => `(tactic|
  (refine Frame.clash _ ?_ List.mem_cons_self; simp))

end Consequences.Route
