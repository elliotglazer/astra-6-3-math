import Compact
import ColorBar

/-! The two arithmetic side conditions of the binary bar deduction
for diagonal sums and products. -/
namespace Consequences.ColorBar
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx VN V Ren)
open ColorFormula TraceFormula Digits Transfer Bar

variable {g : Ctx}
private def v0 : Tm (n::g) := .v .z
private def v1 : Tm (n::n::g) := .v (.s .z)
private def v2 : Tm (n::n::n::g) := .v (.s (.s .z))
private def v3 : Tm (n::n::n::n::g) := .v (.s (.s (.s .z)))
private def v4 : Tm (n::n::n::n::n::g) := .v (.s (.s (.s (.s .z))))
private def v5 : Tm (n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s .z)))))

def skipNode : Ren [n,n,n] [n,n,n,n]
  | _,.z => .z
  | _,.s .z => .s .z
  | _,.s (.s .z) => .s (.s (.s .z))

def success : Matrix :=
  LT.someLt v2 (LT.someLt (roomT v2.succ v3)
    (.conj decreasing (.conj (table .add) (table .mul))))

def compatible : Form [n,n,n,n] :=
  LT.someLt v2.succ (
    .conj (.conj (.ar (.lt (.bin .pow LT.two v0) v3.succ))
      (.ar (.lt v3 (.bin .pow LT.two v0.succ))))
      (LT.allLt v0 (.imp (.ar (.lt (.bin .div v0 v5) v3.succ))
        ((Form.ar (.eq (digitT v4 LT.two (.bin .sub v1 v0.succ)) LT.one)).iffF
          (.ar (.eq (digitT v2 v5 (.bin .div v0 v5)) (.bin .mod v0 v5)))))))

def D : Matrix :=
  .imp (.ar (.lt .zero v2)) (.conj (.ar (.lt .zero v0))
    (LT.allLt (roomT v2 v0.succ) (compatible.imp (success.ren skipNode))))

theorem boundedD : Bounded D := by
  have b : Bounded success := .quant _ (.quant _
    (.conj (.allLt _ (.allLt _ (.ar _))) (.conj (table_bounded _) (table_bounded _))))
  have a : Bounded compatible := .quant _ (.conj (.conj (.ar _) (.ar _))
    (.allLt _ (.imp (.ar _) (.conj (Bounded.imp (.ar _) (.ar _))
      (Bounded.imp (.ar _) (.ar _))))))
  exact .imp (.ar _) (.conj (.ar _) (.allLt _ (.imp a (b.ren _))))

private theorem conj_iff (a b : Form g) (e : S.Env g) :
    S.sat (.conj a b) e ↔ S.sat a e ∧ S.sat b e := Iff.rfl

theorem representsD (r p m : Nat) : S.sat D (env r p m) ↔ covered r p m := by
  simp only [D,compatible,Model.sat_imp,conj_iff,lt_iff,all_iff,ex_iff,Model.sat_iff,
    eq_iff,Model.sat_ren,success,decreasing,table,marked]
  have depthEq : ∀ p k, depth p k = (2^k < p+1 ∧ p < 2^(k+1)) := by
    intro p k; unfold depth; apply propext; omega
  simp only [covered,ColorArithmetic.restricted,agrees,depthEq]
  rfl

theorem readD (e : S.Env g) (x p d : VN g) :
    S.sat (test D x p d) e ↔ covered (e x) (e p) (e d) := by
  rw [test,Model.sat_ren]
  have eq : (fun {i} (v : V [n,n,n] i) ↦ e (pick d p x v)) = @env (e x) (e p) (e d) := by
    funext i v
    match v with
    | .z | .s .z | .s (.s .z) => rfl
  rw [eq]
  exact representsD _ _ _

theorem readP (e : S.Env g) (x d : VN g) :
    S.sat (hit formula x d) e ↔ ColorArithmetic.trial (e x) (e d) := by
  rw [hit,Model.sat_ren]
  have eq : (fun {i} (v : V [n,n] i) ↦ e (two d x v)) =
      @Model.push [n] n S (S.push (k := n) S.empty (e x)) (e d) := by
    funext i v
    match v with
    | .z | .s .z => rfl
  rw [eq]
  exact ColorFormula.arithmetic _ _

theorem first_true : S.sat (first formula D) S.empty := by
  simp only [first,Model.sat_all,link,Model.sat_imp,conj_iff,readD,readP]
  intro x p d
  change (p = (1 : Nat) ∧ covered x p d) → ColorArithmetic.trial x d
  rintro ⟨rfl,h⟩
  exact root h

theorem either_iff (a b : Form g) (e : S.Env g) :
    S.sat (eitherF a b) e ↔ S.sat a e ∨ S.sat b e := by
  simp [eitherF,Model.sat,Classical.or_iff_not_imp_left]

theorem join_true : S.sat (Bar.join D) S.empty := by
  simp only [Bar.join,Model.sat_all,Bar.merge,Model.sat_imp,conj_iff,readD,either_iff]
  intro x p l r d e
  change Nat at x p l r d e
  change (l = 2*(p : Nat) ∧ r = l+1) ∧ covered x l d ∧ covered x r e →
    covered x p d ∨ covered x p e
  rintro ⟨⟨rfl,rfl⟩,a,b⟩
  exact combine a b

theorem price : ∃ k, Frame (premises formula D) k ∧ costOf formula D k = 1517871 := by
  have h := total_cost formula D
  rw [ColorFormula.size,show nodes D = 710 from rfl] at h
  exact h

theorem link_bounded (x p d : VN g) : Bounded (link formula D x p d) :=
  .imp (.conj (.ar _) (boundedD.ren _)) (formula_bounded.ren _)

theorem merge_bounded (x p l r d e : VN g) : Bounded (Bar.merge D x p l r d e) :=
  .imp (.conj (.conj (.ar _) (.ar _)) (.conj (boundedD.ren _) (boundedD.ren _)))
    (.neg (.conj (.neg (boundedD.ren _)) (.neg (boundedD.ren _))))

def finish := [first formula D,Bar.join D,extra formula,(statement formula).neg]

def supplement (i j : Nat) :=
  costOf formula D i + weight finish + nodes (simple formula) +
    (weight (simple formula::finish) + j) + weight ((simple formula).neg::finish)

theorem certificate : ∃ i j, Frame (premises formula D) i ∧ Frame (assumptions formula) j ∧
    supplement i j = 1828046 ∧ (Proves (bar D) → Refute finish) := by
  obtain ⟨i,f,ci⟩ := price
  obtain ⟨j,u,cj⟩ := frame formula
  refine ⟨i,j,f,u,?_,fun h ↦ ?_⟩
  · unfold supplement
    rw [ci,cj,ColorFormula.size]
    rfl
  apply Refute.cut (simple formula)
  · exact .thin (by simp [assumptions,finish]) u.refute
  exact .thin (by simp [finish]) (Bar.assemble f h)

theorem sizes : nodes D = 710 ∧ nodes (bar D) = 767 ∧
    nodes (first formula D) = 1327 ∧ nodes (Bar.join D) = 2879 :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms sizes
#print axioms boundedD
#print axioms representsD
#print axioms first_true
#print axioms join_true
#print axioms link_bounded
#print axioms merge_bounded
#print axioms price
#print axioms certificate

end Consequences.ColorBar
