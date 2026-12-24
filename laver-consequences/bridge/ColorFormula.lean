import ColorArithmetic

/-! The complete bounded coloring formula, with two free variables. -/
namespace Consequences.ColorFormula
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx)
open Digits TraceFormula ColorArithmetic TreeColor

variable {g : Ctx}
private def v0 : Tm (n::g) := .v .z
private def v1 : Tm (n::n::g) := .v (.s .z)
private def v2 : Tm (n::n::n::g) := .v (.s (.s .z))
private def v3 : Tm (n::n::n::n::g) := .v (.s (.s (.s .z)))
private def v4 : Tm (n::n::n::n::n::g) := .v (.s (.s (.s (.s .z))))
private def v5 : Tm (n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s .z)))))
private def v6 : Tm (n::n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s (.s .z))))))
private def v7 : Tm (n::n::n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s (.s (.s .z)))))))

def marked (r m c a t i z : Tm g) : Form g :=
  let bit := digitT t LT.two (.bin .add z (.bin .mul m.succ i))
  .conj (.conj (.ar (.lt .zero z)) (.conj (.ar (.lt z m.succ))
    (.ar (.eq (digitT c r z) a)))) (.ar (.eq bit LT.one))

/-- Outer context w, a, c, m, r. The inner variables are z, i, t. -/
def table (op : Op) : Form [n,n,n,n,n] :=
  LT.someLt (roomT LT.two (.bin .mul v4.succ v3.succ)) (
    LT.allLt v5 (
      .conj (marked v6 v5 v4 v3 v1 v0 (digitT v2 v5.succ v0))
        (LT.allLt v5.succ (
          .imp (marked v7 v6 v5 v4 v2 v1.succ v0)
            (.conj (marked v7 v6 v5 v4 v2 v1 v0)
              (marked v7 v6 v5 v4 v2 v1 (.bin op (digitT v3 v6.succ v1) v0)))))))

def decreasing : Form [n,n,n,n,n] :=
  LT.allLt v4 (LT.allLt v0
    (.ar (.lt (digitT v2 v5.succ v1) (digitT v2 v5.succ v0))))

def formula : Trial :=
  .imp (.ar (.lt .zero v1)) (.conj (.ar (.lt .zero v0))
    (LT.allLt (roomT v1 v0.succ) (
      LT.someLt v2 (
        LT.someLt (roomT v2.succ v3)
          (.conj decreasing (.conj (table .add) (table .mul)))))))

theorem marked_bounded (r m c a t i z : Tm g) : Bounded (marked r m c a t i z) :=
  .conj (.conj (.ar _) (.conj (.ar _) (.ar _))) (.ar _)

theorem table_bounded (op) : Bounded (table op) := by
  unfold table
  exact .quant _ (.allLt _ (.conj (marked_bounded ..) (.allLt _
    (.imp (marked_bounded ..) (.conj (marked_bounded ..) (marked_bounded ..))))))

theorem formula_bounded : Bounded formula := by
  unfold formula decreasing
  exact .imp (.ar _) (.conj (.ar _) (.allLt _ (.quant _ (.quant _
    (.conj (.allLt _ (.allLt _ (.ar _))) (.conj (table_bounded _) (table_bounded _)))))))

private theorem and_iff (a b : Form g) (e : S.Env g) :
    S.sat (.conj a b) e ↔ S.sat a e ∧ S.sat b e := Iff.rfl

theorem arithmetic (x m : Nat) :
    S.sat formula (S.push (k := n) (S.push (k := n) S.empty x) m) ↔ trial x m := by
  simp only [formula,table,decreasing,marked,Model.sat_imp,and_iff,lt_iff,eq_iff,all_iff,ex_iff]
  rfl

theorem represents : Represents formula .colors := by
  intro x m
  rw [arithmetic]
  cases x with
  | zero => simp [trial,stop]
  | succ x => exact (trial_iff (Nat.succ_pos x)).trans (Hindman.intervalTest_spec ..).symm

theorem matrix_bounded : Bounded (matrix formula) := bounded formula_bounded

theorem read (x y c : Nat) :
    S.sat (matrix formula) (env x y c) ↔ verify .colors x y c = true :=
  correct represents x y c

theorem total (bare : Hindman.Bare) : S.sat (statement formula) S.empty :=
  colors_total represents bare

theorem size : nodes formula = 600 := by rfl

theorem sizes : nodes (matrix formula) = 1271 ∧ nodes (statement formula) = 1276 := by
  rw [matrix_size,statement_size,size]
  decide

#print axioms ColorArithmetic.closure
#print axioms ColorArithmetic.trial_iff
#print axioms formula_bounded
#print axioms represents
#print axioms matrix_bounded
#print axioms read
#print axioms total
#print axioms sizes

end Consequences.ColorFormula
