import TreeLevel

/-! The complete bounded TREE trial in the pinned arithmetic language. -/
namespace Consequences.TreeFormula
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx)
open Digits TraceFormula TreeRecords TreeColor

variable {g : Ctx}
private def v0 : Tm (n::g) := .v .z
private def v1 : Tm (n::n::g) := .v (.s .z)
private def v2 : Tm (n::n::n::g) := .v (.s (.s .z))
private def v3 : Tm (n::n::n::n::g) := .v (.s (.s (.s .z)))
private def v4 : Tm (n::n::n::n::n::g) := .v (.s (.s (.s (.s .z))))
private def v5 : Tm (n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s .z)))))
private def v6 : Tm (n::n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s (.s .z))))))
private def v7 : Tm (n::n::n::n::n::n::n::n::g) := .v (.s (.s (.s (.s (.s (.s (.s .z)))))))
private def v8 : Tm (n::n::n::n::n::n::n::n::n::g) :=
  .v (.s (.s (.s (.s (.s (.s (.s (.s .z))))))))

private def plus (a b : Tm g) := Tm.bin .add a b
private def eq (a b : Tm g) : Form g := .ar (.eq a b)
private def lt (a b : Tm g) : Form g := .ar (.lt a b)
private def disj (a b : Form g) := (a.neg.conj b.neg).neg
private def limit (r d : Tm g) :=
  roomT (plus r d).succ (plus (plus LT.one d) (.bin .mul d d))

private structure Rec (g : Ctx) where
  size : Tm g
  col : Tm g → Tm g
  inf : Tm g → Tm g → Tm g

private def recT (r d w : Tm g) : Rec g :=
  let read := digitT w (plus r d).succ
  ⟨read .zero,fun i ↦ read (plus LT.one i),
    fun i j ↦ read (plus (plus LT.one d) (plus j (.bin .mul d i)))⟩

private def mark (g w : Tm g') := eq (digitT g LT.two w) LT.one

/- Innermost context j,i,t,s,w,g,m,r. Records a,b,c correspond to s,t,w. -/
private def leftHalf : Form [n,n,n,n,n,n,n] :=
  let a := recT v6 v5.succ v2
  let b := recT v6 v5.succ v1
  let c := recT v6 v5.succ v3
  let A := recT v7 v6.succ v3
  let C := recT v7 v6.succ v4
  .conj (eq (c.col v0) (a.col v0)) (
    .conj (LT.allLt a.size (eq (C.inf v1 v0) (A.inf v1 v0)))
      (LT.allLt b.size (.conj (eq (C.inf v1 (plus A.size v0)) .zero)
        (eq (C.inf (plus A.size v0) v1) .zero))))

private def rightHalf : Form [n,n,n,n,n,n,n] :=
  let a := recT v6 v5.succ v2
  let b := recT v6 v5.succ v1
  let c := recT v6 v5.succ v3
  let A := recT v7 v6.succ v3
  let B := recT v7 v6.succ v2
  let C := recT v7 v6.succ v4
  .conj (eq (c.col (plus a.size v0)) (b.col v0))
    (LT.allLt b.size (eq (C.inf (plus A.size v1) (plus A.size v0))
      (plus A.size (B.inf v1 v0))))

private def fork : Form [n,n,n,n,n,n] :=
  let a := recT v5 v4.succ v1
  let b := recT v5 v4.succ v0
  let c := recT v5 v4.succ v2
  .conj (eq c.size (plus a.size b.size))
    (.conj (LT.allLt a.size leftHalf) (LT.allLt b.size rightHalf))

private def reg : Form [n,n,n] :=
  let a := recT v3 v2.succ v0
  let leaf := (eq a.size LT.one).conj
    (.conj (lt (a.col .zero) v3) (eq (a.inf .zero .zero) .zero))
  LT.allLt (limit v2 v1.succ) (.imp (mark v1 v0) (.conj (lt .zero a.size)
    (disj leaf (LT.someLt (limit v3 v2.succ) (LT.someLt (limit v4 v3.succ)
      (.conj (mark v3 v1) (.conj (mark v3 v0) fork)))))))

private def entry (r d v i : Tm g) := recT r d (digitT v (limit r d) i)

/- Context for a comparison is w,j,i,v,g,m,r. Map w sends record j into i. -/
private def mapping : Form [n,n,n,n,n,n,n] :=
  let a := entry v6 v5.succ v3 v1
  let A := entry v7 v6.succ v4 v2
  let B := entry v7 v6.succ v4 v3
  let f := digitT v1 v6.succ
  let X := entry v8 v7.succ v5 v3
  let Y := entry v8 v7.succ v5 v4
  let F := digitT v2 v7.succ
  LT.allLt a.size (.conj (lt (f v0) B.size)
    (.conj (eq (B.col (f v0)) (A.col v0))
      (LT.allLt A.size (.conj (.imp (eq (F v1) (F v0)) (eq v1 v0))
        (eq (F (X.inf v1 v0)) (Y.inf (F v1) (F v0)))))))

private def sequenceF : Form [n,n,n,n] :=
  let w := digitT v1 (limit v4 v3.succ) v0
  LT.allLt v2.succ (.conj (mark v2 w)
    (.conj (lt (recT v4 v3.succ w).size v0.succ.succ)
      (LT.allLt v0 (.neg (LT.someLt (roomT v4.succ v4.succ) mapping)))))

def formula : Trial :=
  .neg (LT.someLt (roomT LT.two (limit v1 v0.succ))
    (.conj reg (LT.someLt (roomT (limit v2 v1.succ) v1.succ) sequenceF)))

theorem formula_bounded : Bounded formula := by
  unfold formula reg disj fork leftHalf rightHalf sequenceF mapping mark eq lt
  repeat' first | apply Bounded.neg | apply Bounded.allLt | apply Bounded.quant
                | apply Bounded.imp | apply Bounded.conj | apply Bounded.ar

private theorem conj_iff (a b : Form g) (e : S.Env g) :
    S.sat (.conj a b) e ↔ S.sat a e ∧ S.sat b e := Iff.rfl

private theorem disj_iff (a b : Form g) (e : S.Env g) :
    S.sat (disj a b) e ↔ S.sat a e ∨ S.sat b e := by
  change (¬ (¬ S.sat a e ∧ ¬ S.sat b e)) ↔ _
  exact (not_congr not_or).symm.trans Classical.not_not

private theorem neg_iff (a : Form g) (e : S.Env g) :
    S.sat (.neg a) e ↔ ¬ S.sat a e := Iff.rfl

set_option maxHeartbeats 2000000 in
theorem arithmetic (r m : Nat) :
    S.sat formula (S.push (k := n) (S.push (k := n) S.empty r) m) ↔ ¬level r (m+1) := by
  simp only [formula,reg,fork,leftHalf,rightHalf,sequenceF,mapping,mark,eq,lt,Model.sat_imp,
    conj_iff,disj_iff,neg_iff,lt_iff,eq_iff,all_iff,ex_iff]
  rfl

theorem represents : Represents formula .tree := by
  intro r m
  rw [arithmetic,level_iff,stop,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Forest.levelTest_spec]

theorem matrix_bounded : Bounded (matrix formula) := bounded formula_bounded

theorem read (x y c : Nat) :
    S.sat (matrix formula) (env x y c) ↔ verify .tree x y c = true :=
  correct represents x y c

theorem total : S.sat (statement formula) S.empty := tree_total represents

theorem size : nodes formula = 1466 := by rfl

theorem sizes : nodes (matrix formula) = 3003 ∧ nodes (statement formula) = 3008 := by
  rw [matrix_size,statement_size,size]
  decide

#print axioms TreeRecords.record
#print axioms TreeRecords.embeds_iff
#print axioms TreeRecords.registry.decode
#print axioms TreeRecords.level_iff
#print axioms formula_bounded
#print axioms represents
#print axioms matrix_bounded
#print axioms read
#print axioms total
#print axioms sizes

end Consequences.TreeFormula
