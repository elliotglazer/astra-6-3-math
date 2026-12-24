import Crossing
import History

/-! A pure three-output version of the two requests. The third
output is the history, optionally followed by h exponentiations. -/
namespace Consequences.Crossing
open ZOmega FiniteTypes.Lev
open Transfer TraceFormula SearchTrace TreeColor

def history : Tm [n,n,n] :=
  let y : Tm [n,n,n] := .v (.s .z)
  let b := TraceFormula.radix y
  let d := Tm.bin .pow (.bin .sub b LT.one) LT.two
  let u := Tm.bin .pow b y.succ
  let a := Tm.bin .mul d (.bin .add u (.bin .pow b y))
  let c := Tm.bin .mul LT.two (.bin .add LT.one (.bin .mul y.succ (.bin .pow b y.succ.succ)))
  let e := Tm.bin .mul LT.two (.bin .mul y.succ.succ u)
  .bin .div (.bin .sub (.bin .add a c) e) d

def term : Nat → Tm [n,n,n]
  | 0 => history
  | h+1 => .bin .pow LT.two (term h)

theorem term_size (h) : terms (term h) = 91 + 4*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [term,terms,LT.two,LT.one,ih]
    omega

theorem term_value (h x y v : Nat) :
    Digits.valN (env x y v) (term h) = raiseBy h (record y) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (fun u : Nat ↦ 2^u) ih

theorem persistent (op x) {i j} (le : i ≤ j) (w : stop op x i = true) :
    stop op x j = true := by
  cases op with
  | tree =>
    simp only [stop,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Forest.levelTest_spec] at w ⊢
    exact fun h ↦ w (Forest.truncate h (Nat.succ_le_succ le))
  | colors =>
    cases x with
    | zero => rfl
    | succ x =>
      simp only [stop,Hindman.intervalTest_spec] at w ⊢
      exact extend_interval w le

theorem edge_iff {p op} (hp : Represents p op) (x y v : Nat) :
    S.sat (edge p) (env x y v) ↔ stop op x y = true ∧
      (y ≠ 0 → y = v+1 ∧ stop op x v ≠ true) := by
  simp only [edge,Form.up,Model.sat,Model.sat_imp,Model.sat_ren]
  have e : (fun {i} (a : FiniteTypes.V [n,n] i) ↦ env x y v (FiniteTypes.wk n a)) =
      @Model.push [n] n S (S.push (k := n) S.empty x) y := by
    funext i a
    match a with
    | .z | .s .z => rfl
  have d : (fun {i} (a : FiniteTypes.V [n,n] i) ↦
      env x y v (FiniteTypes.keepArg n n a)) =
      @Model.push [n] n S (S.push (k := n) S.empty x) v := by
    funext i a
    match a with
    | .z | .s .z => rfl
  rw [e,d,hp,hp]
  rfl

def accept (h : Nat) (op : Call) (x y v c : Nat) :=
  S.sat (marked (trial op) (term h)) (S.push (k := n) (env x y v) c)

theorem accept_iff (h op x y v c) :
    accept h op x y v c ↔ First (stop op x) y ∧
      (y ≠ 0 → y = v+1) ∧ c = raiseBy h (code (stop op x) y) := by
  unfold accept marked
  rw [Model.sat,Form.up,Model.sat_ren,value,Model.sat,Model.test,Model.val,Model.val_ren]
  change (S.sat (edge (trial op)) (env x y v) ∧ c = Digits.valN (env x y v) (term h)) ↔ _
  rw [edge_iff (represents op),term_value]
  constructor
  · rintro ⟨⟨hit,before⟩,eq⟩
    have first : First (stop op x) y := by
      refine ⟨hit,fun i lt ↦ Bool.eq_false_iff.mpr fun w ↦ ?_⟩
      obtain ⟨e,no⟩ := before (by omega)
      exact no (persistent op x (by omega : i ≤ v) w)
    exact ⟨first,fun nz ↦ (before nz).1,by rw [eq,record_eq first]⟩
  rintro ⟨first,prev,eq⟩
  refine ⟨⟨first.1,fun nz ↦ ⟨prev nz,?_⟩⟩,by rw [eq,record_eq first]⟩
  have := prev nz
  exact Bool.eq_false_iff.mp (first.2 v (by omega))

/-- Erasing just the predecessor at height zero recovers the original
two-output request exactly, including its history. -/
theorem erase (op x y c) :
    (∃ v, accept 0 op x y v c) ↔ checked.check op x y c := by
  change _ ↔ check (stop op x) y c = true
  simp only [accept_iff,raiseBy,check_iff]
  exact ⟨fun ⟨_,a,_,b⟩ ↦ ⟨a,b⟩,fun ⟨a,b⟩ ↦ ⟨y-1,a,by omega,b⟩⟩

theorem tree_cost (h) : Paid TreeFormula.formula (term h) (876712+236*h) := by
  have e := paid TreeFormula.formula_bounded (term h)
  rw [TreeFormula.size,term_size] at e
  refine Eq.mp (congrArg (Paid _ (term h)) ?_) e
  omega

theorem color_cost (h) : Paid ColorFormula.formula (term h) (364906+236*h) := by
  have e := paid ColorFormula.formula_bounded (term h)
  rw [ColorFormula.size,term_size] at e
  refine Eq.mp (congrArg (Paid _ (term h)) ?_) e
  omega

#print axioms term_size
#print axioms term_value
#print axioms persistent
#print axioms accept_iff
#print axioms erase
#print axioms tree_cost
#print axioms color_cost

end Consequences.Crossing
