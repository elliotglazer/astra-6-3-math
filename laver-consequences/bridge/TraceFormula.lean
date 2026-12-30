import TableSemantics
import Consequences.CheckedSearch

/-! The bounded outer checker in the syntax of the pinned ZOmega calculus.
The supplied trial formula has the two arguments (candidate, input). -/
namespace Consequences.TraceFormula
open ZOmega FiniteTypes.Lev
open FiniteTypes (Ctx Ren V)
open TreeColor SearchTrace

abbrev Trial := Form [n,n]
abbrev Matrix := Form [n,n,n]

/-- Under the bounded quantifier the variables are i, code, answer, input. -/
def args : Ren [n,n] [n,n,n,n]
  | _, .z => .z
  | _, .s .z => .s (.s (.s .z))

def radix {g : Ctx} (y : Tm g) := Tm.bin .mul LT.two y.succ.succ

def marker : Matrix :=
  let y : Tm [n,n,n] := .v (.s .z)
  .ar (.eq (.bin .div (.v .z) (.bin .pow (radix y) y.succ)) LT.one)

def cell : Form [n,n,n,n] :=
  let i : Tm [n,n,n,n] := .v .z
  let y : Tm [n,n,n,n] := .v (.s (.s .z))
  let b := radix y
  let flag := Tm.bin .sub LT.one (.bin .sub y i)
  let get := Tm.bin .mod (.bin .div (.v (.s .z)) (.bin .pow b i)) b
  .ar (.eq get (.bin .add (.bin .mul LT.two i.succ) flag))

def matrix (p : Trial) : Matrix :=
  let endAt : Form [n,n,n,n] := .ar (.eq (.v .z) (.v (.s (.s .z))))
  marker.conj (LT.allLt (.succ (.v (.s .z))) (cell.conj ((p.ren args).iffF endAt)))

def statement (p : Trial) : Form [] :=
  Form.all n (.ex n (.ex n (matrix p)))

theorem bounded {p : Trial} (h : Bounded p) : Bounded (matrix p) := by
  have b := h.ren args
  exact .conj (.ar _) (.allLt _ (.conj (.ar _)
    (.conj (b.imp (.ar _)) (Bounded.imp (.ar _) b))))

abbrev S := standardModel

def env (x y c : Nat) : S.Env [n,n,n] :=
  S.push (k := n) (S.push (k := n) (S.push (k := n) S.empty x) y) c

def Represents (p : Trial) (op : Call) : Prop :=
  ∀ x i : Nat, S.sat p (S.push (k := n) (S.push (k := n) S.empty x) i) ↔ stop op x i = true

private theorem read_trial {p op} (h : Represents p op) (x y c i : Nat) :
    S.sat (p.ren args) (S.push (k := n) (env x y c) i) ↔ stop op x i = true := by
  rw [Model.sat_ren]
  have e : (fun {l} (v : V [n,n] l) ↦ S.push (k := n) (env x y c) i (args v)) =
      @Model.push [n] n S (S.push (k := n) S.empty x) i := by
    funext l v
    match v with
    | .z => rfl
    | .s .z => rfl
  rw [e]
  exact h x i

private theorem below (i y : Nat) : S.lt i y ↔ i < y := by
  change y - i ≠ 0 ↔ i < y
  omega

theorem correct {p op} (h : Represents p op) (x y c : Nat) :
    S.sat (matrix p) (env x y c) ↔ verify op x y c = true := by
  simp only [matrix,Model.sat,Model.allLt,Form.iffF,Model.sat_imp]
  simp only [verify,check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  change Nat at i
  rw [show S.lt i (S.val (env x y c) (.succ (.v (.s .z)))) ↔ i < y+1 from below i (y+1)]
  apply imp_congr_right
  intro hi
  rw [read_trial h]
  change (digit c (base y) i = 2*(i+1) + (1 - (y-i)) ∧
    (stop op x i = true → i = y) ∧ (i = y → stop op x i = true)) ↔ _
  unfold row
  by_cases e : i = y
  · subst i
    cases stop op x y <;> simp
  have z : 1 - (y-i) = 0 := by omega
  cases stop op x i <;> simp [z,e]

theorem statement_iff {p op} (h : Represents p op) :
    S.sat (statement p) S.empty ↔ ∀ x, ∃ y, meaning op x y := by
  change (¬∃ x : Nat, ¬∃ y c : Nat, S.sat (matrix p) (env x y c)) ↔ _
  rw [not_exists]
  simp only [Classical.not_not,correct h]
  exact forall_congr' fun x ↦ exists_congr fun y ↦ accepted_iff op x y

/-- One node per variable occurrence, constant, function symbol, relation,
connective and binder. This measure is for syntax trees, not derivations. -/
def terms {g : Ctx} : Tm g → Nat
  | .v _ | .zero => 1
  | .succ t => terms t + 1
  | .bin _ t u => terms t + terms u + 1

def atom {g : Ctx} : Test g → Nat
  | .eq a b | .ne a b | .lt a b => terms a + terms b + 1

def nodes : {g : Ctx} → Form g → Nat
  | _, .ar t => atom t
  | _, .mem _ _ => 3
  | _, .neg a => nodes a + 1
  | _, .conj a b => nodes a + nodes b + 1
  | _, .ex _ a => nodes a + 1

theorem terms_ren {g d : Ctx} (t : Tm g) (r : Ren g d) :
    terms (t.ren r) = terms t := by
  induction t <;> simp_all only [terms,Tm.ren]

theorem nodes_ren {g d : Ctx} (p : Form g) (r : Ren g d) :
    nodes (p.ren r) = nodes p := by
  induction p generalizing d with
  | ar t => cases t <;> simp only [Form.ren,nodes,Test.ren,atom,terms_ren]
  | mem => rfl
  | neg a h => rw [Form.ren,nodes,h,nodes]
  | conj a b h k => rw [Form.ren,nodes,h,k,nodes]
  | ex l a h => rw [Form.ren,nodes,h,nodes]

theorem matrix_size (p : Trial) : nodes (matrix p) = 2*nodes p + 71 := by
  simp only [matrix,marker,cell,radix,LT.one,LT.two,LT.allLt,LT.someLt,Form.iffF,
    Form.imp,nodes,nodes_ren,atom,Tm.ren,terms]
  omega

theorem statement_size (p : Trial) : nodes (statement p) = 2*nodes p + 76 := by
  simp only [statement,Form.all,nodes,matrix_size]

/-- Standard truth of the two uniform trace statements, conditional on
the representations of the individual finite trials. -/
theorem tree_total {p} (h : Represents p .tree) : S.sat (statement p) S.empty :=
  (statement_iff h).mpr Forest.exists_result

theorem colors_total {p} (h : Represents p .colors) (bare : Hindman.Bare) :
    S.sat (statement p) S.empty :=
  (statement_iff h).mpr fun x ↦ ⟨diag x,diag_spec bare x⟩

#print axioms tree_total
#print axioms colors_total
#print axioms bounded
#print axioms correct
#print axioms statement_iff
#print axioms matrix_size
#print axioms statement_size

end Consequences.TraceFormula
