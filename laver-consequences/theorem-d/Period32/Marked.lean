import Period32.Descent

/-! Compare terms by explicit expansions, retaining a short representative at
each node. Only the representatives along the final left spine need to fit
the available depth bound. -/
namespace Period32.Power
open Q5Bounds LDTerm
open private same same_iff from Period32.Seven

inductive Marked where
  | tip
  | branch (rep : LDTerm) (left right : Marked)

namespace Marked

def term : Marked → LDTerm
  | tip => gen
  | branch a _ _ => a

def tree : Marked → LDTerm
  | tip => gen
  | branch _ a b => app a.tree b.tree

def mark : LDTerm → Marked
  | gen => tip
  | app a b => branch (app a b) (mark a) (mark b)

@[simp] theorem term_mark (a : LDTerm) : (mark a).term = a := by cases a <;> rfl

def join (a b : Marked) := branch (app a.term b.term) a b

/-- At address 1 expand the root. At 2i or 2i+1 go left or right to address i. -/
def turn : Marked → Nat → Marked
  | tip, _ => tip
  | branch t a b, i =>
    if i = 1 then
      match b with
      | tip => branch t a tip
      | branch _ c d => branch t (join a c) (join a d)
    else if i % 2 = 0 then branch t (turn a (i/2)) b
    else branch t a (turn b (i/2))

@[simp] theorem term_turn (a : Marked) (i : Nat) : (a.turn i).term = a.term := by
  cases a with
  | tip => rfl
  | branch t a b => cases b <;> simp only [turn] <;> split_ifs <;> rfl

variable {X : Type} {op : X → X → X} {x : X} {a b : Marked}

def Good (op : X → X → X) (x : X) : Marked → Prop
  | tip => True
  | branch t a b => Good op x a ∧ Good op x b ∧
      t.eval op x = op (a.term.eval op x) (b.term.eval op x)

theorem good_mark (op : X → X → X) (x : X) (t : LDTerm) : Good op x (mark t) := by
  induction t with
  | gen => trivial
  | app u v hu hv => simp only [mark,Good,hu,hv,term_mark,eval,and_self]

theorem Good.turn_ok (ld : LD op) (h : Good op x a) (i : Nat) : Good op x (turn a i) := by
  induction a generalizing i with
  | tip => trivial
  | branch t a b ha hb =>
    obtain ⟨u,v,e⟩ := h
    rw [turn.eq_def]
    dsimp only
    split
    · cases b with
      | tip => exact ⟨u,v,e⟩
      | branch s c d =>
        obtain ⟨l,r,g⟩ := v
        refine ⟨⟨u,l,rfl⟩,⟨u,r,rfl⟩,e.trans ?_⟩
        change op _ (s.eval op x) = _
        rw [g]
        exact ld ..
    · split
      · exact ⟨ha u _,v,by rw [term_turn]; exact e⟩
      · exact ⟨u,hb v _,by rw [term_turn]; exact e⟩

theorem Good.eval_tree (h : Good op x a) : a.tree.eval op x = a.term.eval op x := by
  induction a with
  | tip => rfl
  | branch t a b ha hb =>
    obtain ⟨u,v,e⟩ := h
    rw [tree,eval,ha u,hb v,e.symm]; rfl

def run (a : Marked) (is : List Nat) := is.foldl turn a

@[simp] theorem term_run (a : Marked) (is : List Nat) : (run a is).term = a.term := by
  induction is generalizing a with
  | nil => rfl
  | cons i is ih => exact (ih (turn a i)).trans (term_turn a i)

theorem Good.run_ok (ld : LD op) (h : Good op x a) (is : List Nat) : Good op x (run a is) := by
  induction is generalizing a with
  | nil => exact h
  | cons i is ih => exact ih (h.turn_ok ld i)

def shortPrefix (n : Nat) (u : LDTerm) : Marked → Bool
  | tip => false
  | branch t a _ => decide (t.depth ≤ n) && (same u a.tree || shortPrefix n u a)

variable {n d : Nat}

theorem below_lt (live : Live n d)
    (h : Good (tables d).mul ((tables d).numeral 1).val b)
    {u : LDTerm} (ok : shortPrefix n u b = true) : val d u < val d b.term := by
  induction b with
  | tip => cases ok
  | branch t a b ha _ =>
    obtain ⟨l,r,e⟩ := h
    simp only [shortPrefix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,same_iff] at ok
    have eq : val d t = (tables d).mul (val d a.term) (val d b.term) := e
    have gt := ((tables d).row_grows (val d a.term) (val d b.term)
      (tableEval_lt ..)).resolve_left (fun z ↦ live.protect ok.1 (eq.trans z))
    rw [← eq] at gt
    rcases ok.2 with rfl|s
    · exact lt_of_eq_of_lt l.eval_tree gt
    · exact (ha l s).trans gt

def check (n : Nat) (u v : LDTerm) (is js : List Nat) : Bool :=
  shortPrefix n (run (mark u) is).tree (run (mark v) js)

theorem strict {k : Nat} (live : Live n d) (lo : k ≤ n)
    {u v : LDTerm} (is js : List Nat) (ok : check k u v is js = true) :
    val d u < val d v := by
  have hk : Live k d := live.protect ((comb_depth k).le.trans lo)
  have good (t : LDTerm) (l : List Nat) :=
    (good_mark (tables d).mul ((tables d).numeral 1).val t).run_ok (tables d).mul_distrib l
  have e : val d (run (mark u) is).tree = val d (run (mark u) is).term :=
    (good u is).eval_tree
  have lt := below_lt (u:=(run (mark u) is).tree) hk (good v js) ok
  rw [e,term_run,term_mark,term_run,term_mark] at lt
  exact lt

end Marked
end Period32.Power
