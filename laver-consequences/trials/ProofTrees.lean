import LT.PA
import LTF.B.Code

/-! A countable supply of finite trees for proof search in Hu's *outer*
natural deduction calculus. Prefix notation keeps subtrees out of the
exponent of Hu's numerical list constructor. -/
namespace LTF.GROWTH.LocalTrial.Search
open Laver.Arith
open LTF.B (cons hd tl)

inductive Tree where
  | nil
  | node (tag : Nat) (info left right : Tree)
  deriving DecidableEq, Repr

namespace Tree

def push : Tree → Nat → Nat
  | nil, s => cons 0 s
  | node k u a b, s => cons (k+1) (u.push (a.push (b.push s)))

theorem grows (d : Tree) (s : Nat) : s < d.push s := by
  induction d generalizing s with
  | nil => exact B.right_lt_cons _ _
  | node k u a b iu ia ib =>
    exact Nat.lt_trans (ib _) (Nat.lt_trans (ia _) (Nat.lt_trans (iu _) (B.right_lt_cons _ _)))

def read : Nat → Nat → Tree × Nat
  | 0, s => (nil,s)
  | fuel+1, s =>
    match hd s with
    | 0 => (nil,tl s)
    | k+1 =>
      let (u,t) := read fuel (tl s)
      let (a,v) := read fuel t
      let (b,w) := read fuel v
      (node k u a b,w)

theorem read_push (d : Tree) (s fuel : Nat) (h : d.push s ≤ fuel) :
    read fuel (d.push s) = (d,s) := by
  induction d generalizing s fuel with
  | nil =>
    have := grows nil s
    cases fuel with
    | zero => omega
    | succ => simp [push, read]
  | node k u a b iu ia ib =>
    have hu := B.right_lt_cons (k+1) (u.push (a.push (b.push s)))
    have ha := u.grows (a.push (b.push s))
    have hb := a.grows (b.push s)
    rw [push] at h
    cases fuel with
    | zero => omega
    | succ m =>
      simp only [push, read, B.hd_cons, B.tl_cons,
        iu (a.push (b.push s)) m (by omega),
        ia (b.push s) m (by omega), ib s m (by omega)]

def decode (n : Nat) : Tree := (read n n).1

@[simp] theorem decode_push (t : Tree) : decode (t.push 0) = t := by
  rw [decode,read_push _ _ _ (Nat.le_refl _)]

def key : Tree → Nat
  | nil => 0
  | node k _ _ _ => k

def triple (x y z : Tree) := node 0 x y z
def x : Tree → Tree | nil => nil | node _ u _ _ => u
def y : Tree → Tree | nil => nil | node _ _ a _ => a
def z : Tree → Tree | nil => nil | node _ _ _ b => b

variable {n : Nat}

def term : Tree → Term n
  | nil => .num 0
  | node 0 u _ _ => if h : u.key < n then .var ⟨u.key,h⟩ else .num 0
  | node 1 _ a b => .add a.term b.term
  | node 2 _ a b => .mul a.term b.term
  | node 3 _ a b => .pow a.term b.term
  | node (j+4) _ _ _ => .num j

def ofTerm : Term n → Tree
  | .var i => node 0 (node i.val nil nil nil) nil nil
  | .num j => node (j+4) nil nil nil
  | .add a b => node 1 nil (ofTerm a) (ofTerm b)
  | .mul a b => node 2 nil (ofTerm a) (ofTerm b)
  | .pow a b => node 3 nil (ofTerm a) (ofTerm b)

@[simp] theorem term_ofTerm (t : Term n) : (ofTerm t).term = t := by
  induction t <;> simp [ofTerm,term,key, *]

def form : {n : Nat} → Tree → Form n
  | _, node 0 _ a b => .eq a.term b.term
  | _, node 1 _ a b => .lt a.term b.term
  | _, node 2 _ a _ => .neg a.form
  | _, node 3 _ a b => .imp a.form b.form
  | _, node 4 _ a _ => .all a.form
  | _, _ => .eq (.num 0) (.num 0)

def ofForm : {n : Nat} → Form n → Tree
  | _, .eq a b => node 0 nil (ofTerm a) (ofTerm b)
  | _, .lt a b => node 1 nil (ofTerm a) (ofTerm b)
  | _, .neg p => node 2 nil (ofForm p) nil
  | _, .imp p q => node 3 nil (ofForm p) (ofForm q)
  | _, .all p => node 4 nil (ofForm p) nil

@[simp] theorem form_ofForm (p : Form n) : (ofForm p).form = p := by
  induction p <;> simp [ofForm,form, *]

def ctx : Tree → Context n
  | nil => []
  | node _ u a _ => u.form :: a.ctx

def ofCtx : Context n → Tree
  | [] => nil
  | p :: Γ => node 0 (ofForm p) (ofCtx Γ) nil

@[simp] theorem ctx_ofCtx (Γ : Context n) : (ofCtx Γ).ctx = Γ := by
  induction Γ <;> simp [ofCtx,ctx, *]

end Tree
end LTF.GROWTH.LocalTrial.Search
