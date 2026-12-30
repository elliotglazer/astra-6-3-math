import Period32.Descent

/-! A bounded right Polish comparison. A common expansion proves equality.
A proper left prefix proves strict inequality if each intervening term is
nonzero. Contractions bound their depths without changing their values. -/
namespace Period32.Power.Polish
open Q5Bounds LDTerm FiniteTable
open private same same_iff from Period32.Seven

private def post : LDTerm → List Bool
  | gen => [false]
  | app a b => post a ++ post b ++ [true]

private def mismatch : List Bool → List Bool → Nat
  | a::as, b::bs => if a == b then mismatch as bs + 1 else 0
  | _, _ => 0

private def hasPart (i : Nat) : LDTerm → Bool
  | gen => i == 1
  | app a b => i == (post (app a b)).length || hasPart i a

/-- Distribute a left operand down the left spine of its right operand. -/
private def spread (u : LDTerm) (i : Nat) : LDTerm → LDTerm
  | gen => app u gen
  | app a b =>
    if i == (post (app a b)).length then app u (app a b)
    else app (spread u i a) (app u b)

private def expand : LDTerm → Nat → LDTerm
  | gen, _ => gen
  | app a b, i =>
    let m := (post a).length
    if i < m then app (expand a i) b
    else if hasPart (i-m) b then spread a (i-m) b
    else app a (expand b (i-m))

variable {X : Type} {op : X → X → X} {x : X} {a b : LDTerm} {n d : Nat}

private theorem spread_eq (ld : LD op) (x : X) (u : LDTerm) (i : Nat) (t : LDTerm) :
    (spread u i t).eval op x = op (u.eval op x) (t.eval op x) := by
  induction t with
  | gen => rfl
  | app a b ha hb =>
    rw [spread]
    split
    · rfl
    · simp only [eval,ha]
      exact (ld ..).symm

private theorem expand_eq (ld : LD op) (x : X) (t : LDTerm) (i : Nat) :
    (expand t i).eval op x = t.eval op x := by
  induction t generalizing i with
  | gen => rfl
  | app a b ha hb =>
    simp only [expand]
    split
    · simp only [eval,ha]
    · split
      · exact spread_eq ld x _ _ _
      · simp only [eval,hb]

private def merge : LDTerm → LDTerm → LDTerm
  | app u a, app v b => if same u v then app u (app a b) else app (app u a) (app v b)
  | a,b => app a b

private def contract : LDTerm → LDTerm
  | gen => gen
  | app a b => merge (contract a) (contract b)

private theorem merge_eq (ld : LD op) (x : X) (a b : LDTerm) :
    (merge a b).eval op x = op (a.eval op x) (b.eval op x) := by
  cases a with
  | gen => rfl
  | app u a =>
    cases b with
    | gen => rfl
    | app v b =>
      rw [merge]
      split
      · next h =>
        rw [(same_iff _ _).mp h]
        exact ld ..
      · rfl

private theorem contract_eq (ld : LD op) (x : X) (a : LDTerm) :
    (contract a).eval op x = a.eval op x := by
  induction a with
  | gen => rfl
  | app a b ha hb => rw [contract,merge_eq ld,ha,hb]; rfl

private def protectedTerm (n : Nat) (a : LDTerm) : Bool :=
  decide (a.depth ≤ n) || decide ((contract (contract (contract a))).depth ≤ n)

private theorem nz (live : Live n d) (ok : protectedTerm n a = true) : val d a ≠ 0 := by
  simp only [protectedTerm,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with h|h
  · exact live.protect h
  · have z := live.protect h
    simpa only [val,tableEval,contract_eq (tables d).mul_distrib] using z

private def below (n : Nat) (u : LDTerm) : LDTerm → Bool
  | gen => false
  | app a b => protectedTerm n (app a b) && (same u a || below n u a)

private theorem below_lt (live : Live n d) (ok : below n a b = true) : val d a < val d b := by
  induction b with
  | gen => cases ok
  | app u v ih _ =>
    simp only [below,Bool.and_eq_true,Bool.or_eq_true,same_iff] at ok
    have gt : val d u < val d (app u v) :=
      ((tables d).row_grows _ _ (tableEval_lt ..)).resolve_left (nz live ok.1)
    rcases ok.2 with rfl|h
    · exact gt
    · exact (ih h).trans gt

def check (n : Nat) : Nat → LDTerm → LDTerm → Bool
  | 0, _, _ => false
  | k+1, a,b =>
    let p := post a
    let q := post b
    let i := mismatch p q
    if i ≥ p.length then same a b || below n a b
    else if i ≥ q.length then below n b a
    else if p[i]?.getD false then check n k a (expand b i)
    else check n k (expand a i) b

theorem sound (live : Live n d) {k : Nat} (ok : check n k a b = true)
    (eq : val d a = val d b) : Valid a b := by
  induction k generalizing a b with
  | zero => cases ok
  | succ k ih =>
    simp only [check] at ok
    split at ok
    · rw [Bool.or_eq_true,same_iff] at ok
      rcases ok with rfl|h
      · exact fun _ _ _ _ ↦ rfl
      · exact ((below_lt live h).ne eq).elim
    split at ok
    · exact ((below_lt live ok).ne eq.symm).elim
    split at ok
    · have v := ih ok ((eq.trans (expand_eq (tables d).mul_distrib _ _ _).symm))
      exact fun X op ld x ↦ (v X op ld x).trans (expand_eq ld x _ _)
    · have v := ih ok ((expand_eq (tables d).mul_distrib _ _ _).trans eq)
      exact fun X op ld x ↦ (expand_eq ld x _ _).symm.trans (v X op ld x)

end Period32.Power.Polish
