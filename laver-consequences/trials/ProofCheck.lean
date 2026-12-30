import ProofTrees

/-! Check derivations against a given sequent. Each internal node carries
the extra terms, formulas or context needed to determine its premises.
The rule order follows LT/PA.lean. -/
namespace LTF.GROWTH.LocalTrial.Search
open Laver.Arith
open Tree
variable {n : Nat} {Γ : Context n} {p : Form n}

private instance : DecidableEq (Form n) := fun p q ↦
  decidable_of_iff (ofForm p = ofForm q)
    ⟨fun h ↦ by simpa using congrArg (form (n := n)) h, congrArg ofForm⟩

def basic (d : Tree) : {p : Form n // Peano p} :=
  let a := d.x.term (n := n)
  let b := d.y.term (n := n)
  match d.key with
  | 0 => ⟨_, .numeral d.x.key⟩
  | 1 => ⟨_, .nz a⟩
  | 2 => ⟨_, .inj a b⟩
  | 3 => ⟨_, .add0 a⟩
  | 4 => ⟨_, .addS a b⟩
  | 5 => ⟨_, .mul0 a⟩
  | 6 => ⟨_, .mulS a b⟩
  | 7 => ⟨_, .pow0 a⟩
  | 8 => ⟨_, .powS a b⟩
  | 9 => ⟨_, .ldef a b⟩
  | _ => ⟨_, .induction d.x.form⟩

theorem basic_complete (h : Peano p) : ∃ d, (basic d).val = p := by
  cases h with
  | numeral j => exact ⟨node 0 (node j nil nil nil) nil nil,rfl⟩
  | nz a => exact ⟨node 1 (ofTerm a) nil nil, by simp [basic,key,x]⟩
  | inj a b => exact ⟨node 2 (ofTerm a) (ofTerm b) nil, by simp [basic,key,x,y]⟩
  | add0 a => exact ⟨node 3 (ofTerm a) nil nil, by simp [basic,key,x]⟩
  | addS a b => exact ⟨node 4 (ofTerm a) (ofTerm b) nil, by simp [basic,key,x,y]⟩
  | mul0 a => exact ⟨node 5 (ofTerm a) nil nil, by simp [basic,key,x]⟩
  | mulS a b => exact ⟨node 6 (ofTerm a) (ofTerm b) nil, by simp [basic,key,x,y]⟩
  | pow0 a => exact ⟨node 7 (ofTerm a) nil nil, by simp [basic,key,x]⟩
  | powS a b => exact ⟨node 8 (ofTerm a) (ofTerm b) nil, by simp [basic,key,x,y]⟩
  | ldef a b => exact ⟨node 9 (ofTerm a) (ofTerm b) nil, by simp [basic,key,x,y]⟩
  | induction q => exact ⟨node 10 (ofForm q) nil nil, by simp [basic,key,x]⟩

def check : Tree → {n : Nat} → Context n → Form n → Bool
  | nil, _, _, p => decide (p = .eq (.num 0) (.num 0))
  | node 0 _ _ _, _, Γ, p => decide (p ∈ Γ)
  | node 1 u _ _, _, _, p => decide (p = (basic u).val)
  | node 2 u a _, _, Γ, p => decide (∀ q ∈ u.ctx, q ∈ Γ) && check a u.ctx p
  | node 3 u a _, _, Γ, p =>
    decide (p = .imp u.x.form u.y.form) && check a (u.x.form :: Γ) u.y.form
  | node 4 u a b, _, Γ, p => check a Γ (.imp u.form p) && check b Γ u.form
  | node 5 u a b, _, Γ, p =>
    decide (p = .and u.x.form u.y.form) && (check a Γ u.x.form && check b Γ u.y.form)
  | node 6 u a _, _, Γ, p => check a Γ (.and p u.form)
  | node 7 u a _, _, Γ, p => check a Γ (.and u.form p)
  | node 8 u a b, _, Γ, p =>
    check a (.neg p :: Γ) u.form && check b (.neg p :: Γ) (.neg u.form)
  | node 9 u a b, _, Γ, p =>
    decide (p = .neg u.x.form) &&
      (check a (u.x.form :: Γ) u.y.form && check b (u.x.form :: Γ) (.neg u.y.form))
  | node 10 u a _, _, Γ, p => decide (p = .all u.form) && check a (raiseCtx Γ) u.form
  | node 11 u a _, _, Γ, p =>
    decide (p = u.x.form.inst u.y.term) && check a Γ (.all u.x.form)
  | node 12 u a _, m+1, Γ, p =>
    decide (Γ = raiseCtx (u.ctx (n := m))) && check a u.ctx (.all p)
  | node 13 u a _, _, Γ, p =>
    decide (p = .ex u.x.form) && check a Γ (u.x.form.inst u.y.term)
  | node 14 u a b, _, Γ, p =>
    check a Γ (.ex u.form) && check b (u.form :: raiseCtx Γ) p.lift
  | node 15 u _ _, _, _, p => decide (p = .eq u.term u.term)
  | node 16 u a b, _, Γ, p =>
    decide (p = u.x.form.inst u.z.term) &&
      (check a Γ (.eq u.y.term u.z.term) && check b Γ (u.x.form.inst u.y.term))
  | _, _, _, _ => false

theorem sound {d : Tree} (ok : check d Γ p = true) : Proof Γ p := by
  fun_induction check d Γ p
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  · rw [ok]; exact .refl _
  · exact .hyp ok
  · rw [ok]; exact .base (basic _).property
  · rename_i ih
    exact .weak (ih ok.2) ok.1
  · rename_i ih
    rw [ok.1]; exact .intro (ih ok.2)
  · rename_i ia ib
    exact .mp (ia ok.1) (ib ok.2)
  · rename_i ia ib
    rw [ok.1]; exact .pair (ia ok.2.1) (ib ok.2.2)
  · rename_i ih
    exact .fst (ih ok)
  · rename_i ih
    exact .snd (ih ok)
  · rename_i ia ib
    exact .reductio (ia ok.1) (ib ok.2)
  · rename_i ia ib
    rw [ok.1]; exact .negI (ia ok.2.1) (ib ok.2.2)
  · rename_i ih
    rw [ok.1]; exact .gen (ih ok.2)
  · rename_i ih
    rw [ok.1]; exact .spec (ih ok.2) _
  · rename_i ih
    rw [ok.1]; exact .fresh (ih ok.2)
  · rename_i u a _ _ _ ih
    rw [ok.1]; exact .exI u.y.term (ih ok.2)
  · rename_i ia ib
    exact .exE (ia ok.1) (ib ok.2)
  · rw [ok]; exact .refl _
  · rename_i u a b _ _ ia ib
    rw [ok.1]; exact .replace u.x.form (ia ok.2.1) (ib ok.2.2)
  · contradiction

theorem complete (h : Proof Γ p) : ∃ d, check d Γ p = true := by
  induction h with
  | hyp h => exact ⟨node 0 nil nil nil, by simp [check,h]⟩
  | base h =>
    obtain ⟨u,hu⟩ := basic_complete h
    exact ⟨node 1 u nil nil, by simp [check,hu]⟩
  | @weak n Γ Δ p _ sub ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 2 (ofCtx Γ) a nil, by simpa [check,ha] using sub⟩
  | @intro n Γ p q _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 3 (triple (ofForm p) (ofForm q) nil) a nil, by simp [check,triple,x,y,ha]⟩
  | @mp n Γ p q _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 4 (ofForm p) a b, by simp [check,ha,hb]⟩
  | @pair n Γ p q _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 5 (triple (ofForm p) (ofForm q) nil) a b, by simp [check,triple,x,y,ha,hb]⟩
  | @fst n Γ p q _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 6 (ofForm q) a nil, by simp [check,ha]⟩
  | @snd n Γ p q _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 7 (ofForm p) a nil, by simp [check,ha]⟩
  | @reductio n Γ p q _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 8 (ofForm q) a b, by simp [check,ha,hb]⟩
  | @negI n Γ p q _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 9 (triple (ofForm p) (ofForm q) nil) a b, by simp [check,triple,x,y,ha,hb]⟩
  | @gen n Γ p _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 10 (ofForm p) a nil, by simp [check,ha]⟩
  | @spec n Γ p _ t ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 11 (triple (ofForm p) (ofTerm t) nil) a nil, by simp [check,triple,x,y,ha]⟩
  | @fresh n Γ p _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 12 (ofCtx Γ) a nil, by simp [check,ha]⟩
  | @exI n Γ p t _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨node 13 (triple (ofForm p) (ofTerm t) nil) a nil, by simp [check,triple,x,y,ha]⟩
  | @exE n Γ p q _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 14 (ofForm p) a b, by simp [check,ha,hb]⟩
  | refl t => exact ⟨node 15 (ofTerm t) nil nil, by simp [check]⟩
  | @replace n Γ p t u _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    exact ⟨node 16 (triple (ofForm p) (ofTerm t) (ofTerm u)) a b,
      by simp [check,triple,x,y,z,ha,hb]⟩

theorem pa_iff (p : Form 0) : PA p ↔ ∃ k, check (decode k) [] p = true := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := complete h
    exact ⟨d.push 0, by rw [decode_push,hd]⟩
  · rintro ⟨_,h⟩
    exact sound h

#print axioms sound
#print axioms complete
#print axioms pa_iff
end LTF.GROWTH.LocalTrial.Search
