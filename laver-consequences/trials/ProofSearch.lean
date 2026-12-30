import ProofCheck

/-! Unbounded search by increasing code. The existence proof is used only
for termination. The returned numeral and proof tree are executable data. -/
namespace LTF.GROWTH.LocalTrial.Search
open Laver.Arith (Form PA)
open LTF.B (cons hd tl)

private structure Cursor (test : Nat → Bool) (_hit : ∃ k, test k = true) where
  pos : Nat
  past : ∀ j, j < pos → test j = false

private instance {test : Nat → Bool} {hit : ∃ k, test k = true} :
    WellFoundedRelation (Cursor test hit) where
  rel a b := a.pos = b.pos + 1
  wf := by
    obtain ⟨k,hk⟩ := hit
    have bound (c : Cursor test ⟨k,hk⟩) : c.pos ≤ k := by
      apply Nat.le_of_not_lt
      intro lt
      exact Bool.noConfusion (hk.symm.trans (c.past k lt))
    apply WellFounded.intro
    intro c
    generalize e : k - c.pos = d
    induction d generalizing c with
    | zero =>
      constructor
      intro c' step
      have := bound c'
      change c'.pos = c.pos + 1 at step
      omega
    | succ d ih =>
      constructor
      intro c' step
      change c'.pos = c.pos + 1 at step
      exact ih _ (by omega)

private def walk {test : Nat → Bool} {hit : ∃ k, test k = true} (c : Cursor test hit) :
    {k : Nat // test k = true ∧ ∀ j, j < k → test j = false} :=
  if h : test c.pos = true then ⟨c.pos,h,c.past⟩
  else
    walk (hit := hit) ⟨c.pos+1,by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
      · exact c.past _ lt
      · exact eq.symm ▸ Bool.eq_false_iff.mpr h⟩
termination_by c
decreasing_by done

def least (test : Nat → Bool) (hit : ∃ k, test k = true) :
    {k : Nat // test k = true ∧ ∀ j, j < k → test j = false} :=
  walk (hit := hit) ⟨0,by intro j; omega⟩

/-- Candidate k describes the pair (index, derivation). -/
def accepts (family : Nat → Form 0) (k : Nat) : Bool :=
  check (Tree.decode (tl k)) [] (family (hd k))

theorem hits_iff (family : Nat → Form 0) :
    (∃ k, accepts family k = true) ↔ ∃ i, PA (family i) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨hd k,sound h⟩
  · rintro ⟨i,h⟩
    obtain ⟨d,hd⟩ := (pa_iff _).mp h
    exact ⟨cons i d, by simpa [accepts] using hd⟩

/-- A successful search retains the code, so the proof can be checked
independently. Minimality refers to the code. -/
structure Found (family : Nat → Form 0) where
  code : Nat
  hit : accepts family code = true
  earlier : ∀ j, j < code → accepts family j = false

variable {family : Nat → Form 0}

def Found.index (r : Found family) := hd r.code
def Found.tree (r : Found family) := Tree.decode (tl r.code)

theorem Found.checked (r : Found family) : check r.tree [] (family r.index) = true := r.hit
theorem Found.proved (r : Found family) : PA (family r.index) := sound r.checked

def find (family : Nat → Form 0) (existsPA : ∃ i, PA (family i)) : Found family :=
  let hit := (hits_iff family).mpr existsPA
  let r := least _ hit
  ⟨r.val,r.property.1,r.property.2⟩

-- An executable test. The first four candidates fail, then index two
-- gives a proof of 0 = 0. Also check introduction, discharge and rejection.
private def sample (i : Nat) : Form 0 := .eq (.num (i-2)) (.num (2-i))
#guard (find sample ⟨2,Laver.Arith.Proof.refl (.num 0)⟩).code == 4
#guard check (.node 3 .nil (.node 0 .nil .nil .nil) .nil) [] (.imp (sample 2) (sample 2))
#guard !check (.node 0 .nil .nil .nil) [] (sample 2)

#print axioms hits_iff
#print axioms find
#print axioms Found.proved
end LTF.GROWTH.LocalTrial.Search
