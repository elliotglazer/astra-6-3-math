import Period32.Marked
import Period32.Polish

/-! Automate marked comparisons. The right Polish mismatch suggests a
sequence of expansion addresses. Soundness uses only the final prefix
test, so the search has no termination or completeness obligation. -/
namespace Period32.Power.Marked
open Q5Bounds LDTerm
open private post mismatch hasPart from Period32.Polish

private def distribute (i : Nat) : LDTerm → List Nat
  | gen => []
  | app a b =>
    if i == (post (app a b)).length then []
    else 1 :: (distribute i a).map (fun j ↦ 2*j)

private def route : LDTerm → Nat → List Nat
  | gen, _ => []
  | app a b, i =>
    let m := (post a).length
    if i < m then (route a i).map (fun j ↦ 2*j)
    else if hasPart (i-m) b then distribute (i-m) b
    else (route b (i-m)).map (fun j ↦ 2*j+1)

private def seek (n : Nat) : Nat → Marked → Marked → Bool
  | 0, _, _ => false
  | k+1, a, b =>
    let p := post a.tree
    let q := post b.tree
    let i := mismatch p q
    if i ≥ min p.length q.length then shortPrefix n a.tree b
    else if p[i]?.getD false then seek n k a (run b (route b.tree i))
    else seek n k (run a (route a.tree i)) b

private theorem seek_lt {n d k : Nat} {a b : Marked} (live : Live n d)
    (left : Good (tables d).mul ((tables d).numeral 1).val a)
    (right : Good (tables d).mul ((tables d).numeral 1).val b)
    (h : seek n k a b = true) : val d a.term < val d b.term := by
  induction k generalizing a b with
  | zero => cases h
  | succ k ih =>
    simp only [seek] at h
    split at h
    · have eq : val d a.tree = val d a.term := left.eval_tree
      rw [← eq]
      exact below_lt live right h
    split at h
    · simpa only [term_run] using ih left (right.run_ok (tables d).mul_distrib _) h
    · simpa only [term_run] using ih (left.run_ok (tables d).mul_distrib _) right h

def guided (n k : Nat) (a b : LDTerm) := seek n k (mark a) (mark b)

theorem guided_lt {n d k : Nat} {a b : LDTerm} (live : Live n d)
    (h : guided n k a b = true) : val d a < val d b := by
  simpa only [term_mark] using seek_lt (k:=k) live (good_mark _ _ a) (good_mark _ _ b) h

end Period32.Power.Marked
