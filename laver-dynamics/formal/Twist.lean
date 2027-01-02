import Products

/-! Track one distinguished strand, allowing any starting position. -/
namespace Laver.Dynamics.Braid
variable {s : Nat}

def passes : Nat → List (A s) → List (A s)
  | 0, xs => xs
  | n+1, xs => passes n (pass xs)

theorem passes_add (m n : Nat) (xs : List (A s)) :
    passes (m+n) xs = passes n (passes m xs) := by
  induction m generalizing xs with
  | zero => rw [Nat.zero_add, passes]
  | succ m ih => rw [Nat.succ_add, passes]; exact ih (pass xs)

abbrev Pair (s : Nat) := A s × A s

def crossing (p : Pair s) : Pair s := (row p.1 p.2, p.1)
def turn (p : Pair s) : Pair s := crossing (crossing p)
def turns : Nat → Pair s → Pair s
  | 0, p => p
  | t+1, p => turns t (turn p)

/-- First entry is the color the distinguished strand will have on reaching
the front. Second entry is the ordered product of the remaining strands. -/
def pair (l : List (A s)) (a : A s) (r : List (A s)) : Pair s :=
  (row (prod l) a, prod (l ++ r))

theorem advance (l : List (A s)) (a : A s) (r : List (A s)) (k : Nat)
    (hk : k ≤ l.length) :
    ∃ u b w, passes k (l ++ a :: r) = u ++ b :: w ∧
      u.length+k = l.length ∧ w.length = r.length+k ∧ pair u b w = pair l a r := by
  induction k generalizing l a r with
  | zero => exact ⟨l,a,r,rfl,rfl,rfl,rfl⟩
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons c l =>
      obtain ⟨u,b,w,e,hu,hw,ep⟩ := ih (l.map (row c)) (row c a) (r.map (row c) ++ [c])
        (by simpa using hk)
      refine ⟨u,b,w,?_,?_,?_,ep.trans ?_⟩
      · simpa only [passes, List.cons_append, pass, List.map_append, List.map_cons,
          List.append_assoc] using e
      · simp only [List.length_map] at hu
        simp only [List.length_cons]; omega
      · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hw
        omega
      · apply Prod.ext
        · simp only [pair, prod_map, prod, nested]
          exact Fin.ext (ld ..).symm
        · simpa only [pair, List.cons_append, pass, List.map_append, List.append_assoc]
            using preserved (c :: (l ++ r))

theorem revolution (l : List (A s)) (a : A s) (r : List (A s)) :
    ∃ u b w, passes (l.length+1+r.length) (l ++ a :: r) = u ++ b :: w ∧
      u.length = l.length ∧ w.length = r.length ∧ pair u b w = turn (pair l a r) := by
  obtain ⟨v,c,z,ev,hv,hz,ep⟩ := advance l a r l.length (Nat.le_refl _)
  have : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst v
  simp only [List.nil_append] at ev
  obtain ⟨u,b,w,e,hu,hw,eq⟩ := advance (z.map (row c)) c [] r.length (by simp; omega)
  refine ⟨u,b,w,?_,?_,?_,eq.trans ?_⟩
  · rw [Nat.add_assoc, passes_add, ev, Nat.add_comm 1, passes, pass]
    exact e
  · rw [List.length_map] at hu
    omega
  · simpa using hw
  · rw [← ep]
    simp only [turn, crossing, pair, prod_map, prod, act_id, List.append_nil, List.nil_append]

theorem reduction (l : List (A s)) (a : A s) (r : List (A s)) (t : Nat) :
    ∃ u b w, passes ((l.length+1+r.length)*t) (l ++ a :: r) = u ++ b :: w ∧
      u.length = l.length ∧ w.length = r.length ∧ pair u b w = turns t (pair l a r) := by
  induction t generalizing l a r with
  | zero => exact ⟨l,a,r,by rw [Nat.mul_zero, passes],rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨v,c,z,ev,hv,hz,ep⟩ := revolution l a r
    obtain ⟨u,b,w,e,hu,hw,eq⟩ := ih v c z
    rw [hv,hz] at e
    refine ⟨u,b,w,?_,hu.trans hv,hw.trans hz,?_⟩
    · rw [Nat.mul_succ, Nat.add_comm (_ * t), passes_add, ev, e]
    · rw [eq, ep, turns]

end Laver.Dynamics.Braid
