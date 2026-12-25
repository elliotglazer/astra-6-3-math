import Twist

/-! The same set of successful twist counts for every width at least two. -/
namespace Laver.Dynamics.Braid
variable {s : Nat}

def Ordered (p : Pair s) : Prop := crit p.1 ≤ crit p.2

theorem rises {a b : A s} (hab : crit a ≤ crit b) (ha : crit a < s) :
    crit a < crit (row a b) := by
  change v s a.val < v s (table s a.val b.val)
  rw [act_spec]
  exact Nat.lt_of_lt_of_le (act_moves ha) (act_mono hab)

theorem stays {p : Pair s} (h : Ordered p) :
    crit (turn p).1 = crit p.1 ∧ Ordered (turn p) := by
  obtain ⟨a,b⟩ := p
  change crit a ≤ crit b at h
  change crit (row (row a b) a) = crit a ∧ crit (row (row a b) a) ≤ crit (row a b)
  have he : crit (row (row a b) a) = act s (row a b).val (crit a) := act_spec ..
  by_cases ha : crit a < s
  · have lt := rises h ha
    rw [he, act_fix_below s (row a b).val _ lt]
    exact ⟨rfl,Nat.le_of_lt lt⟩
  have := v_le s a.val
  have := v_le s b.val
  have ac : crit a = s := by unfold crit at *; omega
  have bc : crit b = s := by unfold crit at *; omega
  rw [(top _).mp ac, (top _).mp bc, act_id, act_id]
  exact ⟨rfl,Nat.le_refl _⟩

theorem still_ordered {p : Pair s} (h : Ordered p) (t : Nat) : Ordered (turns t p) := by
  induction t generalizing p with
  | zero => exact h
  | succ t ih => exact ih (stays h).2

theorem earliest (xs : List (A s)) (hne : xs ≠ []) :
    ∃ l a r, xs = l ++ a :: r ∧ (∀ x ∈ l, crit a < crit x) ∧ (∀ x ∈ r, crit a ≤ crit x) := by
  induction xs with
  | nil => contradiction
  | cons c xs ih =>
    by_cases e : xs = []
    · subst xs; exact ⟨[],c,[],rfl,by simp,by simp⟩
    obtain ⟨l,a,r,h,hl,hr⟩ := ih e
    subst xs
    by_cases hc : crit c ≤ crit a
    · refine ⟨[],c,_,rfl,by simp,?_⟩
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact Nat.le_trans hc (Nat.le_of_lt (hl _ hx))
      · exact hc
      · exact Nat.le_trans hc (hr _ hx)
    · refine ⟨c::l,a,r,rfl,?_,hr⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hl _ hx

theorem choose_pair (xs : List (A s)) (hne : xs ≠ []) :
    ∃ l a r, xs = l ++ a :: r ∧ Ordered (pair l a r) := by
  obtain ⟨l,a,r,e,hl,hr⟩ := earliest xs hne
  refine ⟨l,a,r,e,?_⟩
  have le : crit a ≤ s := v_le ..
  have h : crit a ≤ crit (prod (l++r)) := by
    apply (le_prod le _).mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact Nat.le_of_lt (hl _ hx)
    · exact hr _ hx
  change v s (table s (prod l).val a.val) ≤ _
  rw [act_spec]
  change act s (prod l).val (crit a) ≤ crit (prod (l++r))
  by_cases ha : crit a < s
  · have lt : crit a < crit (prod l) := (le_prod ha l).mpr hl
    rw [act_fix_below s (prod l).val _ lt]
    exact h
  exact Nat.le_trans (act_le ..) (by omega)

def live (xs : List (A s)) := xs.filter (fun x => decide (x ≠ nilColor s))
def Sparse (xs : List (A s)) : Prop := (live xs).length ≤ 1

theorem empty_live (xs : List (A s)) : live xs = [] ↔ prod xs = nilColor s := by
  simp [live, List.filter_eq_nil_iff, prod_zero]

theorem sparse_of_pair (u : List (A s)) (b : A s) (w : List (A s))
    (h : (pair u b w).2 = nilColor s) : Sparse (u ++ b :: w) := by
  have e := (empty_live (u++w)).mpr h
  simp only [live, List.filter_append, List.append_eq_nil_iff] at e
  simp only [Sparse, live, List.filter_append, List.filter_cons, e.1, e.2, List.nil_append]
  split <;> simp

def OrderedDone (s t : Nat) := ∀ p : Pair s, Ordered p → (turns t p).2 = nilColor s
def Done (s n t : Nat) := ∀ xs : List (A s), xs.length = n → Sparse (passes (n*t) xs)

theorem width_independent (s n t : Nat) : Done s (n+2) t ↔ OrderedDone s t := by
  constructor
  · intro hd p hp
    let r := p.2 :: List.replicate n (nilColor s)
    have pe : pair [] p.1 r = p := by
      have e : prod (List.replicate n (nilColor s)) = nilColor s :=
        (prod_zero _).mpr (by simp)
      simp [pair, r, prod, e, act_id, right_id]
    obtain ⟨u,b,w,eq,hu,_,ep⟩ := reduction [] p.1 r t
    have : u = [] := List.eq_nil_of_length_eq_zero hu
    subst u
    have len : ([] : List (A s)).length+1+r.length = n+2 := by simp [r]; omega
    rw [len, List.nil_append, List.nil_append] at eq
    rw [pe] at ep
    have ho := still_ordered hp t
    rw [← ep] at ho ⊢
    simp only [Ordered, pair, List.nil_append, prod, act_id] at ho ⊢
    by_cases hb : b = nilColor s
    · rw [hb, (top _).mpr rfl] at ho
      exact (top _).mp (Nat.le_antisymm (v_le ..) ho)
    have hs := hd (p.1 :: r) (by simp [r])
    rw [eq] at hs
    apply (empty_live _).mp
    apply List.eq_nil_of_length_eq_zero
    simpa [Sparse, live, hb] using hs
  · intro hd xs hx
    obtain ⟨l,a,r,rfl,h⟩ := choose_pair xs (by intro e; simp [e] at hx)
    obtain ⟨u,b,w,eq,_,_,ep⟩ := reduction l a r t
    have len : l.length+1+r.length = n+2 := by simp at hx; omega
    rw [len] at eq
    rw [eq]
    exact sparse_of_pair u b w (ep ▸ hd _ h)

end Laver.Dynamics.Braid
