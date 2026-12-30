import Consequences.Minimal

/-! Rooted finite trees with labels in Fin n. A vertex is the sequence of child
indices on its path from the root. Its meet with another vertex is their longest
common prefix. Child indices address vertices but embeddings need not preserve order. -/

namespace Consequences.Forest
open Minimal
inductive Tree (n : Nat) where
  | node (root : Fin n) (children : List (Tree n))

variable {n : Nat}
abbrev Addr := List Nat

def root : Tree n → Fin n | .node a _ => a
def kids : Tree n → List (Tree n) | .node _ xs => xs
def nodes : Tree n → Nat | .node _ xs => (xs.map nodes).sum + 1

def label (t : Tree n) : Addr → Option (Fin n)
  | [] => some (root t)
  | i :: p => (kids t)[i]?.bind (fun u ↦ label u p)

def meet : Addr → Addr → Addr
  | i :: p, j :: q => if i = j then i :: meet p q else []
  | _, _ => []

def Vertex (t : Tree n) (x : Addr) := label t x ≠ none

/-- Only the restriction to vertices matters. The root may move. -/
def Emb (t u : Tree n) :=
  ∃ f : Addr → Addr, (∀ x, Vertex t x → label u (f x) = label t x) ∧
    ∀ x y, Vertex t x → Vertex t y →
      (f x = f y → x = y) ∧ f (meet x y) = meet (f x) (f y)

private structure MapOK (t u : Tree n) (f : Addr → Addr) : Prop where
  color : ∀ x, Vertex t x → label u (f x) = label t x
  inj : ∀ x y, f x = f y → x = y
  inf : ∀ x y, f (meet x y) = meet (f x) (f y)

private def Strong (t u : Tree n) := ∃ f, MapOK t u f

variable {t u v : Tree n}

private theorem descend (h : Strong t u) (hu : u ∈ kids v) : Strong t v := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hu
  refine ⟨fun x ↦ i :: f x,?_,?_,?_⟩
  · intro x hx
    simp [label,hi,hf.color x hx]
  · intro x y eq
    exact hf.inj _ _ (List.cons.inj eq).2
  · intro x y
    simp [meet,hf.inf]

private theorem join (a : root t = root u) (h : Sub Strong (kids t) (kids u)) :
    Strong t u := by
  obtain ⟨σ,inj,rel⟩ := h.matching
  have select (i : Nat) : ∃ f : Addr → Addr,
      (∀ x y, f x = f y → x = y) ∧ (∀ x y, f (meet x y) = meet (f x) (f y)) ∧
      ∀ p, Vertex t (i :: p) → label u (σ i :: f p) = label t (i :: p) := by
    cases e : (kids t)[i]? with
    | none =>
      exact ⟨id,fun _ _ h ↦ h,fun _ _ ↦ rfl,fun _ h ↦ by simp [Vertex,label,e] at h⟩
    | some x =>
      obtain ⟨y,ey,f,ok⟩ := rel _ _ e
      refine ⟨f,ok.inj,ok.inf,?_⟩
      intro p hp
      simp [Vertex,label,e] at hp
      simp [label,ey,e,ok.color p hp]
  let F i := Classical.choose (select i)
  let g : Addr → Addr | [] => [] | i :: p => σ i :: F i p
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    cases x with
    | nil => exact congrArg some a.symm
    | cons i p => exact (Classical.choose_spec (select i)).2.2 p hx
  · intro x y eq
    cases x <;> cases y <;> simp only [g,List.cons.injEq,reduceCtorEq] at eq ⊢
    all_goals try contradiction
    all_goals try rfl
    rename_i i p j q
    have e := inj _ _ eq.1
    subst j
    exact ⟨rfl,(Classical.choose_spec (select i)).1 _ _ eq.2⟩
  · intro x y
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    rename_i i p j q
    by_cases e : i = j
    · subst j
      simp [meet,g,F,(Classical.choose_spec (select i)).2.1]
    · have ne : σ i ≠ σ j := fun h ↦ e (inj _ _ h)
      simp [meet,g,e,ne]

theorem child_lt {xs : List (Tree n)} (h : u ∈ xs) : nodes u ≤ (xs.map nodes).sum := by
  induction xs with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem kruskal (f : Nat → Tree n) : ∃ i j, i < j ∧ Emb (f i) (f j) := by
  have w : Wqo (fun _ : Tree n ↦ True) Strong := by
    apply Classical.byContradiction
    intro no
    obtain ⟨s,hs,sub⟩ := parts (P := fun _ : Tree n ↦ True) (R := Strong)
      nodes (fun x y ↦ x ∈ kids y)
      (fun _ _ _ _ ↦ trivial)
      (by rintro x ⟨a,xs⟩ h; rw [nodes]; exact Nat.lt_succ_of_le (child_lt h))
      (fun _ _ _ ↦ descend) no
    obtain ⟨i,j,lt,eq,rel⟩ := both (finite n) (words sub)
      (fun i ↦ root (s i)) (fun i ↦ kids (s i)) (fun _ ↦ trivial)
      (fun i _ hi ↦ ⟨i,hi⟩)
    exact hs.2 _ _ lt (join eq rel)
  obtain ⟨i,j,lt,g,hg⟩ := w f (fun _ ↦ trivial)
  exact ⟨i,j,lt,g,hg.color,fun x y _ _ ↦ ⟨hg.inj x y,hg.inf x y⟩⟩

end Consequences.Forest
