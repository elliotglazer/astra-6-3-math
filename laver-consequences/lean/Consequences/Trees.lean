import Consequences.Kruskal

/-! The exact extremum defining Friedman's TREE. -/
namespace Consequences.Forest
open Compactness

/-- Retain only child lists that fit the total vertex budget. -/
private def lists {n : Nat} (xs : List (Tree n)) : Nat → List (List (Tree n))
  | 0 => [[]]
  | k+1 =>
    let tails := lists xs k
    [] :: xs.flatMap fun x ↦
      (tails.filter fun ys ↦ decide (nodes x + (ys.map nodes).sum ≤ k+1)).map (x :: ·)

private theorem lists_mem {n : Nat} {xs ys : List (Tree n)} {k : Nat}
    (le : (ys.map nodes).sum ≤ k) (sub : ∀ y ∈ ys, y ∈ xs) : ys ∈ lists xs k := by
  induction k generalizing ys with
  | zero =>
    cases ys with
    | nil => simp [lists]
    | cons y ys => cases y; simp [nodes] at le
  | succ k ih =>
    cases ys with
    | nil => simp [lists]
    | cons y ys =>
      simp only [List.map_cons,List.sum_cons] at le
      have pos : 0 < nodes y := by cases y; simp [nodes]
      simp only [lists,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_filter,
        decide_eq_true_eq]
      refine Or.inr ⟨y,sub _ (by simp),ys,⟨ih (by omega) ?_,le⟩,rfl⟩
      exact fun z hz ↦ sub z (List.mem_cons_of_mem _ hz)

def trees (n : Nat) : Nat → List (Tree n)
  | 0 => []
  | k+1 => (List.finRange n).flatMap fun a ↦ (lists (trees n k) k).map (.node a)

variable {n k : Nat}

theorem enumerated (t : Tree n) (le : nodes t ≤ k) : t ∈ trees n k := by
  induction k generalizing t with
  | zero => cases t; simp [nodes] at le
  | succ k ih =>
    cases t with
    | node a xs =>
      rw [nodes] at le
      have l : (xs.map nodes).sum ≤ k := Nat.le_of_succ_le_succ le
      rw [trees]
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
      exact lists_mem l fun x h ↦ ih x (Nat.le_trans (child_lt h) l)

private theorem stable {α : Type} (l : List α) (f : Nat → α) {P : Nat → Prop}
    (often : Often P) (mem : ∀ n, P n → f n ∈ l) :
    ∃ Q, Often Q ∧ (∀ n, Q n → P n) ∧ ∀ m n, Q m → Q n → f m = f n := by
  induction l generalizing P with
  | nil =>
    obtain ⟨i,_,h⟩ := often 0
    exact (List.not_mem_nil (mem i h)).elim
  | cons a xs ih =>
    by_cases ha : Often (fun n ↦ P n ∧ f n = a)
    · exact ⟨_,ha,fun _ h ↦ h.1,fun _ _ h g ↦ h.2.trans g.2.symm⟩
    obtain ⟨Q,o,s,c⟩ := ih (often.without (Q := fun n ↦ f n = a) ha)
      (fun i h ↦ (List.mem_cons.mp (mem i h.1)).resolve_left h.2)
    exact ⟨Q,o,fun i h ↦ (s i h).1,c⟩

def Level (n k : Nat) :=
  ∃ x : Fin k → Tree n, (∀ i, nodes (x i) ≤ i.val+1) ∧
    ∀ i j, i.val < j.val → ¬ Emb (x i) (x j)

theorem truncate {l : Nat} (h : Level n k) (le : l ≤ k) : Level n l := by
  obtain ⟨x,bad,anti⟩ := h
  let f (i : Fin l) : Fin k := ⟨i.val,by omega⟩
  exact ⟨fun i ↦ x (f i),fun i ↦ bad (f i),fun i j ↦ anti (f i) (f j)⟩

theorem firstEmpty (n : Nat) : ∃ m, ¬ Level n m := by
  apply Classical.byContradiction
  intro no
  have all (k) : Level n k := Classical.byContradiction fun h ↦ no ⟨k,h⟩
  let y k := Classical.choose (all k)
  let x (k i) := if h : i < k then y k ⟨i,h⟩ else y 1 ⟨0,by decide⟩
  have cover (k i) (lt : i < k) : x k i ∈ trees n (i+1) := by
    apply enumerated
    simp only [x,dite_eq_left lt]
    exact (Classical.choose_spec (all k)).1 ⟨i,lt⟩
  obtain ⟨f,common⟩ := diagonalOf x (fun i _ hp hi ↦
    stable (trees n (i+1)) (fun k ↦ x k i) hp (fun k h ↦ cover k i (hi k h)))
  obtain ⟨i,j,lt,h⟩ := kruskal f
  obtain ⟨k,jk,a,b⟩ := common _ _ lt
  have ik := Nat.lt_trans lt jk
  rw [a,b] at h
  simp only [x,dite_eq_left ik,dite_eq_left jk] at h
  exact (Classical.choose_spec (all k)).2 ⟨i,ik⟩ ⟨j,jk⟩ lt h

def Result (n l : Nat) := Level n l ∧ ¬ Level n (l+1)

theorem exists_result (n : Nat) : ∃ l, Result n l := by
  obtain ⟨k,absent,min⟩ := least (firstEmpty n)
  cases k with
  | zero => exact (absent ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩).elim
  | succ l => exact ⟨l,Classical.byContradiction (fun h ↦ Nat.not_succ_le_self l (min l h)),absent⟩

noncomputable def TREE (n : Nat) := Classical.choose (exists_result n)

theorem spec (n) : Result n (TREE n) := Classical.choose_spec (exists_result n)

theorem Result.maximal (r : Result n k) {l} (h : Level n l) : l ≤ k :=
  Nat.le_of_not_gt fun lt ↦ r.2 (truncate h lt)

theorem Result.eq (r : Result n k) : k = TREE n :=
  Nat.le_antisymm ((spec n).maximal r.1) (r.maximal (spec n).1)

theorem lower (n) : n ≤ TREE n := by
  apply (spec n).maximal
  refine ⟨fun i ↦ .node i [],fun i ↦ by simp [nodes],?_⟩
  rintro i j lt ⟨f,color,_⟩
  have h := color [] (by simp [Vertex,label])
  cases e : f [] with
  | nil =>
    rw [e] at h
    have eq : j = i := Option.some.inj h
    omega
  | cons a p => simp [e,label,kids] at h

theorem zero : TREE 0 = 0 := by
  have h := (spec 0).1
  obtain ⟨x,_⟩ := h
  apply Nat.eq_zero_of_not_pos
  exact fun pos ↦ Fin.elim0 (root (x ⟨0,pos⟩))

end Consequences.Forest
