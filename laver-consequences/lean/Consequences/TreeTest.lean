import Consequences.FiniteTests

/-! Executable tests for the exact meet embedding and bad-sequence levels. -/
namespace Consequences.Forest
open FiniteTests

variable {n : Nat}

private def paths : Nat → Tree n → List Addr
  | 0, _ => []
  | fuel+1, t => [] :: (List.finRange (kids t).length).flatMap fun i ↦
      (paths fuel (kids t)[i.val]).map (i.val :: ·)

private theorem child_bound (t : Tree n) {k} (le : nodes t ≤ k+1)
    (i : Fin (kids t).length) : nodes (kids t)[i.val] ≤ k := by
  have h := child_lt (List.getElem_mem (l := kids t) i.isLt)
  cases t
  simp only [nodes] at le
  exact Nat.le_trans h (Nat.le_of_succ_le_succ le)

private theorem paths_spec (t : Tree n) {k} (le : nodes t ≤ k) (x : Addr) :
    x ∈ paths k t ↔ Vertex t x := by
  induction k generalizing t x with
  | zero => cases t; simp [nodes] at le
  | succ k ih =>
    cases x with
    | nil => simp [paths,Vertex,label]
    | cons j p =>
      simp only [paths,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨i,_,q,h,e⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simpa only [Vertex,label,List.getElem?_eq_getElem i.isLt,Option.bind_some] using
          (ih _ (child_bound t le i) q).mp h
      intro h
      cases e : (kids t)[j]? with
      | none => simp [Vertex,label,e] at h
      | some u =>
        obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp e
        let i : Fin (kids t).length := ⟨j,hj⟩
        refine ⟨i,List.mem_finRange _,p,(ih _ (child_bound t le i) p).mpr ?_,rfl⟩
        simpa [Vertex,label,e,i] using h

def vertices (t : Tree n) := paths (nodes t) t

theorem mem_vertices {t : Tree n} {x} : x ∈ vertices t ↔ Vertex t x :=
  paths_spec t (Nat.le_refl _) x

private theorem meet_vertex {t : Tree n} {x : Addr} (hx : Vertex t x) (y) :
    Vertex t (meet x y) := by
  induction x generalizing t y with
  | nil => exact hx
  | cons i p ih =>
    cases y with
    | nil => simp [meet,Vertex,label]
    | cons j q =>
      by_cases eq : i = j
      · subst j
        cases e : (kids t)[i]? with
        | none => simp [Vertex,label,e] at hx
        | some u =>
          have h : Vertex u p := by simpa [Vertex,label,e] using hx
          simpa [meet,Vertex,label,e] using ih h q
      simp [meet,eq,Vertex,label]

def embeddingTest (t u : Tree n) : Bool :=
  let v := vertices t
  (maps [] (fun _ ↦ vertices u) v).any fun f ↦
    v.all fun x ↦ decide (label u (f x) = label t x) &&
      v.all fun y ↦ decide ((f x = f y → x = y) ∧ f (meet x y) = meet (f x) (f y))

theorem embeddingTest_spec (t u : Tree n) : embeddingTest t u = true ↔ Emb t u := by
  simp only [embeddingTest,List.any_eq_true,List.all_eq_true,mem_vertices,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨f,_,ok⟩
    exact ⟨f,fun x h ↦ (ok x h).1,fun x y h ↦ (ok x h).2 y⟩
  rintro ⟨f,h,good⟩
  obtain ⟨g,mem,eq⟩ := covers [] (choices := fun _ ↦ vertices u) (vertices t) f (by
    intro x hx
    have v := mem_vertices.mp hx
    apply mem_vertices.mpr
    unfold Vertex
    rw [h x v]
    exact v)
  have same (x) (hx : Vertex t x) := eq x (mem_vertices.mpr hx)
  refine ⟨g,mem,fun x hx ↦ ⟨by rw [same x hx,h x hx],fun y hy ↦ ?_⟩⟩
  rw [same x hx,same y hy,same _ (meet_vertex hx y)]
  exact good x y hx hy

/-- Each assignment is checked against
the actual size restriction as well as the absence of forward embeddings. -/
def levelTest : Nat → Nat → Bool
  | 0, k => decide (k = 0)
  | n+1, k =>
    let indices := List.finRange k
    (maps (Tree.node (0 : Fin (n+1)) []) (fun i : Fin k ↦ trees (n+1) (i.val+1)) indices).any
      fun f ↦ indices.all fun i ↦ decide (nodes (f i) ≤ i.val+1) &&
        indices.all fun j ↦ !(decide (i.val < j.val) && embeddingTest (f i) (f j))

theorem levelTest_spec (n k : Nat) : levelTest n k = true ↔ Level n k := by
  cases n with
  | zero =>
    simp only [levelTest,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0,fun i ↦ Fin.elim0 i,fun i ↦ Fin.elim0 i⟩
    rintro ⟨f,_⟩
    exact Nat.eq_zero_of_not_pos fun pos ↦ Fin.elim0 (root (f ⟨0,pos⟩))
  | succ n =>
    simp only [levelTest,List.any_eq_true,List.all_eq_true,List.mem_finRange,
      forall_const,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      embeddingTest_spec,not_and]
    constructor
    · rintro ⟨f,_,good⟩
      exact ⟨f,fun i ↦ (good i).1,fun i ↦ (good i).2⟩
    rintro ⟨f,size,bad⟩
    obtain ⟨g,mem,eq⟩ := covers (Tree.node (0 : Fin (n+1)) [])
      (choices := fun i : Fin k ↦ trees (n+1) (i.val+1)) (List.finRange k) f
      (fun i _ ↦ enumerated _ (size i))
    have e : g = f := funext fun i ↦ eq i (List.mem_finRange _)
    subst g
    exact ⟨f,mem,fun i ↦ ⟨size i,bad i⟩⟩

end Consequences.Forest
