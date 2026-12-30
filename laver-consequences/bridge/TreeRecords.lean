import Digits

/-! Number vertices with the root at zero. Splitting off the first child
gives two smaller records. Cross meets are the root. -/
namespace Consequences.TreeRecords
open Forest SearchTrace Digits

structure Data where
  size : Nat
  col : Nat → Nat
  inf : Nat → Nat → Nat

variable {n d : Nat} {t u : Tree n} {a b c : Data}

structure Index (a : Data) (t : Tree n) where
  v : Nat → Addr
  size : a.size = nodes t
  root : v 0 = []
  valid : ∀ i, i < a.size → Vertex t (v i)
  color : ∀ i, i < a.size → (label t (v i)).map Fin.val = some (a.col i)
  onto : ∀ x, Vertex t x → ∃ i, i < a.size ∧ v i = x
  inj : ∀ i j, i < a.size → j < a.size → v i = v j → i = j
  inf : ∀ i j, i < a.size → j < a.size →
    a.inf i j < a.size ∧ v (a.inf i j) = meet (v i) (v j)

theorem Index.pos (h : Index a t) : 0 < a.size := by
  rw [h.size]
  cases t; simp [nodes]

def Leaf (n : Nat) (a : Data) :=
  a.size = 1 ∧ a.col 0 < n ∧ a.inf 0 0 = 0

def Fork (a b c : Data) :=
  c.size = a.size + b.size ∧
  (∀ i, i < a.size → c.col i = a.col i ∧
    (∀ j, j < a.size → c.inf i j = a.inf i j) ∧
    (∀ j, j < b.size → c.inf i (a.size+j) = 0 ∧ c.inf (a.size+j) i = 0)) ∧
  (∀ i, i < b.size → c.col (a.size+i) = b.col i ∧
    ∀ j, j < b.size → c.inf (a.size+i) (a.size+j) = a.size + b.inf i j)

def leafIndex (h : Leaf n a) : Index a (.node (⟨a.col 0,h.2.1⟩ : Fin n) []) where
  v _ := []
  size := by simpa only [nodes,List.map_nil,List.sum_nil] using h.1
  root := rfl
  valid _ _ := by simp [Vertex,label]
  color i hi := by
    have := h.1
    have : i = 0 := by omega
    subst i; rfl
  onto x hx := by
    cases x with
    | nil => exact ⟨0,by rw [h.1]; decide,rfl⟩
    | cons => simp [Vertex,label,kids] at hx
  inj i j hi hj _ := by have := h.1; omega
  inf i j hi hj := by
    have := h.1
    have e : i = 0 := by omega
    have f : j = 0 := by omega
    subst i j
    exact ⟨by rw [h.2.2,h.1]; decide,rfl⟩

def attach : Tree n → Tree n → Tree n
  | .node r xs, y => .node r (y::xs)

private def shift : Addr → Addr
  | [] => []
  | i::x => (i+1)::x

private theorem shift_label (t u : Tree n) (x) :
    label (attach t u) (shift x) = label t x := by
  cases t; cases x <;> rfl

private theorem child_label (t u : Tree n) (x) :
    label (attach t u) (0::x) = label u x := by cases t; rfl

private theorem shift_inj (x y) (h : shift x = shift y) : x = y := by
  cases x <;> cases y <;> simp_all [shift]

private theorem distinct (x y) : shift x ≠ 0::y := by cases x <;> simp [shift]

private theorem shift_meet (x y) : shift (meet x y) = meet (shift x) (shift y) := by
  cases x <;> cases y <;> simp [shift,meet]
  rename_i i p j q
  by_cases e : i = j <;> simp [e]

def forkIndex (l : Index a t) (r : Index b u) (h : Fork a b c) :
    Index c (attach t u) where
  v i := if i < a.size then shift (l.v i) else 0 :: r.v (i-a.size)
  size := by
    rw [h.1,l.size,r.size]
    cases t
    simp only [nodes,attach,List.map_cons,List.sum_cons]
    omega
  root := by simp [l.pos,l.root,shift]
  valid i hi := by
    have e := h.1
    unfold Vertex
    split
    next lt => rw [shift_label]; exact l.valid i lt
    next ge => rw [child_label]; exact r.valid _ (by omega)
  color i hi := by
    have e := h.1
    split
    next lt => rw [shift_label,l.color i lt,(h.2.1 i lt).1]
    next ge =>
      have lt : i-a.size < b.size := by omega
      rw [child_label,r.color _ lt]
      have g := (h.2.2 _ lt).1
      rw [Nat.add_sub_of_le (by omega : a.size ≤ i)] at g
      rw [g]
  onto x hx := by
    have e := h.1
    have left (y) (hy : Vertex (attach t u) (shift y)) := by
      unfold Vertex at hy
      rw [shift_label] at hy
      exact l.onto y hy
    cases x with
    | nil => exact ⟨0,by have := l.pos; omega,by simp [l.pos,l.root,shift]⟩
    | cons i xs =>
      cases i with
      | zero =>
        unfold Vertex at hx
        rw [child_label] at hx
        obtain ⟨j,hj,eq⟩ := r.onto xs hx
        exact ⟨a.size+j,by omega,by simp [eq]; omega⟩
      | succ i =>
        obtain ⟨j,hj,eq⟩ := left (i::xs) hx
        exact ⟨j,by omega,by simp [hj,eq,shift]⟩
  inj i j hi hj eq := by
    have e := h.1
    split at eq <;> split at eq
    · exact l.inj i j (by omega) (by omega) (shift_inj _ _ eq)
    · exact (distinct _ _ eq).elim
    · exact (distinct _ _ eq.symm).elim
    have := r.inj (i-a.size) (j-a.size) (by omega) (by omega) (List.cons.inj eq).2
    omega
  inf i j hi hj := by
    have e := h.1
    by_cases li : i < a.size
    · by_cases lj : j < a.size
      · rw [(h.2.1 i li).2.1 j lj]
        obtain ⟨lt,eq⟩ := l.inf i j li lj
        exact ⟨by omega,by simp [li,lj,lt,eq,shift_meet]⟩
      have eq := ((h.2.1 i li).2.2 (j-a.size) (by omega)).1
      rw [Nat.add_sub_of_le (by omega : a.size ≤ j)] at eq
      rw [eq]
      refine ⟨by omega,?_⟩
      simp only [ite_eq_left li,ite_eq_right lj,ite_eq_left l.pos,l.root]
      cases l.v i <;> simp [shift,meet]
    by_cases lj : j < a.size
    · have eq := ((h.2.1 j lj).2.2 (i-a.size) (by omega)).2
      rw [Nat.add_sub_of_le (by omega : a.size ≤ i)] at eq
      rw [eq]
      refine ⟨by omega,?_⟩
      simp only [ite_eq_right li,ite_eq_left lj,ite_eq_left l.pos,l.root]
      cases l.v j <;> simp [shift,meet]
    have ii : i-a.size < b.size := by omega
    have jj : j-a.size < b.size := by omega
    have eq := (h.2.2 _ ii).2 _ jj
    rw [Nat.add_sub_of_le (by omega : a.size ≤ i),Nat.add_sub_of_le (by omega : a.size ≤ j)] at eq
    obtain ⟨lt,me⟩ := r.inf _ _ ii jj
    rw [eq]
    exact ⟨by omega,by simp [li,lj,me,meet]; omega⟩

end Consequences.TreeRecords
