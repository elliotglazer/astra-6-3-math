import TreeRecords

/-! Coding complete trees. A bounded set of records certifies all the
recursive decompositions needed for a bad sequence at a single level. -/
namespace Consequences.TreeRecords
open Forest Digits SearchTrace

def radix (n d : Nat) := n+d+1
def bound (n d : Nat) := room (radix n d) (1+d+d*d)
def get (n d c : Nat) : Data :=
  let read := digit c (radix n d)
  ⟨read 0,fun i ↦ read (1+i),fun i j ↦ read (1+d+(j+d*i))⟩

variable {n d k : Nat} {t u : Tree n} {a b c : Data}

theorem encodeData (h : Index a t) (le : a.size ≤ d) :
    ∃ w, w < bound n d ∧ (get n d w).size = a.size ∧
      (∀ i, i < a.size → (get n d w).col i = a.col i) ∧
      ∀ i j, i < a.size → j < a.size → (get n d w).inf i j = a.inf i j := by
  let f (s : Nat) :=
    if s = 0 then a.size else if s < 1+d then a.col (s-1)
    else a.inf ((s-(1+d))/d) ((s-(1+d))%d)
  have pos : 0 < radix n d := Nat.succ_pos _
  obtain ⟨w,lt,ok⟩ := encode (k := 1+d+d*d) pos (fun s ↦ f s % radix n d)
    (fun _ _ ↦ Nat.mod_lt _ pos)
  refine ⟨w,lt,?_,?_,?_⟩
  · change digit w _ 0 = _
    rw [ok _ (by omega)]
    simpa [f] using (Nat.mod_eq_of_lt (by unfold radix; omega : a.size < radix n d))
  · intro i hi
    have col : a.col i < n := by
      have eq := h.color i hi
      cases e : label t (h.v i) with
      | none => simp [e] at eq
      | some v =>
        simp [e] at eq
        rw [← eq]
        exact v.isLt
    change digit w _ (1+i) = _
    rw [ok _ (by omega)]
    simp [f,show 1+i < 1+d by omega, Nat.mod_eq_of_lt (show a.col i < radix n d by
      unfold radix; omega)]
  intro i j hi hj
  have z : j+d*i < d*d := by
    have e := Nat.mul_le_mul_left d (show i+1 ≤ d by omega)
    rw [Nat.mul_succ] at e
    omega
  change digit w _ (1+d+(j+d*i)) = _
  rw [ok _ (by omega)]
  have eq : f (1+d+(j+d*i)) = a.inf i j := by
    unfold f
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  rw [eq,Nat.mod_eq_of_lt (by have := (h.inf i j hi hj).1; unfold radix; omega)]

def combine (a b : Data) : Data :=
  ⟨a.size + b.size,
    fun i ↦ if i < a.size then a.col i else b.col (i-a.size),
    fun i j ↦ if i < a.size then if j < a.size then a.inf i j else 0
      else if j < a.size then 0 else a.size + b.inf (i-a.size) (j-a.size)⟩

theorem fork_combine (a b : Data) : Fork a b (combine a b) := by
  have lt (i : Nat) : ¬ a.size+i < a.size := by omega
  refine ⟨rfl,fun i hi ↦ ⟨?_,fun j hj ↦ ?_,fun j hj ↦ ?_⟩,fun i hi ↦ ⟨?_,fun j hj ↦ ?_⟩⟩
  all_goals simp [combine, *]

inductive Built (n d : Nat) : Nat → Prop
  | leaf {w} : Leaf n (get n d w) → Built n d w
  | fork {s t w} : s < bound n d → t < bound n d → Built n d s → Built n d t →
      Fork (get n d s) (get n d t) (get n d w) → Built n d w

theorem record (d : Nat) (t : Tree n) (le : nodes t ≤ d) :
    ∃ w, w < bound n d ∧ Built n d w ∧ Nonempty (Index (get n d w) t) := by
  cases t with
  | node v xs =>
    cases xs with
    | nil =>
      let a : Data := ⟨1,fun _ ↦ v.val,fun _ _ ↦ 0⟩
      have base : Leaf n a := ⟨rfl,v.isLt,rfl⟩
      obtain ⟨w,lt,size,col,inf⟩ := encodeData (d := d) (leafIndex base) (by
        simp [nodes] at le; exact le)
      have eq : (get n d w).col 0 = v.val := col 0 (Nat.zero_lt_one)
      have leaf : Leaf n (get n d w) :=
        ⟨size,eq.symm ▸ v.isLt,inf 0 0 Nat.zero_lt_one Nat.zero_lt_one⟩
      have e : (⟨(get n d w).col 0,leaf.2.1⟩ : Fin n) = v := Fin.ext eq
      refine ⟨w,lt,.leaf leaf,?_⟩
      exact e ▸ (show Nonempty (Index (get n d w) (.node ⟨_,leaf.2.1⟩ [])) from ⟨leafIndex leaf⟩)
    | cons y ys =>
      have pos : 0 < nodes y := by cases y; simp [nodes]
      have l : nodes (.node v ys) < nodes (.node v (y::ys)) := by
        simp only [nodes,List.map_cons,List.sum_cons]; omega
      have r : nodes y < nodes (.node v (y::ys)) := by
        simp only [nodes,List.map_cons,List.sum_cons]; omega
      obtain ⟨s,ls,bs,⟨hs⟩⟩ := record d (.node v ys) (Nat.le_trans (Nat.le_of_lt l) le)
      obtain ⟨z,lz,bz,⟨hz⟩⟩ := record d y (Nat.le_trans (Nat.le_of_lt r) le)
      let a := get n d s
      let b := get n d z
      have join := forkIndex hs hz (fork_combine a b)
      obtain ⟨w,lt,size,col,inf⟩ := encodeData join (by rw [join.size]; exact le)
      have f : Fork a b (get n d w) := by
        have h := fork_combine a b
        change (get n d w).size = a.size + b.size at size
        change ∀ i, i < a.size + b.size → _ at col
        change ∀ i j, i < a.size + b.size → j < a.size + b.size → _ at inf
        refine ⟨size,fun i hi ↦ ⟨(col i (by omega)).trans (h.2.1 i hi).1,
          fun j hj ↦ (inf _ _ (by omega) (by omega)).trans ((h.2.1 i hi).2.1 j hj),?_⟩,
          fun i hi ↦ ⟨(col _ (by omega)).trans (h.2.2 i hi).1,
            fun j hj ↦ (inf _ _ (by omega) (by omega)).trans ((h.2.2 i hi).2 j hj)⟩⟩
        intro j hj
        rw [inf i (a.size+j) (by omega) (by omega),inf (a.size+j) i (by omega) (by omega)]
        exact (h.2.1 i hi).2.2 j hj
      exact ⟨w,lt,.fork ls lz bs bz f,⟨forkIndex hs hz f⟩⟩
termination_by nodes t
decreasing_by all_goals subst_vars; assumption

end Consequences.TreeRecords
