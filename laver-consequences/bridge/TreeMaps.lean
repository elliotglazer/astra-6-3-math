import TreeCoding

/-! Bounded maps between records describe exactly the embeddings between trees. -/
namespace Consequences.TreeRecords
open Forest Digits SearchTrace
variable {n d : Nat} {t u : Tree n} {a b : Data}

def Match (a b : Data) (f : Nat → Nat) :=
  ∀ i, i < a.size → f i < b.size ∧ b.col (f i) = a.col i ∧
    ∀ j, j < a.size → (f i = f j → i = j) ∧ f (a.inf i j) = b.inf (f i) (f j)

def embeds (d : Nat) (a b : Data) :=
  ∃ w, w < room d d ∧ Match a b (digit w d)

private theorem inverse (l : Index a t) :
    ∃ f : Addr → Nat, ∀ x, Vertex t x → f x < a.size ∧ l.v (f x) = x := by
  classical
  refine ⟨fun x ↦ if h : Vertex t x then Classical.choose (l.onto x h) else 0,?_⟩
  intro x h
  simp only [dite_eq_left h]
  exact Classical.choose_spec (l.onto x h)

private theorem labels {x y : Option (Fin n)}
    (e : x.map Fin.val = y.map Fin.val) : x = y := by
  cases x <;> cases y <;> simp_all [Fin.ext_iff]

theorem embeds_iff (l : Index a t) (r : Index b u) (ha : a.size ≤ d) (hb : b.size ≤ d) :
    embeds d a b ↔ Emb t u := by
  constructor
  · rintro ⟨w,_,ok⟩
    let f := digit w d
    obtain ⟨inv,h⟩ := inverse l
    refine ⟨fun x ↦ r.v (f (inv x)),?_,?_⟩
    · intro x hx
      obtain ⟨lt,eq⟩ := h x hx
      obtain ⟨le,c,_⟩ := ok _ lt
      apply labels
      exact (r.color _ le).trans ((congrArg some c).trans
        ((l.color _ lt).symm.trans (congrArg (fun z ↦ (label t z).map Fin.val) eq)))
    intro x y hx hy
    obtain ⟨ix,ex⟩ := h x hx
    obtain ⟨iy,ey⟩ := h y hy
    obtain ⟨fx,_,more⟩ := ok _ ix
    have fy := (ok _ iy).1
    obtain ⟨inj,eq⟩ := more _ iy
    constructor
    · intro same
      exact ex.symm.trans ((congrArg l.v (inj (r.inj _ _ fx fy same))).trans ey)
    obtain ⟨lt,inf⟩ := l.inf _ _ ix iy
    rw [ex,ey] at inf
    have valid := l.valid _ lt
    rw [inf] at valid
    obtain ⟨lm,em⟩ := h _ valid
    have m := l.inj _ _ lm lt (em.trans inf.symm)
    change r.v (digit w d (inv (meet x y))) = _
    rw [m,eq]
    exact (r.inf _ _ fx fy).2
  rintro ⟨F,col,map⟩
  obtain ⟨inv,h⟩ := inverse r
  let f i := inv (F (l.v i))
  have good (i) (hi : i < a.size) : f i < b.size ∧ r.v (f i) = F (l.v i) := by
    apply h
    unfold Vertex
    rw [col _ (l.valid i hi)]
    exact l.valid i hi
  obtain ⟨w,lt,read⟩ := encode (k := d) (Nat.lt_of_lt_of_le l.pos ha)
    (fun i ↦ if i < a.size then f i else 0) (by
      intro i hi
      split
      next h => exact Nat.lt_of_lt_of_le (good _ h).1 hb
      omega)
  have same (i) (hi : i < a.size) : digit w d i = f i := by
    rw [read _ (by omega),ite_eq_left hi]
  refine ⟨w,lt,fun i hi ↦ ?_⟩
  obtain ⟨fi,ei⟩ := good i hi
  rw [same i hi]
  refine ⟨fi,?_,fun j hj ↦ ?_⟩
  · have e := r.color _ fi
    rw [ei,col _ (l.valid i hi),l.color i hi] at e
    exact (Option.some.inj e).symm
  obtain ⟨fj,ej⟩ := good j hj
  obtain ⟨inj,eq⟩ := map _ _ (l.valid i hi) (l.valid j hj)
  obtain ⟨lm,em⟩ := l.inf _ _ hi hj
  rw [same j hj,same _ lm]
  constructor
  · intro e
    exact l.inj _ _ hi hj (inj (ei.symm.trans ((congrArg r.v e).trans ej)))
  obtain ⟨lt,me⟩ := r.inf _ _ fi fj
  apply r.inj _ _ (good _ lm).1 lt
  rw [(good _ lm).2,em,eq,me,ei,ej]

end Consequences.TreeRecords
