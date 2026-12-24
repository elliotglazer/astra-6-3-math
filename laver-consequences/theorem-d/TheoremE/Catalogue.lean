import TheoremE.Primitive

/-! Generate the syntax check and the observation formula from primitive recursive
algorithms. A timed simulation returns zero for silence and y+1 for payload y. -/

namespace TheoremE

theorem Book.Observe.unique {b : Book} {c x t u v : Nat}
    (a : b.Observe c x t u) (d : b.Observe c x t v) : u = v := by
  rcases a with ⟨rfl,h⟩ | ⟨r,hr,rfl⟩ <;> rcases d with ⟨rfl,g⟩ | ⟨s,hs,rfl⟩
  · rfl
  · exact False.elim (h _ hs)
  · exact False.elim (g _ hr)
  · rw [hr.unique hs]

def payload : Nat → Option Nat
  | 0 => none
  | i+1 => some i

/-- The predicates are external mathematical meanings of the encoded premises.
Only the validity of a returned counterexample is required. -/
structure Catalogue where
  syntaxTest : PR
  program : PR
  search : PR
  premise : Nat → Nat → Prop
  refutes : ∀ c i j, search.eval (Nat.pair c i) = j+1 → ¬ premise c j

namespace Catalogue
variable (d : Catalogue)

def book : Book where
  valid c := 0 < c ∧ 0 < d.syntaxTest.eval c
  positive _ h := h.1
  premise := d.premise
  program c x i := payload (d.program.eval (Nat.pair c (Nat.pair x i)))
  search c i := payload (d.search.eval (Nat.pair c i))
  refutes c i j h := d.refutes c i j (by
    cases eq : d.search.eval (Nat.pair c i) <;> simp [eq,payload] at h
    rw [h])

def test : Represents d.book.SyntaxAt := by
  intro Γ B s f g c k
  let a := here s
  let z := lit s.push 0
  let valid := ((z.lt c.up).and (z.lt a)).and (k.up.eq (lit _ 1))
  let invalid := ((c.up.eq z).or (a.eq z)).and (k.up.eq z)
  refine (someVal ((d.syntaxTest.compile c.up a).and (valid.or invalid))).rest ?_
  intro x
  dsimp only [book,Book.SyntaxAt]
  simp only [exists_eq_left']
  omega

def Reading (c x t z : Nat) :=
  (t = 0 ∧ z = 0) ∨
  (∃ i, t = 2*i+1 ∧ d.program.eval (Nat.pair c (Nat.pair x i)) = z) ∨
  (∃ i, t = 2*i+2 ∧ d.search.eval (Nat.pair c i) = z)

theorem reading (c x t z : Nat) : d.Reading c x t z → d.book.Observe c x t z := by
  rintro (⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩)
  · left
    refine ⟨rfl,?_⟩
    intro a h
    generalize eq : 0 = u at h
    cases h <;> omega
  · cases eq : d.program.eval (Nat.pair c (Nat.pair x i)) with
    | zero =>
      refine .inl ⟨rfl,?_⟩
      intro a h
      generalize e : 2*i+1 = u at h
      cases h with
      | @program j y hit =>
        have : i = j := by omega
        subst j
        simp [book,eq,payload] at hit
      | search => omega
    | succ y => exact .inr ⟨.output y,.program (i := i) (by simp [book,eq,payload]),rfl⟩
  · cases eq : d.search.eval (Nat.pair c i) with
    | zero =>
      refine .inl ⟨rfl,?_⟩
      intro a h
      generalize e : 2*i+2 = u at h
      cases h with
      | program => omega
      | @search j y hit =>
        have : i = j := by omega
        subst j
        simp [book,eq,payload] at hit
    | succ y => exact .inr ⟨.counter y,.search (i := i) (by simp [book,eq,payload]),rfl⟩

theorem reading_iff (c x t z : Nat) : d.Reading c x t z ↔ d.book.Observe c x t z := by
  refine ⟨d.reading c x t z, ?_⟩
  intro h
  have cover : ∃ y, d.Reading c x t y := by
    rcases (show t = 0 ∨ t = 2*(t/2)+1 ∨ t = 2*(t/2-1)+2 by omega) with h|h|h
    · exact ⟨0,.inl ⟨h,rfl⟩⟩
    · exact ⟨_,.inr (.inl ⟨_,h,rfl⟩)⟩
    · exact ⟨_,.inr (.inr ⟨_,h,rfl⟩)⟩
  obtain ⟨y,hy⟩ := cover
  rw [h.unique (d.reading _ _ _ _ hy)]
  exact hy

def encoding : d.book.Encoding where
  syntaxAt := d.test
  observe := by
    intro Γ B s fc fx ft fz c x t z
    let zero := (t.eq (lit _ 0)).and (z.eq (lit _ 0))
    let i := here s
    let j := here s.push
    let k := here s.push.push
    let stamp := (lit _ 2).mul i
    let program := someVal ((PR.join c.up.up.up j.up k).and (d.program.compile k z.up.up.up))
    let input := someVal ((PR.join x.up.up i.up j).and program)
    let odd := someVal ((t.up.eq (stamp.add (lit _ 1))).and input)
    let search := someVal ((PR.join c.up.up i.up j).and (d.search.compile j z.up.up))
    let even := someVal ((t.up.eq (stamp.add (lit _ 2))).and search)
    refine (zero.or (odd.or even)).rest ?_
    intro g
    rw [← reading_iff]
    dsimp only [Reading]
    simp only [exists_eq_left']

end Catalogue
end TheoremE
