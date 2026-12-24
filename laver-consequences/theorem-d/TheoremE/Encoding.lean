import TheoremE.Adaptive

/-! Obtain the exact numerical scan relation from the syntax checker and a single
timed observation. In particular neither a maximum nor a halting oracle is an input. -/

namespace TheoremE
open YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge (sig)

abbrev Ternary (R : Nat → Nat → Nat → Prop) :=
  ∀ {Γ : Type} {B : SortContext sig} {s : Scope Γ B} {u v a : Γ → Nat},
    Num s u → Num s v → Num s a → Check s (fun g ↦ R (u g) (v g) (a g))

variable {Γ : Type} {B : SortContext sig} {s : Scope Γ B}
variable {f g h : Γ → Nat}

def Num.le (x : Num s f) (y : Num s g) : Check s (fun z ↦ f z ≤ g z) :=
  (x.lt (y.add (lit s 1))).rest fun _ ↦ Nat.lt_succ_iff

def maximum (x : Num s f) (y : Num s g) (k : Num s h) :
    Check s (fun z ↦ max (f z) (g z) = h z) :=
  (((x.le y).and (y.eq k)).or ((y.le x).and (x.eq k))).rest (fun _ ↦ by omega)

namespace Book

variable (b : Book)

def SyntaxAt (c i : Nat) := (b.valid c ∧ i = 1) ∨ (¬ b.valid c ∧ i = 0)

/-- Zero means silence at this instant. A reply is recorded as its payload plus one. -/
def Observe (c x t z : Nat) :=
  (z = 0 ∧ ∀ a, ¬ b.Hit c x t a) ∨ ∃ a, b.Hit c x t a ∧ z = a.value+1

structure Encoding where
  syntaxAt : Represents b.SyntaxAt
  observe : ∀ {Γ : Type} {B : SortContext sig} {s : Scope Γ B} {c x t z : Γ → Nat},
    Num s c → Num s x → Num s t → Num s z →
      Check s (fun g ↦ b.Observe (c g) (x g) (t g) (z g))

theorem charged (c x k : Nat) : b.Cell c x k ↔
    (b.SyntaxAt c 0 ∧ k = 0) ∨ (b.SyntaxAt c 1 ∧ ∃ t y,
      b.Observe c x t (y+1) ∧ (∀ i < t, b.Observe c x i 0) ∧ max t y = k) := by
  have silent (i : Nat) : b.Observe c x i 0 ↔ ∀ a, ¬ b.Hit c x i a := by
    simp [Observe]
  have hit (t y : Nat) : b.Observe c x t (y+1) ↔ ∃ r, b.Hit c x t r ∧ y = r.value := by
    simp [Observe]
  simp only [Cell,SyntaxAt, First,silent,hit]
  simp only [Nat.zero_ne_one, Nat.one_ne_zero, and_false, false_or, or_false, and_true]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨t,r,⟨hr,prior⟩,cost⟩
    exact ⟨t,_,⟨r,hr,rfl⟩,prior,cost⟩
  · rintro ⟨t,_,⟨r,hr,rfl⟩,prior,cost⟩
    exact ⟨t,r,⟨hr,prior⟩,cost⟩

variable {b}

def Encoding.cell (e : b.Encoding) : Ternary b.Cell := by
  intro Γ B s fc fx fk c x k
  let t := here s
  let y := here s.push
  let empty := (e.syntaxAt c (lit s 0)).and (k.eq (lit s 0))
  let hit := e.observe c.up.up x.up.up t.up (y.add (lit _ 1))
  let prior := allBelow t.up
    (e.observe c.up.up.up x.up.up.up (here s.push.push) (lit _ 0))
  let cost := maximum t.up y k.up.up
  let race := someVal (someVal (hit.and (prior.and cost)))
  exact (empty.or ((e.syntaxAt c (lit s 1)).and race)).rest fun z ↦
    (charged b (fc z) (fx z) (fk z)).symm

theorem double_iff (n a b : Nat) :
    Loop (fun x y ↦ x*2 = y) n a b ↔ a * 2^n = b := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | @step n x y z h _ ih => rw [Nat.pow_succ', ← Nat.mul_assoc, h, ih]
  · rintro rfl
    induction n generalizing a with
    | zero => simpa using (Loop.nil (R := fun x y ↦ x*2 = y) a)
    | succ n ih =>
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact .step rfl (ih (a*2))

def sizeLimit : Represents (fun n l ↦ limit n = l) := by
  intro Γ B s fn fl n l
  let twice : Represents (fun x y ↦ x*2 = y) :=
    fun x y ↦ (x.mul (lit _ 2)).eq y
  exact (iterate twice (n.add (lit _ 1)) (lit _ 1) l).rest fun z ↦ by
    rw [double_iff, one_mul]; rfl

def scan (cell : Ternary b.Cell) : Represents b.Scan := by
  intro Γ B s fn fm n m
  let l := here s
  let k := here s.push
  let c := here s.push.push
  let x := here s.push.push.push
  let a := here s.push.push.push.push
  let top := ((n.up.up.add (lit _ 2)).add k).eq m.up.up
  let covered := allBelow l.up (allBelow (n.up.up.up.add (lit _ 1))
    (someVal ((cell c.up.up x.up a).and (a.le k.up.up.up))))
  let attains := someVal (someVal ((c.up.lt l.up.up.up).and
    ((x.lt (n.up.up.up.up.add (lit _ 1))).and (cell c.up x k.up.up))))
  let best := (k.eq (lit _ 0)).or attains
  let body := someVal (top.and (covered.and best))
  refine (someVal ((sizeLimit n.up l).and body)).rest ?_
  intro z
  constructor
  · rintro ⟨l,eq,h⟩
    change limit (fn z) = l at eq
    subst l
    exact h
  · exact fun h ↦ ⟨limit (fn z),rfl,h⟩

end Book
end TheoremE
