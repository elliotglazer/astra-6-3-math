import Progressions

/-! A deterministic reply tree, its actual terminal maxima, and the adaptive input. -/

namespace Witness

/-- The answer and continuation depend on the request at this node. -/
inductive Strategy (Q A : Type) : Nat → Type where
  | leaf : Strategy Q A 0
  | node {n} (reply : Q → A) (next : Q → Strategy Q A n) : Strategy Q A (n+1)

section
variable {Q A : Type} {n b U z : Nat} {P : Nat → Prop}
  {cost : Q → A → Nat} {test : Q → A → Nat → Prop} {s : Strategy Q A n}

def Outcome (cost : Q → A → Nat) : {n : Nat} → Strategy Q A n → Nat → Nat → Prop
  | _, .leaf, b, z => b = z
  | _, .node reply next, b, z =>
    ∃ q, Outcome cost (next q) (max b (cost q (reply q))) z

/-- All plays meet the terminal condition P and every answer's test at the final maximum. -/
def Meets (cost : Q → A → Nat) (test : Q → A → Nat → Prop) :
    {n : Nat} → Strategy Q A n → Nat → (Nat → Prop) → Prop
  | _, .leaf, b, P => P b
  | _, .node reply next, b, P =>
    ∀ q, Meets cost test (next q) (max b (cost q (reply q)))
      (fun z ↦ P z ∧ test q (reply q) z)

/-- The predicate test at z represents all tests through z. -/
def Wins (cost : Q → A → Nat) (test : Q → A → Nat → Prop) (s : Strategy Q A n)
    (b U : Nat) := Meets cost test s b (fun z ↦ z ≤ U)

theorem Meets.range (h : Meets cost test s b P) (out : Outcome cost s b z) :
    b ≤ z ∧ P z := by
  induction s generalizing b P with
  | leaf => change b = z at out; subst z; exact ⟨Nat.le_refl _,h⟩
  | node reply next ih =>
    obtain ⟨q,hq⟩ := out
    obtain ⟨lo,hz⟩ := ih q (h q) hq
    exact ⟨by omega,hz.1⟩

variable {cut : Nat → Nat} {N : Nat}

theorem Meets.play (h : Meets cost test s b P)
    (cover : ∀ z, Outcome cost s b z → ∃ i < N, cut i = z) :
    Play cost test cut n b (fun i ↦ i < N ∧ P (cut i) ∧ b ≤ cut i) := by
  induction s generalizing P b with
  | leaf =>
    obtain ⟨i,hi,eq⟩ := cover b rfl
    exact ⟨i,⟨hi,eq.symm ▸ (show P b from h),by omega⟩,eq⟩
  | node reply next ih =>
    intro q
    refine ⟨reply q,?_⟩
    have sub := ih q (h q) (fun z hz ↦ cover z ⟨q,hz⟩)
    simp only [Nat.max_le, and_assoc, and_comm, and_left_comm] at sub ⊢
    exact sub

theorem Play.weaken {P' : Nat → Prop} (h : Play cost test cut n b P)
    (imp : ∀ i, P i → P' i) : Play cost test cut n b P' := by
  induction n generalizing b P P' with
  | zero =>
    obtain ⟨i,hi,eq⟩ := h
    exact ⟨i,imp i hi,eq⟩
  | succ n ih =>
    intro q
    obtain ⟨a,ha⟩ := h q
    exact ⟨a,ih ha (fun i hi ↦ ⟨imp i hi.1,hi.2⟩)⟩

theorem Play.realize (h : Play cost test cut n b P) {F : Nat → Prop}
    (imp : ∀ i, P i → F (cut i)) : ∃ s : Strategy Q A n, Meets cost test s b F := by
  induction n generalizing b P F with
  | zero =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨.leaf,imp i hi⟩
  | succ n ih =>
    have step (q : Q) : ∃ a, ∃ t : Strategy Q A n,
        Meets cost test t (max b (cost q a)) (fun z ↦ F z ∧ test q a z) := by
      obtain ⟨a,ha⟩ := h q
      exact ⟨a,ih ha (fun i hi ↦ ⟨imp i hi.1,hi.2.2⟩)⟩
    exact ⟨.node (fun q ↦ (step q).choose) (fun q ↦ (step q).choose_spec.choose),
      fun q ↦ (step q).choose_spec.choose_spec⟩

/-- The first N entries list exactly the points of P. The tail is irrelevant. -/
def ListsExactly (P : Nat → Prop) (N : Nat) (cut : Nat → Nat) :=
  (∀ i j, i < j → cut i < cut j) ∧ (∀ z, P z ↔ ∃ i < N, cut i = z)

theorem enumerate_below (P : Nat → Prop) (u : Nat) :
    ∃ N cut, ListsExactly (fun z ↦ P z ∧ z < u) N cut := by
  induction u with
  | zero => exact ⟨0,id,fun _ _ h ↦ h,by simp⟩
  | succ u ih =>
    obtain ⟨N,cut,inc,listed⟩ := ih
    by_cases hit : P u
    · let f := fun i ↦ if i < N then cut i else u + (i-N)
      have low (i) (hi : i < N) : cut i < u := ((listed _).mpr ⟨i,hi,rfl⟩).2
      refine ⟨N+1,f,?_,?_⟩
      · intro i j lt
        unfold f
        split
        · next hi =>
          split
          · exact inc i j lt
          · have := low i hi; omega
        · split <;> omega
      intro z
      constructor
      · rintro ⟨hz,lt⟩
        by_cases eq : z = u
        · exact ⟨N,by omega,by simp [f,eq]⟩
        obtain ⟨i,hi,rfl⟩ := (listed z).mp ⟨hz,by omega⟩
        exact ⟨i,by omega,by simp [f,hi]⟩
      · rintro ⟨i,hi,rfl⟩
        by_cases small : i < N
        · simp only [f,ite_eq_left small]
          exact ⟨((listed _).mpr ⟨i,small,rfl⟩).1,by have := low i small; omega⟩
        have eq : i = N := by omega
        simp [f,eq,hit]
    · refine ⟨N,cut,inc,?_⟩
      intro z
      rw [← listed]
      by_cases eq : z = u
      · simp [eq,hit]
      exact and_congr_right fun _ ↦ by omega

theorem strategy_dichotomy [Nonempty Q]
    (down : ∀ q a i j, i ≤ j → test q a j → test q a i)
    (win : Wins cost test s b U) :
    ∃ N cut, ListsExactly (Outcome cost s b) N cut ∧
      ((∃ C, Outcome cost s b C ∧ Common (accepts cost test id) C) ∨ 2^n ≤ N) := by
  obtain ⟨N,cut,inc,listed⟩ := enumerate_below (Outcome cost s b) (U+1)
  have exactList (z) : Outcome cost s b z ↔ ∃ i < N, cut i = z := by
    rw [← listed]
    exact ⟨fun h ↦ ⟨h,Nat.lt_succ_of_le (Meets.range win h).2⟩,And.left⟩
  have game := (Meets.play win (fun z ↦ (exactList z).mp)).weaken
    (P' := fun i ↦ i < N) (fun _ hi ↦ hi.1)
  have mono (i j) (le : i ≤ j) : cut i ≤ cut j := by
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt (inc i j lt)
  refine ⟨N,cut,⟨inc,exactList⟩,?_⟩
  rcases dichotomy mono down game with ⟨i,hi,common⟩ | many
  · exact Or.inl ⟨cut i,(exactList _).mpr ⟨i,hi,rfl⟩,common⟩
  exact Or.inr many

theorem strategy_sharp (n : Nat) :
    let c := fun q : Fin (2^n) ↦ price q.val
    let t := fun q : Fin (2^n) ↦ guard q.val
    (∀ i < 2^n, ¬Common (accepts c t id) i) ∧
      ∃ s : Strategy (Fin (2^n)) Bool n, Wins c t s 0 (2^n-1) ∧
        ∀ z, Outcome c s 0 z ↔ z < 2^n := by
  obtain ⟨game,bad⟩ := finite_sharp n
  obtain ⟨s,win⟩ := game.realize (F := fun z ↦ z ≤ 2^n-1) (fun i hi ↦ by simp; omega)
  have pos := Nat.two_pow_pos n
  letI : Nonempty (Fin (2^n)) := ⟨⟨0,pos⟩⟩
  have upper {z} (h : Outcome (fun q ↦ price q.val) s 0 z) : z < 2^n := by
    have := (Meets.range win h).2
    omega
  obtain ⟨N,cut,⟨inc,listed⟩,alt⟩ :=
    strategy_dichotomy (s := s) (b := 0) (Q := Fin (2^n)) (A := Bool)
    (test := fun q ↦ guard q.val) (cost := fun q ↦ price q.val) (U := 2^n-1)
    (by intro q a i j le h; exact h.imp_right (Nat.lt_of_le_of_lt le)) win
  refine ⟨bad,s,win,fun z ↦ ⟨upper,?_⟩⟩
  intro hz
  rcases alt with ⟨C,out,hc⟩ | many
  · exact False.elim (bad C (upper out) hc)
  have growth (i d : Nat) : cut i + d ≤ cut (i+d) := by
    induction d with
    | zero => simp
    | succ d ih => exact Nat.le_trans (Nat.succ_le_succ ih) (inc _ _ (Nat.lt_succ_self _))
  have last := upper ((listed _).mpr ⟨2^n-1,by omega,rfl⟩)
  have lo := growth 0 z
  have hi := growth z (2^n-1-z)
  rw [show z + (2^n-1-z) = 2^n-1 by omega] at hi
  rw [Nat.zero_add] at lo
  exact (listed z).mpr ⟨z,by omega,by omega⟩

/-- Adaptive requests are legal up to the current bound. Each answer must be
strictly below t-1 and must still pass the test at the end of the play. -/
def Adaptive (size : Q → Nat) (cost : Q → A → Nat) (test : Q → A → Nat → Prop)
    (t : Nat) : Nat → Nat → (Nat → Prop) → Prop
  | 0, b, P => P b
  | n+1, b, P => ∀ q, size q ≤ b → ∃ a, cost q a + 1 < t ∧
      Adaptive size cost test t n (max b (cost q a)) (fun z ↦ P z ∧ test q a z)

variable {I : Type} {size : Q → Nat} {t X : Nat}

theorem Adaptive.restrict (h : Adaptive size cost test t n b P)
    (small : b+1 < t) (menu : I → Q) (legal : ∀ i, size (menu i) ≤ b)
    {F : Nat → Prop} (post : ∀ z, z+1 < t → P z → F z) :
    ∃ s : Strategy I A n, Meets (fun i ↦ cost (menu i)) (fun i ↦ test (menu i)) s b F := by
  induction n generalizing b P F with
  | zero => exact ⟨.leaf,post b small h⟩
  | succ n ih =>
    have step (i : I) : ∃ a, ∃ s : Strategy I A n,
        Meets (fun j ↦ cost (menu j)) (fun j ↦ test (menu j)) s (max b (cost (menu i) a))
          (fun z ↦ F z ∧ test (menu i) a z) := by
      obtain ⟨a,ha,sub⟩ := h (menu i) (legal i)
      exact ⟨a,ih sub (by omega) (fun j ↦ Nat.le_trans (legal j) (Nat.le_max_left _ _))
        (fun z lt hz ↦ ⟨post z lt hz.1,hz.2⟩)⟩
    exact ⟨.node (fun i ↦ (step i).choose) (fun i ↦ (step i).choose_spec.choose),
      fun i ↦ (step i).choose_spec.choose_spec⟩

def Table (cost : Q → A → Nat) (test : Q → A → Nat → Prop) (b U : Nat) :=
  ∃ C, b ≤ C ∧ C ≤ U ∧ ∃ reply : Q → A, ∀ q, cost q (reply q) ≤ C ∧ test q (reply q) C

/-- The large-outcome alternative quantifies over all winning strategies. -/
def TransferResult (cost : Q → A → Nat) (test : Q → A → Nat → Prop) (X t m : Nat) :=
  (∃ s : Strategy Q A X, Wins cost test s X (t-2) ∧ Wins cost test s X (m-3)) ∧
  (Table cost test X (t-2) ∨
    ((∀ s : Strategy Q A X, Wins cost test s X (t-2) →
      ∃ N cut, ListsExactly (Outcome cost s X) N cut ∧ 2^X ≤ N) ∧ X+2^X+2 ≤ m))

theorem transfer_of_strategy [Nonempty Q] {m : Nat} (lt : t < m) (small : X+1 < t)
    (down : ∀ q a i j, i ≤ j → test q a j → test q a i)
    (win : ∃ s : Strategy Q A X, Wins cost test s X (t-2)) :
    TransferResult cost test X t m := by
  obtain ⟨s,hs⟩ := win
  constructor
  · refine ⟨s,hs,?_⟩
    have weaken {n b} {s : Strategy Q A n} {P F : Nat → Prop}
        (h : Meets cost test s b P) (imp : ∀ z, P z → F z) : Meets cost test s b F := by
      induction s generalizing b P F with
      | leaf => exact imp b h
      | node reply next ih =>
        exact fun q ↦ ih q (h q) (fun z hz ↦ ⟨imp z hz.1,hz.2⟩)
    exact weaken hs (fun z hz ↦ by change z ≤ t-2 at hz; change z ≤ m-3; omega)
  by_cases tbl : Table cost test X (t-2)
  · exact Or.inl tbl
  have many (r : Strategy Q A X) (hr : Wins cost test r X (t-2)) :
      ∃ N cut, ListsExactly (Outcome cost r X) N cut ∧ 2^X ≤ N := by
    obtain ⟨N,cut,listed,alt⟩ := strategy_dichotomy down hr
    refine ⟨N,cut,listed,?_⟩
    rcases alt with ⟨C,out,common⟩ | large
    · obtain ⟨lo,hi⟩ := Meets.range hr out
      exact False.elim (tbl ⟨C,lo,hi,fun q ↦ (common q).choose,fun q ↦ (common q).choose_spec⟩)
    exact large
  refine Or.inr ⟨many,?_⟩
  obtain ⟨N,cut,⟨inc,listed⟩,large⟩ := many s hs
  apply level_bound inc _ large
  intro i hi
  obtain ⟨lo,up⟩ := Meets.range hs ((listed _).mpr ⟨i,hi,rfl⟩)
  change cut i ≤ t-2 at up
  exact ⟨lo,by omega⟩

/-- Conditional transfer for any menu of initially legal instances. The external
proof-theoretic implication is required only at the chosen list of sentences and X. -/
theorem strategy_transfer [Nonempty I] {k m : Nat}
    (cert : ∃ t < m, First k t)
    (down : ∀ q a i j, i ≤ j → test q a j → test q a i)
    (adaptive : ∀ t, First k t → X+1 < t ∧ Adaptive size cost test t X X (fun _ ↦ True))
    (menu : I → Q) (legal : ∀ i, size (menu i) ≤ X) :
    ∃ t < m, First k t ∧
      TransferResult (fun i ↦ cost (menu i)) (fun i ↦ test (menu i)) X t m := by
  obtain ⟨t,lt,first⟩ := cert
  obtain ⟨small,game⟩ := adaptive t first
  refine ⟨t,lt,first,transfer_of_strategy lt small (fun i ↦ down (menu i)) ?_⟩
  exact game.restrict small menu legal (F := fun z ↦ z ≤ t-2) (fun z hz _ ↦ by omega)


end

/-- Tuple coordinates are natural numbers. The empty tuple costs zero. -/
def tupleMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (tupleMax xs)

theorem tupleMax_le (xs : List Nat) (b : Nat) :
    tupleMax xs ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => simp [tupleMax]
  | cons x xs ih => simp [tupleMax,Nat.max_le,ih]

/-- Semantics of one sentence. The external proof-length premise concerns the
chosen finite family of sentences and is not part of the matrix semantics. -/
structure Sentence where
  inputs : Nat
  replies : Nat
  tests : Nat
  matrix : List Nat → List Nat → List Nat → Prop

variable {d X : Nat} {family : Fin d → Sentence}

structure Request (family : Fin d → Sentence) where
  index : Fin d
  input : List Nat
  valid : input.length = (family index).inputs

def Request.size (q : Request family) := tupleMax q.input

def Request.cost (_ : Request family) (answer : List Nat) := tupleMax answer

def Request.test (q : Request family) (answer : List Nat) (B : Nat) :=
  answer.length = (family q.index).replies ∧
    ∀ zs : List Nat, zs.length = (family q.index).tests →
      (∀ z ∈ zs, z ≤ B) → (family q.index).matrix q.input answer zs

theorem Request.down (q : Request family) (a : List Nat) (i j : Nat) (le : i ≤ j)
    (h : q.test a j) : q.test a i :=
  ⟨h.1,fun zs len bounded ↦ h.2 zs len (fun z hz ↦ Nat.le_trans (bounded z hz) le)⟩

/-- Theorem 5 for a finite family of matrices, using the external adaptive
implication at X. The menu may repeat requests and is nonempty. -/
theorem tuple_transfer {k m r : Nat} (family : Fin d → Sentence)
    (cert : ∃ t < m, First k t)
    (adaptive : ∀ t, First k t → X+1 < t ∧
      Adaptive (Request.size (family := family)) Request.cost Request.test t X X (fun _ ↦ True))
    (menu : Fin (r+1) → Request family) (legal : ∀ i, ∀ x ∈ (menu i).input, x ≤ X) :
    ∃ t < m, First k t ∧
      TransferResult (fun i ↦ (menu i).cost) (fun i ↦ (menu i).test) X t m :=
  strategy_transfer cert Request.down adaptive menu (fun i ↦ (tupleMax_le _ _).mpr (legal i))

/-- First application, for the 33-term certificate. The proof budget is external. -/
theorem thirty_three_transfer {m a step r : Nat} (family : Fin d → Sentence)
    (pos : 0 < a) (odd : step % 2 = 1)
    (atoms : ∀ i, i < 33 → Laver.Dynamics.Atoms.Atom m (a+step*i))
    (adaptive : ∀ t, First 5 t → X+1 < t ∧
      Adaptive (Request.size (family := family)) Request.cost Request.test t X X (fun _ ↦ True))
    (menu : Fin (r+1) → Request family) (legal : ∀ i, ∀ x ∈ (menu i).input, x ≤ X) :
    ∃ t < m, First 5 t ∧
      TransferResult (fun i ↦ (menu i).cost) (fun i ↦ (menu i).test) X t m :=
  tuple_transfer family (thirty_three_odd pos odd atoms) adaptive menu legal

end Witness
