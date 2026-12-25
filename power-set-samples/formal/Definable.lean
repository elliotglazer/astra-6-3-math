import Chains

/-! First-order formulas in order and incidence. Their binary relations are
available, their nonempty classes have least members and their bounded classes
are rows. -/

open Classical

namespace Samples

/-- Formulas with `n` free variables. Quantification binds variable zero. -/
inductive Fml : Nat → Type
  | lt {n} (i j : Fin n) : Fml n
  | mem {n} (t x : Fin n) : Fml n
  | and {n} (φ ψ : Fml n) : Fml n
  | not {n} (φ : Fml n) : Fml n
  | ex {n} (φ : Fml (n+1)) : Fml n

def cons {U : Type u} {n} (x : U) (e : Fin n → U) : Fin (n+1) → U := Fin.cases x e

namespace Chain
variable {U : Type u} (C : Chain U)

/-- Truth in the labels, ordered by `lt`, with rows `E`. -/
def Sat : {n : Nat} → Fml n → (Fin n → U) → Prop
  | _, .lt i j, e => C.lt (e i) (e j)
  | _, .mem t x, e => C.E (e t) (e x)
  | _, .and φ ψ, e => Sat φ e ∧ Sat ψ e
  | _, .not φ, e => ¬Sat φ e
  | _, .ex φ, e => ∃ x, Sat φ (cons x e)

/-- Entry `i` of the list coded by `c`. -/
def Entry (C : Chain U) : Nat → U → U → Prop
  | 0 => C.Right
  | i+1 => fun x c => ∃ s, Entry C i x s ∧ C.Left s c

def Codes {n} (e : Fin n → U) (c : U) : Prop := ∀ i : Fin n, C.Entry i.val (e i) c

variable {C}

theorem avail_Entry : ∀ i, C.Avail (C.Entry i)
  | 0 => avail_Right
  | i+1 => (avail_Entry i).comp avail_Left

theorem Entry.unique : ∀ {i x y c}, C.Entry i x c → C.Entry i y c → x = y
  | 0, _, _, _, h, k => Right.unique h k
  | _+1, _, _, _, ⟨_, a, b⟩, ⟨_, d, e⟩ => by
    have := Left.unique b e
    subst this; exact Entry.unique a d

theorem codes_cons {n} {e : Fin n → U} {x c c'} (h : C.Codes e c) (l : C.Left c c')
    (r : C.Right x c') : C.Codes (cons x e) c' := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact r
  · exact ⟨c, h i, l⟩

theorem exists_code : ∀ {n} (e : Fin n → U), ∃ c, C.Codes e c
  | 0, _ => ⟨(C.at_ 0).p, fun i => i.elim0⟩
  | n+1, e => by
    obtain ⟨c, h⟩ := exists_code (fun i : Fin n => e i.succ)
    obtain ⟨c', l, r⟩ := C.exists_pair c (e 0)
    refine ⟨c', fun i => ?_⟩
    have := codes_cons h l r i
    revert this
    refine Fin.cases (fun h => h) (fun i h => h) i

/-- The section of a predicate at a code for its other variables. -/
theorem section_of {n} {P : (Fin (n+1) → U) → Prop} {T : U → U → Prop} (hT : C.Avail T)
    (h : ∀ e c, C.Codes e c → (T c c ↔ P e)) :
    ∃ A, C.Avail A ∧ ∀ e c, C.Codes e c → ∀ x, (A x c ↔ P (cons x e)) := by
  refine ⟨fun x c => ∃ c', C.Right x c' ∧ ∃ d, (T c' d ∧ c' = d) ∧ C.Left c d,
    avail_Right.comp ((hT.and avail_eq).comp avail_Left.flip), fun e c hc x => ⟨?_, fun k => ?_⟩⟩
  · rintro ⟨c', r, _, ⟨t, rfl⟩, l⟩
    exact (h _ _ (codes_cons hc l r)).1 t
  · obtain ⟨c', l, r⟩ := C.exists_pair c x
    exact ⟨c', r, c', ⟨(h _ _ (codes_cons hc l r)).2 k, rfl⟩, l⟩

theorem atom {n} {R : U → U → Prop} (hR : C.Avail R) (i j : Fin n) :
    ∃ T, C.Avail T ∧ ∀ (e : Fin n → U) c, C.Codes e c → (T c c ↔ R (e i) (e j)) := by
  refine ⟨fun c d => ∃ x, C.Entry i.val x c ∧ ∃ y, R x y ∧ C.Entry j.val y d,
    (avail_Entry _).flip.comp (hR.comp (avail_Entry _)), fun e c hc => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨x, hx, y, r, hy⟩
    exact Entry.unique hx (hc i) ▸ Entry.unique hy (hc j) ▸ r
  · exact ⟨_, hc i, _, h, hc j⟩

/-- Truth of every formula is visible on codes. -/
theorem truth : ∀ {n} (φ : Fml n),
    ∃ T, C.Avail T ∧ ∀ e c, C.Codes e c → (T c c ↔ C.Sat φ e)
  | _, .lt i j => atom avail_lt i j
  | _, .mem t x => atom avail_E t x
  | _, .and φ ψ => by
    obtain ⟨T, hT, h⟩ := truth φ
    obtain ⟨T', hT', h'⟩ := truth ψ
    exact ⟨_, hT.and hT', fun e c hc => and_congr (h e c hc) (h' e c hc)⟩
  | _, .not φ => by
    obtain ⟨T, hT, h⟩ := truth φ
    exact ⟨_, hT.not, fun e c hc => not_congr (h e c hc)⟩
  | _, .ex φ => by
    obtain ⟨T, hT, h⟩ := truth φ
    obtain ⟨A, hA, k⟩ := section_of hT h
    exact ⟨_, hA.flip.comp hA, fun e c hc =>
      ⟨fun ⟨x, a, _⟩ => ⟨x, (k e c hc x).1 a⟩, fun ⟨x, a⟩ =>
        ⟨x, (k e c hc x).2 a, (k e c hc x).2 a⟩⟩⟩

theorem sections {n} (φ : Fml (n+1)) :
    ∃ A, C.Avail A ∧ ∀ e c, C.Codes e c → ∀ x, (A x c ↔ C.Sat φ (cons x e)) :=
  let ⟨_, hT, h⟩ := truth φ
  section_of hT h

/-- Every parameter-free binary definition gives an available relation. -/
theorem definable_avail (φ : Fml 2) :
    C.Avail (fun x y => C.Sat φ (cons x (cons y Fin.elim0))) := by
  obtain ⟨T, hT, h⟩ := truth (C := C) φ
  refine (avail_Right.comp ((hT.and avail_eq).comp (avail_Entry 1).flip)).iff fun x y => ⟨?_, ?_⟩
  · rintro ⟨c, r, _, ⟨t, rfl⟩, e⟩
    refine (h _ c fun i => ?_).1 t
    refine Fin.cases r (fun i => ?_) i
    exact Fin.cases e (fun i => i.elim0) i
  · intro s
    obtain ⟨c, hc⟩ := C.exists_code (cons x (cons y Fin.elim0))
    exact ⟨c, hc 0, c, ⟨(h _ c hc).2 s, rfl⟩, hc 1⟩

/-- Every nonempty definable class, with parameters, has a least member. -/
theorem definable_least {n} (φ : Fml (n+1)) (e : Fin n → U) (h : ∃ x, C.Sat φ (cons x e)) :
    ∃ m, C.Sat φ (cons m e) ∧ ∀ z, C.Sat φ (cons z e) → ¬C.lt z m := by
  obtain ⟨A, hA, k⟩ := sections (C := C) φ
  obtain ⟨c, hc⟩ := C.exists_code e
  obtain ⟨i, hi⟩ := C.cover c
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, _, a, l⟩ := hA.least hi ⟨x, (k e c hc x).2 hx⟩
  exact ⟨m, (k e c hc m).1 a, fun z hz => l z ((k e c hc z).2 hz)⟩

/-- A nonempty bounded class visible without parameters is a row. The row index
is one stage past the bound. -/
theorem row_of_unary {A : U → Prop} (hA : C.Avail (fun x _ => A x)) (ne : ∃ x, A x) {i h}
    (hi : C.D i h) (b : ∀ x, A x → ¬C.lt h x) :
    ∃ t, C.D (i+1) t ∧ ∀ x, C.E t x ↔ A x := by
  obtain ⟨m, hm, am, _⟩ := hA.least hi ne
  have f : ∀ x, (C.at_ (i+2)).Face (i+2) (fun x _ => bit (A x)) h x ↔ C.D (i+2) x ∧ A x := by
    intro x
    unfold Tables.Face
    rw [C.D_eq]
    refine and_congr_right fun _ => ⟨fun k => ?_, fun k z _ => ?_⟩
    · have := k m (mono (by omega) hm)
      rcases bit_cases (A x) with ⟨a, _⟩ | ⟨_, e⟩
      · exact a
      · dsimp only at this; rw [bit_true am, e] at this; omega
    · dsimp only; rw [bit_true k]
      rcases bit_cases (A z) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  obtain ⟨t, ht, r⟩ := (C.at_ (i+2)).row (i := i) (A := fun x _ => bit (A x)) (a := h)
    (by rw [C.depth]; omega) (by rw [C.D_eq]; exact hi) (hA _ _)
    ⟨m, (f m).2 ⟨mono (by omega) hm, am⟩⟩
    (fun x k => by rw [C.lt_eq]; exact b x ((f x).1 k).2)
  rw [C.D_eq] at ht r
  rw [C.E_eq] at r
  refine ⟨t, ht, fun x => ?_⟩
  -- a disagreement would already occur on `D (i+2)`
  apply Classical.byContradiction
  intro n
  have hX : C.Avail (fun x t => ¬(C.E t x ↔ A x)) :=
    ((avail_E.flip.and hA).not.and (avail_E.flip.not.and hA.not).not).iff fun x t => by
      by_cases p : C.E t x <;> by_cases q : A x <;> simp [p, q]
  obtain ⟨y, hy, k, _⟩ := hX.least ht ⟨x, n⟩
  have hy' : C.D (i+2) y := hy
  exact k ((r y hy').trans ((f y).trans ⟨fun h => h.2, fun h => ⟨hy', h⟩⟩))

/-- Every nonempty bounded class of an available section is a row. -/
theorem row_of_section {A : U → U → Prop} (hA : C.Avail A) (c h : U) (ne : ∃ x, A x c)
    (b : ∀ x, A x c → ¬C.lt h x) : ∃ t, ∀ x, C.E t x ↔ A x c := by
  apply Classical.byContradiction
  intro none
  -- `Off c`: the section at `c` is nonempty and bounded, but is not a row.
  let Bound : U → U → Prop := fun h c => ¬∃ x, C.lt h x ∧ A x c
  let Differ : U → U → Prop := fun t c => ∃ x, ¬(C.E t x ↔ A x c) ∧ True
  let Off : U → U → Prop := fun c _ => (∃ x, A x c ∧ True) ∧ (∃ h, Bound h c ∧ True) ∧
    ¬∃ t, ¬Differ t c ∧ True
  have hB : C.Avail Bound := (avail_lt.comp hA).not
  have hD : C.Avail Differ := by
    have a := avail_E.comp hA.not
    have b := avail_E.not.comp hA
    refine (a.not.and b.not).not.iff fun t c => ⟨fun k => ?_, ?_⟩
    · apply Classical.byContradiction
      intro n
      refine k ⟨fun ⟨x, p, q⟩ => n ⟨x, fun e => q (e.1 p), trivial⟩,
        fun ⟨x, p, q⟩ => n ⟨x, fun e => p (e.2 q), trivial⟩⟩
    · rintro ⟨x, n, _⟩ ⟨p, q⟩
      by_cases e : C.E t x
      · exact p ⟨x, e, fun a => n ⟨fun _ => a, fun _ => e⟩⟩
      · exact q ⟨x, e, Classical.byContradiction fun a =>
          n ⟨fun h => absurd h e, fun h => absurd h a⟩⟩
  have hO : C.Avail Off :=
    ((hA.flip.comp avail_true).and ((hB.flip.comp avail_true).and
      (hD.not.flip.comp avail_true).not))
  have off : Off c c := ⟨⟨ne.choose, ne.choose_spec, trivial⟩,
    ⟨h, fun ⟨x, l, a⟩ => b x a l, trivial⟩, fun ⟨t, n, _⟩ => none ⟨t, fun x =>
      Classical.byContradiction fun k => n ⟨x, k, trivial⟩⟩⟩
  obtain ⟨i, hi⟩ := C.cover c
  obtain ⟨c0, _, o0, l0⟩ := hO.least hi ⟨c, off⟩
  -- The least such code is definable without parameters, and so is its bound.
  have hc0 : C.Avail (fun d _ => d = c0) :=
    (hO.and (avail_lt.flip.comp hO).not).iff fun d y => by
      constructor
      · rintro ⟨o, n⟩
        rcases C.tri d c0 with k | k | k
        · exact absurd k (l0 d o)
        · exact k
        · exact absurd ⟨c0, k, o0⟩ n
      · rintro rfl
        exact ⟨o0, fun ⟨w, k, o⟩ => l0 w o k⟩
  obtain ⟨⟨x, ax, _⟩, ⟨h0, bh, _⟩, no⟩ := o0
  obtain ⟨i, hi⟩ := C.cover h0
  obtain ⟨t, _, r⟩ := row_of_unary (A := fun x => A x c0)
    ((hA.comp hc0).iff fun x _ => ⟨fun ⟨_, a, e⟩ => e ▸ a, fun a => ⟨c0, a, rfl⟩⟩)
    ⟨x, ax⟩ hi (fun x a l => bh ⟨x, l, a⟩)
  exact no ⟨t, fun ⟨x, n, _⟩ => n (r x), trivial⟩

/-- Every nonempty bounded definable class, with parameters, is a row. -/
theorem definable_row {n} (φ : Fml (n+1)) (e : Fin n → U) (h : U)
    (ne : ∃ x, C.Sat φ (cons x e)) (b : ∀ x, C.Sat φ (cons x e) → ¬C.lt h x) :
    ∃ t, ∀ x, C.E t x ↔ C.Sat φ (cons x e) := by
  obtain ⟨A, hA, k⟩ := sections (C := C) φ
  obtain ⟨c, hc⟩ := C.exists_code e
  obtain ⟨x, hx⟩ := ne
  obtain ⟨t, r⟩ := row_of_section hA c h ⟨x, (k e c hc x).2 hx⟩
    (fun x a => b x ((k e c hc x).1 a))
  exact ⟨t, fun x => (r x).trans (k e c hc x)⟩

end Chain
end Samples
