import Definable

/-! Definability with a prescribed class of constants. With constants that are
themselves definable the resulting binary relations are available. With all
constants the unary classes are sections of available relations. -/

open Classical

namespace Samples.Chain
variable {U : Type u}

/-- A variable, or a constant from `S`. -/
def Term (S : U → Prop) {n} (τ : (Fin n → U) → U) : Prop :=
  (∃ i, τ = fun e => e i) ∨ ∃ c, S c ∧ τ = fun _ => c

/-- First-order definitions from available relations, with constants from `S`.
Order and rows are available, so this includes all definitions from them. -/
inductive Def (C : Chain U) (S : U → Prop) : {n : Nat} → ((Fin n → U) → Prop) → Prop
  | rel {n} {R : U → U → Prop} {τ σ : (Fin n → U) → U} : C.Avail R → Term S τ → Term S σ →
      Def C S (fun e => R (τ e) (σ e))
  | and {n} {P Q : (Fin n → U) → Prop} : Def C S P → Def C S Q → Def C S (fun e => P e ∧ Q e)
  | not {n} {P : (Fin n → U) → Prop} : Def C S P → Def C S (fun e => ¬P e)
  | ex {n} {P : (Fin n → U) → U → Prop} :
      Def C S (fun e : Fin (n+1) → U => P (fun i => e i.succ) (e 0)) →
      Def C S (fun e => ∃ x, P e x)

variable {C : Chain U} {S : U → Prop}

namespace Def
theorem lt {n} {τ σ : (Fin n → U) → U} (h : Term S τ) (k : Term S σ) :
    C.Def S (fun e => C.lt (τ e) (σ e)) := .rel avail_lt h k
theorem mem {n} {τ σ : (Fin n → U) → U} (h : Term S τ) (k : Term S σ) :
    C.Def S (fun e => C.E (τ e) (σ e)) := .rel avail_E h k
theorem iff {n} {P Q : (Fin n → U) → Prop} (h : C.Def S P) (e : ∀ x, P x ↔ Q x) : C.Def S Q := by
  have : P = Q := funext fun x => propext (e x)
  exact this ▸ h
theorem or {n} {P Q : (Fin n → U) → Prop} (h : C.Def S P) (k : C.Def S Q) :
    C.Def S (fun e => P e ∨ Q e) :=
  (h.not.and k.not).not.iff fun e => by
    by_cases a : P e <;> by_cases b : Q e <;> simp [a, b]
theorem imp {n} {P Q : (Fin n → U) → Prop} (h : C.Def S P) (k : C.Def S Q) :
    C.Def S (fun e => P e → Q e) :=
  (h.and k.not).not.iff fun e => by
    by_cases a : P e <;> by_cases b : Q e <;> simp [a, b]
theorem bi {n} {P Q : (Fin n → U) → Prop} (h : C.Def S P) (k : C.Def S Q) :
    C.Def S (fun e => P e ↔ Q e) :=
  ((h.imp k).and (k.imp h)).iff fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem all {n} {P : (Fin n → U) → U → Prop}
    (h : C.Def S (fun e : Fin (n+1) → U => P (fun i => e i.succ) (e 0))) :
    C.Def S (fun e => ∀ x, P e x) :=
  (ex (P := fun e x => ¬P e x) h.not).not.iff fun _ =>
    ⟨fun h x => Classical.byContradiction fun k => h ⟨x, k⟩, fun h ⟨x, k⟩ => k (h x)⟩
theorem eq {n} {τ σ : (Fin n → U) → U} (h : Term S τ) (k : Term S σ) :
    C.Def S (fun e => τ e = σ e) :=
  ((lt h k).not.and (lt k h).not).iff fun _ => ⟨fun ⟨a, b⟩ => by
    rcases C.tri (τ _) (σ _) with l | l | l
    · exact absurd l a
    · exact l
    · exact absurd l b, fun l => by rw [l]; exact ⟨C.irrefl _, C.irrefl _⟩⟩
end Def

theorem Term.var {n} (i : Fin n) : Term S (fun e : Fin n → U => e i) := .inl ⟨i, rfl⟩
theorem Term.con {n} {c : U} (h : S c) : Term S (fun _ : Fin n → U => c) := .inr ⟨c, h, rfl⟩

/-- Substitute terms for the variables of a definition. -/
theorem Def.sub {n} {P : (Fin n → U) → Prop} (h : C.Def S P) :
    ∀ {m} (f : Fin n → (Fin m → U) → U), (∀ i, Term S (f i)) →
      C.Def S (fun e => P (fun i => f i e)) := by
  have term : ∀ {n m} {τ : (Fin n → U) → U} (f : Fin n → (Fin m → U) → U), (∀ i, Term S (f i)) →
      Term S τ → Term S (fun e => τ (fun i => f i e)) := by
    rintro n m τ f hf (⟨i, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact hf i
    · exact .con hc
  induction h with
  | rel hR a b => intro m f hf; exact .rel hR (term f hf a) (term f hf b)
  | and _ _ a b => intro m f hf; exact .and (a f hf) (b f hf)
  | not _ a => intro m f hf; exact .not (a f hf)
  | @ex n P _ a =>
    intro m f hf
    refine .ex (P := fun e x => P (fun i => f i e) x) ?_
    have := a (m := m+1) (fun i => Fin.cases (fun e => e 0) (fun i e => f i (fun j => e j.succ)) i)
      (fun i => by
        refine Fin.cases (.var 0) (fun i => ?_) i
        rcases hf i with ⟨j, h⟩ | ⟨c, hc, h⟩
        · exact .inl ⟨j.succ, by simp only [Fin.cases_succ, h]⟩
        · exact .inr ⟨c, hc, by simp only [Fin.cases_succ, h]⟩)
    exact this

theorem Def.sub1 {P : U → Prop} (h : C.Def S (fun e : Fin 1 → U => P (e 0))) {n}
    {τ : (Fin n → U) → U} (a : Term S τ) : C.Def S (fun e => P (τ e)) :=
  h.sub (fun _ => τ) (fun _ => a)
theorem Def.sub2 {P : U → U → Prop} (h : C.Def S (fun e : Fin 2 → U => P (e 0) (e 1))) {n}
    {τ σ : (Fin n → U) → U} (a : Term S τ) (b : Term S σ) : C.Def S (fun e => P (τ e) (σ e)) :=
  h.sub (fun i => Fin.cases τ (fun _ => σ) i) (fun i => Fin.cases a (fun _ => b) i)

theorem Def.weaken {S' : U → Prop} (hS : ∀ c, S c → S' c) {n} {P : (Fin n → U) → Prop}
    (h : C.Def S P) : C.Def S' P := by
  have term : ∀ {n} {τ : (Fin n → U) → U}, Term S τ → Term S' τ := by
    rintro n τ (h | ⟨c, hc, h⟩)
    · exact .inl h
    · exact .inr ⟨c, hS c hc, h⟩
  induction h with
  | rel hR a b => exact .rel hR (term a) (term b)
  | and _ _ a b => exact .and a b
  | not _ a => exact .not a
  | ex _ a => exact .ex a

theorem Def.fin {n} : ∀ {m} {P : Fin m → (Fin n → U) → Prop}, (∀ j, C.Def S (P j)) →
    C.Def S (fun e => ∃ j, P j e)
  | 0, _, _ => (Def.ex (P := fun _ x => ¬x = x) (.not (.eq (.var 0) (.var 0)))).iff fun _ =>
      ⟨fun ⟨_, h⟩ => absurd rfl h, fun ⟨j, _⟩ => j.elim0⟩
  | m+1, P, h => ((h 0).or (Def.fin fun j => h j.succ)).iff fun _ =>
      ⟨fun k => k.elim (fun k => ⟨0, k⟩) (fun ⟨j, k⟩ => ⟨j.succ, k⟩), fun ⟨j, k⟩ => by
        revert k; exact Fin.cases (fun k => .inl k) (fun j k => .inr ⟨j, k⟩) j⟩

/-- A point whose singleton is available. -/
def Pt (C : Chain U) (c : U) : Prop := C.Avail (fun x _ => x = c)
/-- Every point is allowed. -/
def Any (_ : U) : Prop := True

/-- Proves definability by the syntax of the predicate. New named predicates
are added to `dfn_atom`. -/
syntax "dfn_atom" : tactic
syntax "dfn_term" : tactic
macro_rules
  | `(tactic| dfn_term) =>
    `(tactic| first | exact Term.var _ | exact Term.con (by first | assumption | exact trivial))
macro_rules | `(tactic| dfn_atom) => `(tactic| (with_reducible apply Def.lt) <;> dfn_term)
macro_rules | `(tactic| dfn_atom) => `(tactic| (with_reducible apply Def.mem) <;> dfn_term)
macro_rules | `(tactic| dfn_atom) => `(tactic| (with_reducible apply Def.eq) <;> dfn_term)
macro_rules
  | `(tactic| dfn_atom) =>
    `(tactic| (with_reducible refine Def.rel (by assumption) ?_ ?_) <;> dfn_term)
syntax "dfn" : tactic
macro_rules
  | `(tactic| dfn) => `(tactic| repeat' (first
    | dfn_atom
    | with_reducible apply Def.and
    | with_reducible apply Def.or
    | with_reducible apply Def.bi
    | with_reducible apply Def.not
    | with_reducible apply Def.ex
    | with_reducible apply Def.imp
    | with_reducible apply Def.all))

/-- Definitions using definable points are available on codes. -/
theorem Def.truth {n} {P : (Fin n → U) → Prop} (h : C.Def C.Pt P) :
    ∃ T, C.Avail T ∧ ∀ e c, C.Codes e c → (T c c ↔ P e) := by
  have term : ∀ {n} {τ : (Fin n → U) → U}, Term C.Pt τ →
      ∃ R, C.Avail R ∧ ∀ e c, C.Codes e c → ∀ x, R x c ↔ x = τ e := by
    rintro n τ (⟨i, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨_, avail_Entry i.val, fun e c hc x =>
        ⟨fun h => Entry.unique h (hc i), fun h => h ▸ hc i⟩⟩
    · exact ⟨_, hc, fun _ _ _ _ => Iff.rfl⟩
  have atom : ∀ {n} {τ σ : (Fin n → U) → U} {R : U → U → Prop}, C.Avail R → Term C.Pt τ →
      Term C.Pt σ → ∃ T, C.Avail T ∧ ∀ e c, C.Codes e c → (T c c ↔ R (τ e) (σ e)) := by
    intro n τ σ R hR a b
    obtain ⟨A, hA, a⟩ := term a
    obtain ⟨B, hB, b⟩ := term b
    refine ⟨_, hA.flip.comp (hR.comp hB), fun e c hc => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨x, hx, y, r, hy⟩
      exact (a e c hc x).1 hx ▸ (b e c hc y).1 hy ▸ r
    · exact ⟨_, (a e c hc _).2 rfl, _, h, (b e c hc _).2 rfl⟩
  induction h with
  | rel hR a b => exact atom hR a b
  | and _ _ a b =>
    obtain ⟨T, hT, h⟩ := a
    obtain ⟨T', hT', h'⟩ := b
    exact ⟨_, hT.and hT', fun e c hc => and_congr (h e c hc) (h' e c hc)⟩
  | not _ a =>
    obtain ⟨T, hT, h⟩ := a
    exact ⟨_, hT.not, fun e c hc => not_congr (h e c hc)⟩
  | @ex n P _ a =>
    obtain ⟨T, hT, h⟩ := a
    obtain ⟨A, hA, k⟩ := section_of hT h
    exact ⟨_, hA.flip.comp hA, fun e c hc =>
      ⟨fun ⟨x, a, _⟩ => ⟨x, (k e c hc x).1 a⟩, fun ⟨x, a⟩ =>
        ⟨x, (k e c hc x).2 a, (k e c hc x).2 a⟩⟩⟩

/-- Binary definitions using definable points are available. -/
theorem Def.avail {R : U → U → Prop} (h : C.Def C.Pt (fun e : Fin 2 → U => R (e 0) (e 1))) :
    C.Avail R := by
  obtain ⟨T, hT, h⟩ := h.truth
  refine ((avail_Entry 0).comp ((hT.and avail_eq).comp (avail_Entry 1).flip)).iff
    fun x y => ⟨?_, ?_⟩
  · rintro ⟨c, r, _, ⟨t, rfl⟩, e⟩
    exact (h (cons x (cons y Fin.elim0)) c fun i =>
      Fin.cases r (fun i => Fin.cases e (fun i => i.elim0) i) i).1 t
  · intro s
    obtain ⟨c, hc⟩ := C.exists_code (cons x (cons y Fin.elim0))
    exact ⟨c, hc 0, c, ⟨(h _ c hc).2 s, rfl⟩, hc 1⟩

/-- With arbitrary constants, truth on codes is available up to one parameter. -/
theorem Def.param {n} {P : (Fin n → U) → Prop} (h : C.Def Any P) :
    ∃ T d, C.Avail T ∧ ∀ e c, C.Codes e c → (T c d ↔ P e) := by
  have atom : ∀ {n} {τ σ : (Fin n → U) → U} {R : U → U → Prop}, C.Avail R → Term Any τ →
      Term Any σ → ∃ T d, C.Avail T ∧ ∀ e c, C.Codes e c → (T c d ↔ R (τ e) (σ e)) := by
    rintro n τ σ R hR (⟨i, rfl⟩ | ⟨a, _, rfl⟩) (⟨j, rfl⟩ | ⟨b, _, rfl⟩)
    · refine ⟨fun c _ => ∃ x, C.Entry i.val x c ∧ ∃ y, R x y ∧ ∃ c', C.Entry j.val y c' ∧ c' = c,
        (C.at_ 0).p, ?_, fun e c hc => ⟨?_, fun h => ⟨_, hc i, _, h, c, hc j, rfl⟩⟩⟩
      · have := (avail_Entry (C := C) i.val).flip.comp (hR.comp (avail_Entry j.val))
        refine ((this.and avail_eq).comp avail_true).iff fun c d => ⟨?_, ?_⟩
        · rintro ⟨_, ⟨⟨x, a, y, r, b⟩, rfl⟩, _⟩; exact ⟨x, a, y, r, _, b, rfl⟩
        · rintro ⟨x, a, y, r, _, b, rfl⟩; exact ⟨_, ⟨⟨x, a, y, r, b⟩, rfl⟩, trivial⟩
      · rintro ⟨x, a, y, r, _, b, rfl⟩
        have a := Entry.unique a (hc i)
        have b := Entry.unique b (hc j)
        subst a b; exact r
    · exact ⟨_, b, (avail_Entry i.val).flip.comp hR, fun e c hc =>
        ⟨fun ⟨x, a, r⟩ => by have := Entry.unique a (hc i); subst this; exact r, fun h => ⟨_, hc i, h⟩⟩⟩
    · exact ⟨_, a, (avail_Entry j.val).flip.comp hR.flip, fun e c hc =>
        ⟨fun ⟨x, a, r⟩ => by have := Entry.unique a (hc j); subst this; exact r, fun h => ⟨_, hc j, h⟩⟩⟩
    · by_cases r : R a b
      · exact ⟨_, a, avail_true, fun _ _ _ => ⟨fun _ => r, fun _ => trivial⟩⟩
      · exact ⟨_, a, avail_true.not, fun _ _ _ => ⟨fun h => absurd trivial h, fun h => absurd h r⟩⟩
  induction h with
  | rel hR a b => exact atom hR a b
  | and _ _ a b =>
    obtain ⟨T, d, hT, h⟩ := a
    obtain ⟨T', d', hT', h'⟩ := b
    obtain ⟨u, l, r⟩ := C.exists_pair d d'
    refine ⟨_, u, (hT.comp avail_Left).and (hT'.comp avail_Right), fun e c hc => ?_⟩
    refine and_congr ⟨fun ⟨x, t, k⟩ => ?_, fun k => ⟨d, (h e c hc).2 k, l⟩⟩
      ⟨fun ⟨x, t, k⟩ => ?_, fun k => ⟨d', (h' e c hc).2 k, r⟩⟩
    · exact (h e c hc).1 (Left.unique k l ▸ t)
    · exact (h' e c hc).1 (Right.unique k r ▸ t)
  | not _ a =>
    obtain ⟨T, d, hT, h⟩ := a
    exact ⟨_, d, hT.not, fun e c hc => not_congr (h e c hc)⟩
  | @ex n P _ a =>
    obtain ⟨T, d, hT, h⟩ := a
    refine ⟨_, d, (avail_Left.and (avail_true.comp avail_Right)).comp hT, fun e c hc => ⟨?_, ?_⟩⟩
    · rintro ⟨c', ⟨l, x, _, r⟩, t⟩
      exact ⟨x, (h _ _ (codes_cons hc l r)).1 t⟩
    · rintro ⟨x, p⟩
      obtain ⟨c', l, r⟩ := C.exists_pair c x
      exact ⟨c', ⟨l, x, trivial, r⟩, (h _ _ (codes_cons hc l r)).2 p⟩

/-- A unary class with arbitrary constants is a section. -/
theorem Def.section {A : U → Prop} (h : C.Def Any (fun e : Fin 1 → U => A (e 0))) :
    ∃ R d, C.Avail R ∧ ∀ x, R x d ↔ A x := by
  obtain ⟨T, d, hT, h⟩ := h.param
  refine ⟨_, d, (avail_Entry 0).comp hT, fun x => ⟨fun ⟨c, r, t⟩ => ?_, fun a => ?_⟩⟩
  · exact (h (cons x Fin.elim0) c fun i => Fin.cases r (fun i => i.elim0) i).1 t
  · obtain ⟨c, hc⟩ := C.exists_code (cons x Fin.elim0)
    exact ⟨c, hc 0, (h _ c hc).2 a⟩

/-- Leastness for classes with parameters. -/
theorem Def.least {A : U → Prop} (h : C.Def Any (fun e : Fin 1 → U => A (e 0)))
    (ne : ∃ x, A x) : ∃ m, A m ∧ ∀ z, A z → ¬C.lt z m := by
  obtain ⟨R, d, hR, r⟩ := h.section
  obtain ⟨i, hi⟩ := C.cover d
  obtain ⟨m, _, a, l⟩ := hR.least hi (ne.imp fun x => (r x).2)
  exact ⟨m, (r m).1 a, fun z hz => l z ((r z).2 hz)⟩

/-- The least point of a class defined from definable points is definable. -/
theorem Def.least_pt {A : U → Prop} (h : C.Def C.Pt (fun e : Fin 1 → U => A (e 0)))
    (ne : ∃ x, A x) : ∃ m, C.Pt m ∧ A m ∧ ∀ z, A z → ¬C.lt z m := by
  obtain ⟨m, a, l⟩ := (h.weaken fun _ _ => trivial).least ne
  refine ⟨m, ?_, a, l⟩
  have A' : ∀ {n} {τ : (Fin n → U) → U}, Term C.Pt τ → C.Def C.Pt (fun e => A (τ e)) :=
    fun t => h.sub1 t
  refine (Def.avail (R := fun x _ => A x ∧ ∀ z, C.lt z x → ¬A z) ?_).iff fun x _ => ⟨?_, ?_⟩
  · refine .and (A' (.var 0)) (.all (.imp (.lt (.var 0) (.var 1)) (.not (A' (.var 0)))))
  · rintro ⟨b, k⟩
    rcases C.tri x m with t | t | t
    · exact absurd t (l x b)
    · exact t
    · exact absurd a (k m t)
  · rintro rfl; exact ⟨a, fun z t k => l z k t⟩

end Samples.Chain
