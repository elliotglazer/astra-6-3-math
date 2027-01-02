import Subsets
import SetTheory

/-! The sets interpreted by a chain satisfying all the clauses. -/

open Classical

namespace Samples.SetChain
open Chain
variable {U : Type u} {s : Nat} {C : SetChain U s}

/-- Members of a row consisting of canonical labels and closed under members. -/
def InV (C : SetChain U s) (v : U) : Prop :=
  ∃ r, C.Q r v ∧ ∀ x, C.Q r x → C.Can x ∧ ∀ y, C.Q x y → C.Q r y

theorem avail_InV : C.Avail (fun v _ => C.InV v) := Def.avail <| by
  have := avail_Q (C := C)
  have := avail_Can (C := C)
  show C.Def C.Pt (fun e : Fin 2 → U => ∃ r, C.Q r (e 0) ∧
    ∀ x, C.Q r x → C.Can x ∧ ∀ y, C.Q x y → C.Q r y)
  dfn

theorem InV.can {v} (h : C.InV v) : C.Can v := let ⟨_, a, b⟩ := h; (b v a).1
theorem InV.mem {v x} (h : C.InV v) (k : C.Q v x) : C.InV x :=
  let ⟨r, a, b⟩ := h; ⟨r, (b v a).2 x k, b⟩

/-- Every bounded definable class of sets is a set. -/
theorem exists_set {A : U → Prop} (hA : C.Def Any (fun e : Fin 1 → U => A (e 0))) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) (hV : ∀ x, A x → C.InV x) :
    ∃ v, C.InV v ∧ ∀ x, C.Q v x ↔ A x := by
  have hI := avail_InV (C := C)
  obtain ⟨v, cv, hv⟩ := exists_can hA hb
  obtain ⟨m, m1, m2⟩ := exists_ub (C := C) b v
  have av : Any v := trivial
  have am : Any m := trivial
  obtain ⟨r, _, hr⟩ := exists_can (C := C) (A := fun x => (C.InV x ∧ ¬C.lt m x) ∨ x = v) (b := m)
    (by dfn) (by
      rintro x (k | k)
      · exact k.2
      · exact k ▸ m2)
  refine ⟨v, ⟨r, (hr v).2 (.inr rfl), fun x hx => ?_⟩, hv⟩
  rcases (hr x).1 hx with k | k
  · exact ⟨k.1.can, fun y hy => (hr y).2 (.inl ⟨k.1.mem hy, fun l => k.2 (C.trans l (Q_lt hy))⟩)⟩
  · subst k
    refine ⟨cv, fun y hy => (hr y).2 (.inl ⟨hV y ((hv y).1 hy), ?_⟩)⟩
    exact le_trans (hb y ((hv y).1 hy)) m1

/-- The interpreted universe. -/
def Sets (C : SetChain U s) : Type u := {v : U // C.InV v}
def Mem (C : SetChain U s) (x y : C.Sets) : Prop := C.Q y.1 x.1

theorem Sets.ext {a b : C.Sets} (h : ∀ x, C.Mem x a ↔ C.Mem x b) : a = b :=
  Subtype.ext <| a.2.can.ext b.2.can fun x =>
    ⟨fun k => (h ⟨x, a.2.mem k⟩).1 k, fun k => (h ⟨x, b.2.mem k⟩).2 k⟩

/-- Comprehension for bounded classes, stated in the interpreted universe. -/
theorem sets_of {A : U → Prop} (hA : C.Def Any (fun e : Fin 1 → U => A (e 0))) {b : U}
    (hb : ∀ x, A x → ¬C.lt b x) : ∃ v : C.Sets, ∀ x : C.Sets, C.Mem x v ↔ A x.1 := by
  have hI := avail_InV (C := C)
  obtain ⟨v, i, hv⟩ := exists_set (C := C) (A := fun x => A x ∧ C.InV x) (b := b)
    (.and hA (.una hI (.var 0))) (fun x k => hb x k.1) (fun x k => k.2)
  exact ⟨⟨v, i⟩, fun x => (hv x.1).trans ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩⟩

/-- Formulas about the interpreted universe are definable on labels. -/
theorem def_holds : ∀ {n m} (φ : SetFml n) (f : Fin n → (Fin m → U) → U), (∀ i, Term Any (f i)) →
    ∃ P : (Fin m → U) → Prop, C.Def Any P ∧ ∀ (e : Fin m → U) (g : Fin n → C.Sets),
      (∀ i, (g i).1 = f i e) → (P e ↔ φ.Holds C.Mem g)
  | _, _, .mem i j, f, hf => ⟨_, .rel avail_Q (hf j) (hf i), fun e g h => by
      rw [← h i, ← h j]; exact Iff.rfl⟩
  | _, _, .eq i j, f, hf => ⟨_, .eq (hf i) (hf j), fun e g h => by
      rw [← h i, ← h j]; exact ⟨fun k => Subtype.ext k, fun k => congrArg Subtype.val k⟩⟩
  | _, _, .and φ ψ, f, hf => by
    obtain ⟨P, hP, h⟩ := def_holds φ f hf
    obtain ⟨P', hP', h'⟩ := def_holds ψ f hf
    exact ⟨_, hP.and hP', fun e g k => and_congr (h e g k) (h' e g k)⟩
  | _, _, .not φ, f, hf => by
    obtain ⟨P, hP, h⟩ := def_holds φ f hf
    exact ⟨_, hP.not, fun e g k => not_congr (h e g k)⟩
  | n, m, .ex φ, f, hf => by
    obtain ⟨P, hP, h⟩ := def_holds (m := m+1) φ
      (fun i => Fin.cases (fun e => e 0) (fun i e => f i (fun j => e j.succ)) i) (fun i => by
        refine Fin.cases (.var 0) (fun i => ?_) i
        rcases hf i with ⟨j, h⟩ | ⟨c, hc, h⟩
        · exact .inl ⟨j.succ, by simp only [Fin.cases_succ, h]⟩
        · exact .inr ⟨c, hc, by simp only [Fin.cases_succ, h]⟩)
    have hI := avail_InV (C := C)
    refine ⟨fun e => ∃ x, C.InV x ∧ P (push x e), .ex (.and (.una hI (.var 0)) ?_), fun e g k => ?_⟩
    · refine hP.iff fun e => ?_
      have : push (e 0) (fun i => e i.succ) = e := funext fun i => Fin.cases rfl (fun _ => rfl) i
      rw [this]
    · have key : ∀ x : C.Sets, P (push x.1 e) ↔ φ.Holds C.Mem (push x g) := fun x =>
        h _ _ fun i => Fin.cases rfl (fun i => k i) i
      exact ⟨fun ⟨x, i, p⟩ => ⟨⟨x, i⟩, (key ⟨x, i⟩).1 p⟩, fun ⟨x, p⟩ => ⟨x.1, x.2, (key x).2 p⟩⟩

/-- Collection for all definitions on labels. -/
theorem sets_collect {R : U → U → Prop} (hR : C.Def Any (fun e : Fin 2 → U => R (e 0) (e 1)))
    (a : C.Sets) (tot : ∀ x : C.Sets, C.Mem x a → ∃ y : C.Sets, R x.1 y.1) :
    ∃ b : C.Sets, ∀ x : C.Sets, C.Mem x a → ∃ y : C.Sets, C.Mem y b ∧ R x.1 y.1 := by
  have hI := avail_InV (C := C)
  have hQ := avail_Q (C := C)
  have aa : Any a.1 := trivial
  obtain ⟨b, hb⟩ := collect (C := C) (R := fun x y => C.Q a.1 x → C.InV y ∧ R x y)
    (.imp (.rel hQ (.con aa) (.var 0)) (.and (.una hI (.var 1)) hR)) a.1 (by
      intro x _
      by_cases k : C.Q a.1 x
      · obtain ⟨y, r⟩ := tot ⟨x, a.2.mem k⟩ k
        exact ⟨y.1, fun _ => ⟨y.2, r⟩⟩
      · exact ⟨x, fun h => absurd h k⟩)
  have ab : Any b := trivial
  obtain ⟨v, hv⟩ := sets_of (C := C) (A := fun y => ¬C.lt b y) (b := b) (by dfn) fun _ k => k
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨y, ly, r⟩ := hb x.1 (lt_le (Q_lt hx))
  obtain ⟨i, r⟩ := r hx
  exact ⟨⟨y, i⟩, (hv ⟨y, i⟩).2 ly, r⟩

theorem sets_pair (a b : C.Sets) : ∃ c : C.Sets, ∀ x, C.Mem x c ↔ x = a ∨ x = b := by
  have aa : Any a.1 := trivial
  have ab : Any b.1 := trivial
  obtain ⟨m, m1, m2⟩ := exists_ub (C := C) a.1 b.1
  obtain ⟨c, hc⟩ := sets_of (C := C) (A := fun x => x = a.1 ∨ x = b.1) (b := m) (by dfn) (by
    rintro x (k | k)
    · exact k ▸ m1
    · exact k ▸ m2)
  exact ⟨c, fun x => (hc x).trans ⟨fun h => h.imp Subtype.ext Subtype.ext,
    fun h => h.imp (congrArg _) (congrArg _)⟩⟩

theorem sets_kpair (x y : C.Sets) : ∃ p, IsPair C.Mem p x y := by
  obtain ⟨u, hu⟩ := sets_pair x x
  obtain ⟨v, hv⟩ := sets_pair x y
  obtain ⟨p, hp⟩ := sets_pair u v
  refine ⟨p, fun z => (hp z).trans ⟨?_, ?_⟩⟩
  · rintro (rfl | rfl)
    · exact .inl fun w => (hu w).trans ⟨fun h => h.elim id id, .inl⟩
    · exact .inr hv
  · rintro (h | h)
    · exact .inl (Sets.ext fun w => (h w).trans ((hu w).trans ⟨fun h => h.elim id id, .inl⟩).symm)
    · exact .inr (Sets.ext fun w => (h w).trans (hv w).symm)

theorem pair_inj {p x y x' y' : C.Sets} (h : IsPair C.Mem p x y) (k : IsPair C.Mem p x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨u, hu⟩ := sets_pair x x
  obtain ⟨v, hv⟩ := sets_pair x y
  obtain ⟨u', hu'⟩ := sets_pair x' x'
  obtain ⟨v', hv'⟩ := sets_pair x' y'
  have a := (k u).1 ((h u).2 (.inl fun w => (hu w).trans ⟨fun h => h.elim id id, .inl⟩))
  have b := (k v).1 ((h v).2 (.inr hv))
  have c := (h v').1 ((k v').2 (.inr hv'))
  have e : x' = x := by
    rcases a with a | a
    · exact ((hu x').1 ((a x').2 rfl)).elim id id
    · exact ((hu x').1 ((a x').2 (.inl rfl))).elim id id
  subst e
  refine ⟨rfl, ?_⟩
  have yv := (hv y).2 (.inr rfl)
  have yv' := (hv' y').2 (.inr rfl)
  have p1 : y = x' ∨ y = y' := by
    rcases b with b | b
    · exact .inl ((b y).1 yv)
    · exact (b y).1 yv
  have p2 : y' = x' ∨ y' = y := by
    rcases c with c | c
    · exact .inl ((c y').1 yv')
    · exact (c y').1 yv'
  rcases p1 with q | q
  · rcases p2 with r | r
    · exact q.trans r.symm
    · exact r.symm
  · exact q

/-- Being a pair is definable on labels. -/
theorem def_pair : ∃ P : U → U → U → Prop,
    C.Def Any (fun e : Fin 3 → U => P (e 0) (e 1) (e 2)) ∧
      ∀ p x y : C.Sets, P p.1 x.1 y.1 ↔ IsPair C.Mem p x y := by
  have hI := avail_InV (C := C)
  have hQ := avail_Q (C := C)
  refine ⟨fun p x y => ∀ z, C.InV z → (C.Q p z ↔ (∀ v, C.InV v → (C.Q z v ↔ v = x)) ∨
    ∀ v, C.InV v → (C.Q z v ↔ v = x ∨ v = y)), by dfn, fun p x y => ?_⟩
  have eq : ∀ {v w : C.Sets}, v.1 = w.1 ↔ v = w := ⟨Subtype.ext, congrArg _⟩
  constructor
  · intro h z
    refine (h z.1 z.2).trans (or_congr ⟨fun k v => ?_, fun k v i => ?_⟩ ⟨fun k v => ?_, fun k v i => ?_⟩)
    · exact (k v.1 v.2).trans eq
    · exact (k ⟨v, i⟩).trans (eq (v := ⟨v, i⟩)).symm
    · exact (k v.1 v.2).trans (or_congr eq eq)
    · exact (k ⟨v, i⟩).trans (or_congr (eq (v := ⟨v, i⟩)) (eq (v := ⟨v, i⟩))).symm
  · intro h z i
    refine (h ⟨z, i⟩).trans (or_congr ⟨fun k v i => ?_, fun k v => ?_⟩ ⟨fun k v i => ?_, fun k v => ?_⟩)
    · exact (k ⟨v, i⟩).trans (eq (v := ⟨v, i⟩)).symm
    · exact (k v.1 v.2).trans eq
    · exact (k ⟨v, i⟩).trans (or_congr (eq (v := ⟨v, i⟩)) (eq (v := ⟨v, i⟩))).symm
    · exact (k v.1 v.2).trans (or_congr eq eq)

end Samples.SetChain
