import Mathlib.Order.Basic
import Internal

/-! An ultraproduct of stages is a chain with all the clauses. This is the
argument of `Lists`, for labels of any type. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

/-- Stages of unbounded length on one type of labels. -/
structure Stages (U : Type u) where
  S : ℕ → Stage U
  long : ∀ k, k ≤ (S k).d

/-- A minimum of finitely many integer values. -/
theorem Stage.exists_prod {U : Type u} (S : Stage U) {i A B} (hi : i < S.d)
    (hA : S.Vis (i+1) A) (hB : S.Vis (i+1) B) : ∃ T, S.Vis i T ∧ ∀ x y, S.D i x → S.D i y →
      (∃ z, S.D (i+1) z ∧ T x y = A x z + B z y) ∧ ∀ z, S.D (i+1) z → T x y ≤ A x z + B z y := by
  obtain ⟨L, hL⟩ := S.bounded hA
  obtain ⟨L', hL'⟩ := S.bounded hB
  have h : ∀ x y, ∃ t : ℤ, S.D i x → S.D i y → (∃ z, S.D (i+1) z ∧ t = A x z + B z y) ∧
      ∀ z, S.D (i+1) z → t ≤ A x z + B z y := fun x y => by
    by_cases k : S.D i x ∧ S.D i y
    · obtain ⟨z, hz, l⟩ := exists_min (S.D (i+1)) (fun z => A x z + B z y + L + L')
        ⟨S.p, S.mono_le (Nat.zero_le _) S.p_mem⟩ fun z hz => by
          have := hL x z (S.mono k.1) hz; have := hL' z y hz (S.mono k.2); omega
      exact ⟨A x z + B z y, fun _ _ => ⟨⟨z, hz, rfl⟩, fun w hw => by have := l w hw; omega⟩⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ k⟩
  choose T hT using h
  exact ⟨T, S.prod hi hA hB hT, hT⟩

namespace Stages
variable {U : Type u} (L : Stages U) (F : Ultra)

/-- The samples without their tables. -/
def levels : Levels U := ⟨fun k => (L.S k).level, L.long⟩
def tables (k : ℕ) : LevelTables (L.levels.S k) := (L.S k).tables
variable {L F}
open Levels

variable (L F) in
noncomputable def rule (n : ℕ) : Rule (L.levels.Point F) where
  lt := L.levels.lt F
  irrefl := lt_irrefl
  trans := lt_trans
  tri := lt_tri
  d := n
  D := L.levels.D F
  mono := mono
  p := L.levels.p F
  q := L.levels.q F
  p_mem := p_mem
  q_mem := q_mem
  p_lt_q := p_lt_q
  p_le := p_le
  Vis := Levels.Vis L.tables F
  ext := fun e ⟨B, v, h⟩ => ⟨B, v, fun x y hx hy => e x y hx hy ▸ h x y hx hy⟩
  const {i} c _ := ⟨fun _ _ _ => c, F.mono (fun k h => (L.S k).const c h) (deep (L := L.levels) i), fun _ _ _ _ => F.all fun _ => rfl⟩
  add := fun ⟨B, v, h⟩ ⟨B', v', h'⟩ => ⟨fun k x y => B k x y + B' k x y,
    F.mono (fun k h => (L.S k).add h.1 h.2) (F.and v v'), fun x y hx hy =>
      F.mono (fun _ h => by dsimp only; rw [h.1, h.2]) (F.and (h x y hx hy) (h' x y hx hy))⟩
  smul := fun c ⟨B, v, h⟩ => ⟨fun k x y => c * B k x y, F.mono (fun k h => (L.S k).smul c h) v,
    fun x y hx hy => F.mono (fun _ h => by dsimp only; rw [h]) (h x y hx hy)⟩
  vis_lt {i} _ := vis_bit (T := L.tables) (F.mono (fun k h => (L.S k).vis_lt h) (deep (L := L.levels) i))
  vis_gt {i} _ := vis_bit (T := L.tables) (F.mono (fun k h => (L.S k).vis_gt h) (deep (L := L.levels) i))
  prod := by
    rintro i A A' S _ ⟨B, v, h⟩ ⟨B', v', h'⟩ sp
    let Q k (S : U → U → ℤ) := (L.S k).Vis i S ∧ ∀ x y, (L.levels.S k).D i x → (L.levels.S k).D i y →
      (∃ z, (L.levels.S k).D (i+1) z ∧ S x y = B k x z + B' k z y) ∧
        ∀ z, (L.levels.S k).D (i+1) z → S x y ≤ B k x z + B' k z y
    let P k := if q : ∃ S, Q k S then q.choose else fun _ _ => 0
    have hP : F.big fun k => Q k (P k) := F.mono (fun k h => by
      have q : ∃ S, Q k S := (L.S k).exists_prod (Nat.lt_of_succ_le h.1) h.2.1 h.2.2
      have e : P k = q.choose := dite_eq_left q
      rw [e]; exact q.choose_spec) (F.and (deep (L := L.levels) (i+1)) (F.and v v'))
    refine ⟨P, F.mono (fun _ h => h.1) hP, fun x y hx hy => ?_⟩
    obtain ⟨⟨z, hz, e⟩, l⟩ := sp x y hx hy
    obtain ⟨m, hm, em⟩ := big_ex.1 (F.mono (fun k h => (h.1.2 (x.at_ k) (y.at_ k) h.2.1 h.2.2).1) (F.and hP (F.and hx hy)))
    have := l m hm
    refine F.mono ?_ (F.and (F.and hP (F.and hx hy)) (F.and em (F.and hz (F.and (F.and (h x z (mono hx) hz) (h' z y hz (mono hy)))
      (F.and (h x m (mono hx) hm) (h' m y hm (mono hy)))))))
    rintro k ⟨⟨q, dx, dy⟩, em, hz, ⟨a, b⟩, c, d⟩
    have := (q.2 (x.at_ k) (y.at_ k) dx dy).2 _ hz
    omega
  E := L.levels.E F
  E_lt := E_lt
  vis_E {i} _ := by
    have v := F.mono (fun k h => (L.S k).vis_E (i := i) h) (deep (L := L.levels) (F := F) (i+5))
    exact ⟨vis_bit (T := L.tables) (F.mono (fun _ h => h.1) v), vis_bit (T := L.tables) (F.mono (fun _ h => h.2) v)⟩
  first := by
    rintro i A a _ ha ⟨⟨B, h⟩, _⟩ _
    obtain ⟨m, hm, r⟩ := request (F.mp (F.and (deep (L := L.levels) (i+2)) (F.and ha h.1))
      fun k ⟨d, ha, v⟩ => (L.tables k).first d ha v)
    obtain ⟨r1, r2⟩ := F.big_and.1 r
    exact ⟨m, hm, (face h (mono2 ha) m).2 r1, fun x hx => F.big_not.1 (F.mono (fun k h => h.1 _ h.2) (F.and r2 ((face h (mono2 ha) x).1 hx)))⟩
  row := by
    rintro i A a _ ha ⟨⟨B, h⟩, _⟩ _ b
    exact Levels.row h ha b

variable (L F) in
/-- The ultraproduct with its standard stages. -/
noncomputable def base : Chain (L.levels.Point F) where
  at_ := L.rule F
  depth _ := rfl
  lt := L.levels.lt F
  E := L.levels.E F
  D := L.levels.D F
  Vis := Levels.Vis L.tables F
  lt_eq _ := rfl
  E_eq _ := rfl
  D_eq _ := rfl
  Vis_eq _ := rfl
  cover x := x.2

variable (L F) in
/-- **Compactness for stages.** -/
noncomputable def chain {s : ℕ} (h : ∀ k, (L.S k).tables.Six s) : ClauseChain (L.levels.Point F) s where
  toChain := L.base F
  limit := limit
  top := tops
  late := fun ha ⟨⟨_, k⟩, _⟩ b => rows h k ha b
  empty := empties h
  six := fun hc tc ⟨⟨_, k⟩, _⟩ ab cert => Levels.six h hc tc k ab cert

variable (L F) in
/-- Compactness for the diameter-edge condition. -/
noncomputable def edgeChain {r s : ℕ} (hp : ∀ k, (L.S k).EdgeCert r s) : EdgeChain (L.levels.Point F) r s where
  toChain := L.base F
  limit := limit
  edge := by
    rintro i A b hb ⟨⟨B, h⟩, _⟩ ⟨x, hx⟩ ⟨hYb, h0, lb, nest⟩
    have fc := face h (mono2 hb)
    have a1 : F.big fun k => ∀ t, (L.levels.S k).D (i+r) t →
        (L.levels.S k).Face (i+2) (B k) (b.at_ k) t → (L.levels.S k).E t (b.at_ k) :=
      big_all.2 fun t ht => F.big_imp.2 fun f => hYb t ⟨ht, (fc t).2 f⟩
    have a2 : F.big fun k => ∀ t, (L.levels.S k).D (i+r) t → ∀ t', (L.levels.S k).D (i+r) t' →
        (L.levels.S k).Face (i+2) (B k) (b.at_ k) t →
        (L.levels.S k).Face (i+2) (B k) (b.at_ k) t' → t ≠ t' →
        (∃ x, (L.levels.S k).D (i+r+1+s) x ∧ ¬(L.levels.S k).lt (h0.at_ k) x ∧ ¬((L.levels.S k).E t x ↔ (L.levels.S k).E t' x)) ∧
          ((∀ x, (L.levels.S k).D (i+r+1+s) x → ¬(L.levels.S k).lt (h0.at_ k) x → (L.levels.S k).E t x → (L.levels.S k).E t' x) ∨
            ∀ x, (L.levels.S k).D (i+r+1+s) x → ¬(L.levels.S k).lt (h0.at_ k) x → (L.levels.S k).E t' x → (L.levels.S k).E t x) := by
      refine big_all.2 fun t ht => big_all.2 fun t' ht' => F.big_imp.2 fun f => F.big_imp.2 fun f' =>
        F.big_imp.2 fun ne => F.big_and.2 ?_
      obtain ⟨⟨x, hx, l, d⟩, o⟩ := nest t t' ⟨ht, (fc t).2 f⟩ ⟨ht', (fc t').2 f'⟩
        fun e => F.big_not.1 ne (big_eq.2 e)
      refine ⟨big_ex.2 ⟨x, hx, F.and (F.big_not.2 l) (F.big_not.2 fun e => d (F.big_iff.1 e))⟩,
        F.big_or.2 (o.imp (fun o => ?_) fun o => ?_)⟩ <;>
      exact big_all.2 fun x hx => F.big_imp.2 fun l => F.big_imp.2 (o x hx (F.big_not.1 l))
    obtain ⟨g, hg, l⟩ := request (L := L.levels) (i := i+1)
      (P := fun k g => ∀ x, (L.levels.S k).Face (i+2) (B k) (b.at_ k) x → (L.levels.S k).lt x g) (F.mp (F.and (deep (L := L.levels) (i+2)) (F.and hb (F.and h.1
        (F.and ((fc x).1 hx) (F.and a1 (F.and lb a2))))))
      fun k ⟨d, hb, v, f, a1, lb, a2⟩ => hp k d hb v ⟨_, f⟩ ⟨fun t ht => a1 t ht.1 ht.2, h0.at_ k, lb,
        fun t t' ht ht' ne => a2 t ht.1 t' ht'.1 ht.2 ht'.2 ne⟩)
    exact ⟨g, hg, fun x hx => F.mono (fun k h => h.1 _ h.2) (F.and l ((fc x).1 hx))⟩

end Stages
end Samples
