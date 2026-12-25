import Mathlib.Order.Defs.LinearOrder
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Omega

/-! Definable classes in a model of ZF without Power Set. Classes are definable with parameters. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

/-- A model of ZF without Power Set. Choice is not assumed. -/
class Uni (M : Type u) where
  mem : M → M → Prop
  ax : ZFminus mem

namespace Uni
infix:50 " ε " => Uni.mem
variable {M : Type u} [Uni M]

theorem axm : ZFminus (Uni.mem (M := M)) := ax

/-- A variable or a constant. -/
def Vt {n} (f : (Fin n → M) → M) : Prop := (∃ i, f = fun e => e i) ∨ ∃ c, f = fun _ => c

/-- First-order definability with parameters. -/
inductive Cl : {n : ℕ} → ((Fin n → M) → Prop) → Prop
  | mem {n} {f g : (Fin n → M) → M} : Vt f → Vt g → Cl fun e => f e ε g e
  | eq {n} {f g : (Fin n → M) → M} : Vt f → Vt g → Cl fun e => f e = g e
  | and {n} {P Q : (Fin n → M) → Prop} : Cl P → Cl Q → Cl fun e => P e ∧ Q e
  | not {n} {P : (Fin n → M) → Prop} : Cl P → Cl fun e => ¬P e
  | ex {n} {P : (Fin n → M) → M → Prop} :
      Cl (fun e : Fin (n+1) → M => P (fun i => e i.succ) (e 0)) → Cl fun e => ∃ x, P e x

theorem Vt.var {n} (i : Fin n) : Vt fun e : Fin n → M => e i := .inl ⟨i, rfl⟩
theorem Vt.con {n} (c : M) : Vt fun _ : Fin n → M => c := .inr ⟨c, rfl⟩
theorem Vt.sub {n m} {τ : (Fin n → M) → M} (h : Vt τ) {f : Fin n → (Fin m → M) → M} (hf : ∀ i, Vt (f i)) :
    Vt fun e => τ fun i => f i e := by
  rcases h with ⟨i, rfl⟩ | ⟨c, rfl⟩
  · exact hf i
  · exact .con c

namespace Cl
variable {n : ℕ} {P Q : (Fin n → M) → Prop}
theorem iff (h : Cl P) (e : ∀ x, P x ↔ Q x) : Cl Q := (funext fun x => propext (e x) : P = Q) ▸ h
theorem or (h : Cl P) (k : Cl Q) : Cl fun e => P e ∨ Q e := (h.not.and k.not).not.iff fun e => by tauto
theorem imp (h : Cl P) (k : Cl Q) : Cl fun e => P e → Q e := (h.and k.not).not.iff fun e => by tauto
theorem bi (h : Cl P) (k : Cl Q) : Cl fun e => P e ↔ Q e := ((h.imp k).and (k.imp h)).iff fun e => by tauto
theorem all {P : (Fin n → M) → M → Prop} (h : Cl fun e : Fin (n+1) → M => P (fun i => e i.succ) (e 0)) :
    Cl fun e => ∀ x, P e x := (ex (P := fun e x => ¬P e x) h.not).not.iff fun _ => not_exists_not
theorem const (p : Prop) : Cl fun _ : Fin n → M => p := by
  obtain ⟨z, _⟩ := (axm (M := M)).exists_zero
  by_cases h : p
  · exact (eq (.con z) (.con z)).iff fun _ => ⟨fun _ => h, fun _ => rfl⟩
  · exact (eq (.con z) (.con z)).not.iff fun _ => ⟨fun k => absurd rfl k, fun k => absurd k h⟩
theorem fin_ex {ι : Type*} [Finite ι] {P : ι → (Fin n → M) → Prop} (h : ∀ j, Cl (P j)) : Cl fun e => ∃ j, P j e := by
  have fin : ∀ {m} {P : Fin m → (Fin n → M) → Prop}, (∀ j, Cl (P j)) → Cl fun e => ∃ j, P j e := by
    intro m
    induction m with
    | zero => exact fun _ => (const False).iff fun _ => ⟨False.elim, fun ⟨j, _⟩ => j.elim0⟩
    | succ m ih =>
      intro P h
      exact ((h 0).or (ih fun j => h j.succ)).iff fun e => (Fin.exists_fin_succ (P := fun j => P j e)).symm
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin ι
  exact (fin fun j => h (g.symm j)).iff fun e =>
    ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨g i, by rwa [g.symm_apply_apply]⟩⟩
theorem fin_all {ι : Type*} [Finite ι] {P : ι → (Fin n → M) → Prop} (h : ∀ j, Cl (P j)) : Cl fun e => ∀ j, P j e :=
  (fin_ex fun j => (h j).not).not.iff fun _ => not_exists_not

/-- Substitution of variables and constants. -/
theorem sub (h : Cl P) : ∀ {m} {f : Fin n → (Fin m → M) → M}, (∀ i, Vt (f i)) → Cl fun e => P fun i => f i e := by
  induction h with
  | mem a b => intro m f hf; exact .mem (a.sub hf) (b.sub hf)
  | eq a b => intro m f hf; exact .eq (a.sub hf) (b.sub hf)
  | and _ _ a b => intro m f hf; exact .and (a hf) (b hf)
  | not _ a => intro m f hf; exact .not (a hf)
  | @ex n P _ a =>
    intro m f hf
    let g : Fin (n+1) → (Fin (m+1) → M) → M := fun i => Fin.cases (fun e => e 0) (fun i e => f i fun j => e j.succ) i
    have hg : ∀ i, Vt (g i) := fun i => Fin.cases (.var 0) (fun i => (hf i).sub fun j => .var j.succ) i
    exact .ex (P := fun e x => P (fun i => f i e) x) (a hg)

/-- A definable class is given by a formula with parameters. -/
theorem formula (h : Cl P) : ∃ L : List M, ∀ {m} (f : Fin n → Fin m) (k : M → Fin m), ∃ ψ : SetFml m,
    ∀ e : Fin m → M, (∀ c ∈ L, e (k c) = c) → (ψ.Holds Uni.mem e ↔ P fun i => e (f i)) := by
  have term : ∀ {n} {τ : (Fin n → M) → M}, Vt τ → ∃ L : List M, ∀ {m} (f : Fin n → Fin m) (k : M → Fin m),
      ∃ i : Fin m, ∀ e : Fin m → M, (∀ c ∈ L, e (k c) = c) → e i = τ fun i => e (f i) := by
    rintro n τ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨[], fun f k => ⟨f i, fun _ _ => rfl⟩⟩
    · exact ⟨[c], fun f k => ⟨k c, fun _ h => h c (List.mem_singleton.2 rfl)⟩⟩
  have spl : ∀ {A B : List M} {m} {e : Fin m → M} {k : M → Fin m}, (∀ c ∈ A ++ B, e (k c) = c) →
      (∀ c ∈ A, e (k c) = c) ∧ ∀ c ∈ B, e (k c) = c := fun h =>
    ⟨fun c hc => h c (List.mem_append_left _ hc), fun c hc => h c (List.mem_append_right _ hc)⟩
  induction h with
  | mem a b =>
    obtain ⟨A, a⟩ := term a; obtain ⟨B, b⟩ := term b
    refine ⟨A ++ B, fun f k => ?_⟩
    obtain ⟨i, a⟩ := a f k; obtain ⟨j, b⟩ := b f k
    exact ⟨.mem i j, fun e h => by show e i ε e j ↔ _; rw [a e (spl h).1, b e (spl h).2]⟩
  | eq a b =>
    obtain ⟨A, a⟩ := term a; obtain ⟨B, b⟩ := term b
    refine ⟨A ++ B, fun f k => ?_⟩
    obtain ⟨i, a⟩ := a f k; obtain ⟨j, b⟩ := b f k
    exact ⟨.eq i j, fun e h => by show e i = e j ↔ _; rw [a e (spl h).1, b e (spl h).2]⟩
  | and _ _ a b =>
    obtain ⟨A, a⟩ := a; obtain ⟨B, b⟩ := b
    refine ⟨A ++ B, fun f k => ?_⟩
    obtain ⟨φ, a⟩ := a f k; obtain ⟨ψ, b⟩ := b f k
    exact ⟨.and φ ψ, fun e h => and_congr (a e (spl h).1) (b e (spl h).2)⟩
  | not _ a =>
    obtain ⟨A, a⟩ := a
    refine ⟨A, fun f k => ?_⟩
    obtain ⟨φ, a⟩ := a f k
    exact ⟨.not φ, fun e h => not_congr (a e h)⟩
  | @ex n P _ a =>
    obtain ⟨A, a⟩ := a
    refine ⟨A, fun f k => ?_⟩
    obtain ⟨φ, a⟩ := a (fun i => Fin.cases 0 (fun i => (f i).succ) i) fun c => (k c).succ
    exact ⟨.ex φ, fun e h => exists_congr fun x => a (push x e) h⟩
end Cl

def C1 (P : M → Prop) : Prop := Cl fun e : Fin 1 → M => P (e 0)
def C2 (P : M → M → Prop) : Prop := Cl fun e : Fin 2 → M => P (e 0) (e 1)
def C3 (P : M → M → M → Prop) : Prop := Cl fun e : Fin 3 → M => P (e 0) (e 1) (e 2)

theorem Cl.of1 {P : M → Prop} (h : C1 P) {n} {f : (Fin n → M) → M} (a : Vt f) : Cl fun e => P (f e) :=
  Cl.sub h (f := fun _ => f) fun _ => a
theorem Cl.of2 {P : M → M → Prop} (h : C2 P) {n} {f g : (Fin n → M) → M} (a : Vt f) (b : Vt g) :
    Cl fun e => P (f e) (g e) :=
  Cl.sub h (f := fun i => Fin.cases f (fun _ => g) i) fun i => Fin.cases a (fun _ => b) i
theorem Cl.of3 {P : M → M → M → Prop} (h : C3 P) {n} {f g k : (Fin n → M) → M} (a : Vt f) (b : Vt g) (c : Vt k) :
    Cl fun e => P (f e) (g e) (k e) :=
  Cl.sub h (f := fun i => Fin.cases f (fun i => Fin.cases g (fun _ => k) i) i)
    fun i => Fin.cases a (fun i => Fin.cases b (fun _ => c) i) i

syntax "vt" : tactic
macro_rules | `(tactic| vt) => `(tactic| first | exact Vt.var _ | exact Vt.con _)
/-- Proves definability. New predicates are added to `cl_atom`. -/
syntax "cl_atom" : tactic
macro_rules | `(tactic| cl_atom) => `(tactic| exact Cl.const _)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (by assumption) ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (by assumption) ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of3 (by assumption) ?_ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible apply Cl.mem) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible apply Cl.eq) <;> vt)
syntax "cl" : tactic
macro_rules | `(tactic| cl) => `(tactic| repeat' (first
  | cl_atom
  | with_reducible apply Cl.and
  | with_reducible apply Cl.or
  | with_reducible apply Cl.bi
  | with_reducible apply Cl.not
  | with_reducible apply Cl.ex
  | with_reducible apply Cl.all
  | with_reducible apply Cl.imp))

/-! ### The schemas for definable classes -/

theorem params (L : List M) (r : ℕ) : ∃ (p : Fin L.length → M) (k : M → Fin (L.length + (r+1))),
    ∀ e : Fin (L.length + (r+1)) → M, (∀ i : Fin L.length, e ⟨i.1 + (r+1), by omega⟩ = p i) → ∀ c ∈ L, e (k c) = c := by
  refine ⟨L.get, fun c => if h : ∃ i : Fin L.length, L.get i = c then ⟨h.choose.1 + (r+1), by omega⟩ else ⟨0, by omega⟩,
    fun e he c hc => ?_⟩
  have h : ∃ i : Fin L.length, L.get i = c := List.mem_iff_get.1 hc
  dsimp only; rw [dite_eq_left h, he]; exact h.choose_spec

theorem sep {P : M → Prop} (h : C1 P) (a : M) : ∃ b, ∀ x, x ε b ↔ x ε a ∧ P x := by
  obtain ⟨L, h⟩ := h.formula
  obtain ⟨p, k, hk⟩ := params L 0
  obtain ⟨φ, h⟩ := h (fun _ => (0 : Fin (L.length+1))) k
  obtain ⟨b, hb⟩ := axm.separation φ p a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => h (push x p) (hk _ fun _ => rfl))⟩

theorem coll {R : M → M → Prop} (h : C2 R) (a : M) (t : ∀ x, x ε a → ∃ y, R x y) :
    ∃ b, ∀ x, x ε a → ∃ y, y ε b ∧ R x y := by
  obtain ⟨L, h⟩ := h.formula
  obtain ⟨p, k, hk⟩ := params L 1
  obtain ⟨φ, h⟩ := h (fun i => Fin.cases (1 : Fin (L.length+2)) (fun _ => 0) i) k
  have h : ∀ x y, φ.Holds Uni.mem (push y (push x p)) ↔ R x y := fun x y => h (push y (push x p)) (hk _ fun _ => rfl)
  obtain ⟨b, hb⟩ := axm.collection φ p a fun x hx => (t x hx).imp fun y => (h x y).2
  exact ⟨b, fun x hx => (hb x hx).imp fun y r => ⟨r.1, (h x y).1 r.2⟩⟩

theorem ext {a b : M} (h : ∀ x, x ε a ↔ x ε b) : a = b := axm.extensionality a b h
theorem irr (x : M) : ¬x ε x := axm.irrefl x

/-- Nonempty definable classes have members of least rank, in the form of
induction on membership. -/
theorem mem_ind {P : M → Prop} (h : C1 P) (s : ∀ x, (∀ y, y ε x → P y) → P x) (x : M) : P x := by
  -- the counterexamples within a transitive set
  have tc : ∃ a, x ε a ∧ ∀ y, y ε a → ∀ z, z ε y → z ε a := by
    have dU : C2 fun y z : M => ∀ w, w ε z ↔ ∃ v, v ε y ∧ w ε v := by show Cl _; cl
    have un := (axm (M := M)).union
    have hs : ∀ y : M, ∃ z, ∀ w, w ε z ↔ ∃ v, v ε y ∧ w ε v := un
    let G := fun y z : M => ∀ w, w ε z ↔ ∃ v, v ε y ∧ w ε v
    obtain ⟨x0, hx0⟩ := (axm (M := M)).pairing x x
    have dR : C2 fun n c : M => Rec Uni.mem G x0 n c := by
      show Cl fun e : Fin 2 → M => ∃ f, (∀ x y, (∃ p, (∀ z, z ε p ↔ (∀ v, v ε z ↔ v = x) ∨ ∀ v, v ε z ↔ v = x ∨ v = y) ∧ p ε f) →
        (∀ y, ¬y ε x) → y = x0) ∧ (∀ x x' y', (∀ z, z ε x' ↔ z ε x ∨ z = x) →
          (∃ p, (∀ z, z ε p ↔ (∀ v, v ε z ↔ v = x') ∨ ∀ v, v ε z ↔ v = x' ∨ v = y') ∧ p ε f) →
          ∃ y, (∃ p, (∀ z, z ε p ↔ (∀ v, v ε z ↔ v = x) ∨ ∀ v, v ε z ↔ v = x ∨ v = y) ∧ p ε f) ∧
            ∀ w, w ε y' ↔ ∃ v, v ε y ∧ w ε v) ∧
        ∃ p, (∀ z, z ε p ↔ (∀ v, v ε z ↔ v = e 0) ∨ ∀ v, v ε z ↔ v = e 0 ∨ v = e 1) ∧ p ε f
      cl
    obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
    obtain ⟨b, hb⟩ := coll (R := fun n c => (∃ c, Rec Uni.mem G x0 n c) → Rec Uni.mem G x0 n c) (by show Cl _; cl) w
      fun n _ => by
        by_cases q : ∃ c, Rec Uni.mem G x0 n c
        · exact q.imp fun _ h _ => h
        · exact ⟨x0, fun h => absurd h q⟩
    -- the union of all the values at members of an inductive set
    obtain ⟨b', hb'⟩ := sep (P := fun c => ∃ n, n ε w ∧ Rec Uni.mem G x0 n c) (by show Cl _; cl) b
    obtain ⟨a, ha⟩ := un b'
    -- values are unique on the least inductive set
    obtain ⟨w', hw'⟩ := sep (P := fun n => ∃ c, Rec Uni.mem G x0 n c ∧ ∀ c', Rec Uni.mem G x0 n c' → c' = c)
      (by show Cl _; cl) w
    have zero : z ε w' := (hw' z).2 ⟨zw, x0, (axm.rec_zero hz).2 rfl, fun c' h => (axm.rec_zero hz).1 h⟩
    have gu : ∀ {y z z' : M}, G y z → G y z' → z' = z := fun h h' => ext fun w => (h' w).trans (h w).symm
    have succ : ∀ n n', n ε w' → IsSucc Uni.mem n n' → n' ε w' := fun n n' hn sn => by
      obtain ⟨nw, c, hc, uc⟩ := (hw' n).1 hn
      obtain ⟨m, mw, hm⟩ := hw n nw
      obtain rfl : m = n' := axm.succ_unique hm sn
      obtain ⟨c', hc'⟩ := hs c
      refine (hw' m).2 ⟨mw, c', (axm.rec_succ sn).2 ⟨c, hc, hc'⟩, fun c'' h => ?_⟩
      obtain ⟨y, hy, g⟩ := (axm.rec_succ sn).1 h
      exact gu hc' (uc y hy ▸ g)
    obtain ⟨b'', hb''⟩ := sep (P := fun c => ∃ n, n ε w' ∧ Rec Uni.mem G x0 n c) (by show Cl _; cl) b
    obtain ⟨a, ha⟩ := un b''
    have inb : ∀ n, n ε w' → ∀ c, Rec Uni.mem G x0 n c → c ε b'' := fun n hn c hc => by
      obtain ⟨nw, c0, hc0, uc⟩ := (hw' n).1 hn
      obtain ⟨y, yb, hy⟩ := hb n nw
      have hy := hy ⟨c, hc⟩
      rw [uc c hc, ← uc y hy]; exact (hb'' y).2 ⟨yb, n, hn, hy⟩
    refine ⟨a, (ha x).2 ⟨x0, inb z zero x0 ((axm.rec_zero hz).2 rfl), (hx0 x).2 (.inl rfl)⟩, fun y hy z' hz' => ?_⟩
    obtain ⟨c, cb, yc⟩ := (ha y).1 hy
    obtain ⟨_, n, hn, hc⟩ := (hb'' c).1 cb
    obtain ⟨n', sn⟩ := axm.exists_succ n
    obtain ⟨c', hc'⟩ := hs c
    exact (ha z').2 ⟨c', inb n' (succ n n' hn sn) c' ((axm.rec_succ sn).2 ⟨c, hc, hc'⟩), (hc' z').2 ⟨y, yc, hz'⟩⟩
  obtain ⟨a, xa, tr⟩ := tc
  by_contra n
  obtain ⟨b, hb⟩ := sep (P := fun y => ¬P y) (by show Cl _; cl) a
  obtain ⟨m, hm, l⟩ := axm.foundation b ⟨x, (hb x).2 ⟨xa, n⟩⟩
  obtain ⟨ma, mn⟩ := (hb m).1 hm
  exact mn (s m fun y hy => by_contra fun k => l y hy ((hb y).2 ⟨tr m ma y hy, k⟩))

/-! ### Basic sets -/

theorem ex_emp : ∃ z : M, ∀ x, ¬x ε z := axm.exists_zero
theorem ex_un (a : M) : ∃ u, ∀ x, x ε u ↔ ∃ y, y ε a ∧ x ε y := axm.union a
theorem ex_ins (s x : M) : ∃ t, ∀ y, y ε t ↔ y ε s ∨ y = x := by
  obtain ⟨a, ha⟩ := axm.pairing x x
  obtain ⟨b, hb⟩ := axm.pairing s a
  obtain ⟨t, ht⟩ := ex_un b
  refine ⟨t, fun y => (ht y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hy⟩
    rcases (hb c).1 hc with rfl | rfl
    · exact .inl hy
    · exact .inr (or_self_iff.1 ((ha y).1 hy))
  · rintro (h | rfl)
    · exact ⟨s, (hb s).2 (.inl rfl), h⟩
    · exact ⟨a, (hb a).2 (.inr rfl), (ha y).2 (.inl rfl)⟩
theorem ex_un2 (a b : M) : ∃ t, ∀ y, y ε t ↔ y ε a ∨ y ε b := by
  obtain ⟨p, hp⟩ := axm.pairing a b
  obtain ⟨t, ht⟩ := ex_un p
  refine ⟨t, fun y => (ht y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hy⟩
    rcases (hp c).1 hc with rfl | rfl
    · exact .inl hy
    · exact .inr hy
  · rintro (h | h)
    · exact ⟨a, (hp a).2 (.inl rfl), h⟩
    · exact ⟨b, (hp b).2 (.inr rfl), h⟩

/-- The pairs from a set are members of one set. -/
theorem ex_prod (a : M) : ∃ q, ∀ x y z, x ε a → y ε a →
    (∀ u, u ε z ↔ (∀ v, v ε u ↔ v = x) ∨ ∀ v, v ε u ↔ v = x ∨ v = y) → z ε q := by
  let Pr (x y z : M) := ∀ u, u ε z ↔ (∀ v, v ε u ↔ v = x) ∨ ∀ v, v ε u ↔ v = x ∨ v = y
  have uq : ∀ {x y z z'}, Pr x y z → Pr x y z' → z = z' := fun h h' => ext fun u => (h u).trans (h' u).symm
  have one : ∀ x, ∃ q, ∀ y, y ε a → ∀ z, Pr x y z → z ε q := fun x => by
    obtain ⟨q, hq⟩ := coll (R := fun y z => Pr x y z) (by show Cl _; cl) a fun y _ => axm.exists_pair x y
    exact ⟨q, fun y hy z hz => let ⟨_, h, k⟩ := hq y hy; uq k hz ▸ h⟩
  obtain ⟨s, hs⟩ := coll (R := fun x q => ∀ y, y ε a → ∀ z, Pr x y z → z ε q) (by show Cl _; cl) a fun x _ => one x
  obtain ⟨u, hu⟩ := ex_un s
  exact ⟨u, fun x y z hx hy hz => let ⟨q, h, k⟩ := hs x hx; (hu z).2 ⟨q, h, k y hy z hz⟩⟩

/-- A definable relation on a set is a set of pairs. -/
theorem ex_rel {R : M → M → Prop} (h : C2 R) (a : M) :
    ∃ f, ∀ x y, OnPair Uni.mem f x y ↔ (x ε a ∧ y ε a) ∧ R x y := by
  obtain ⟨q, hq⟩ := ex_prod a
  obtain ⟨f, hf⟩ := sep (P := fun z => ∃ x y, ((∀ u, u ε z ↔ (∀ v, v ε u ↔ v = x) ∨ ∀ v, v ε u ↔ v = x ∨ v = y) ∧
    (x ε a ∧ y ε a)) ∧ R x y) (by show Cl _; cl) q
  refine ⟨f, fun x y => ⟨?_, fun ⟨⟨hx, hy⟩, r⟩ => ?_⟩⟩
  · rintro ⟨z, hz, k⟩
    obtain ⟨_, x', y', ⟨hz', d⟩, r⟩ := (hf z).1 k
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hz hz'
    exact ⟨d, r⟩
  · obtain ⟨z, hz⟩ := axm.exists_pair x y
    exact ⟨z, hz, (hf z).2 ⟨hq x y z hx hy hz, x, y, ⟨hz, hx, hy⟩, r⟩⟩

theorem cl_pair : C3 fun f x y : M => OnPair Uni.mem f x y := by
  show Cl fun e : Fin 3 → M => ∃ p, (∀ z, z ε p ↔ (∀ v, v ε z ↔ v = e 1) ∨ ∀ v, v ε z ↔ v = e 1 ∨ v = e 2) ∧ p ε e 0
  cl

/-- The Power Set axiom, assumed only where it is named. -/
class Power (M : Type u) [Uni M] : Prop where
  pow : ∀ a : M, ∃ b, ∀ x, x ε b ↔ ∀ y, y ε x → y ε a

end Uni
end Samples
