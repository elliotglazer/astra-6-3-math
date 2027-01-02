import Mathlib.Data.Fin.VecNotation
import Ords
import Coding

/-! The natural numbers of a model of ZF without Power Set form a model of Peano arithmetic. A
class of numbers definable in the model of set theory is definable in
arithmetic below each bound. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
namespace Uni
variable {M : Type u} [Uni M]

theorem cl_num : C1 (Num (Uni.mem (M := M))) := by show Cl _; unfold Num IsZero IsSucc; cl
theorem cl_succ : C2 (IsSucc (Uni.mem (M := M))) := by show Cl _; unfold IsSucc; cl
theorem cl_zero : C1 (IsZero (Uni.mem (M := M))) := by show Cl _; unfold IsZero; cl
theorem cl_add : C3 (IsAdd (Uni.mem (M := M))) := cl_rec cl_succ
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := Num Uni.mem) cl_num ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of1 (P := IsZero Uni.mem) cl_zero ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := IsSucc Uni.mem) cl_succ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of3 (P := IsAdd Uni.mem) cl_add ?_ ?_ ?_) <;> vt)
theorem cl_mul : C3 (IsMul (Uni.mem (M := M))) := by
  suffices Cl fun e : Fin 3 → M => ∃ z, IsZero Uni.mem z ∧ Rec Uni.mem (fun y y' => IsAdd Uni.mem y (e 0) y') z (e 1) (e 2) from this
  show Cl fun e : Fin 3 → M => ∃ z, IsZero Uni.mem z ∧ ∃ f, (∀ x y, OnPair Uni.mem f x y → IsZero Uni.mem x → y = z) ∧
    (∀ x x' y', IsSucc Uni.mem x x' → OnPair Uni.mem f x' y' → ∃ y, OnPair Uni.mem f x y ∧ IsAdd Uni.mem y (e 0) y') ∧
    OnPair Uni.mem f (e 1) (e 2)
  cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of3 (P := IsMul Uni.mem) cl_mul ?_ ?_ ?_) <;> vt)

theorem num_zero {z : M} (h : IsZero Uni.mem z) : Num Uni.mem z := fun _ a _ => a z h
theorem num_succ {x y : M} (h : Num Uni.mem x) (s : IsSucc Uni.mem x y) : Num Uni.mem y := fun a z k => k x y (h a z k) s

theorem num_ind {P : M → Prop} (hP : C1 P) (h0 : ∀ z, IsZero Uni.mem z → P z)
    (hs : ∀ x y, Num Uni.mem x → P x → IsSucc Uni.mem x y → P y) : ∀ x, Num Uni.mem x → P x := by
  -- an inductive set
  obtain ⟨w, ⟨z, zw, hz⟩, hw⟩ := (axm (M := M)).infinity
  have hw : ∀ x y, x ε w → IsSucc Uni.mem x y → y ε w := fun x y hx s => by
    obtain ⟨y', h, s'⟩ := hw x hx
    exact axm.succ_unique (mem := Uni.mem) s' s ▸ h
  obtain ⟨b, hb⟩ := sep (P := fun x => Num Uni.mem x ∧ P x) (by show Cl _; cl) w
  intro x hx
  refine ((hb x).1 (hx b (fun z' h => ?_) fun x y h s => ?_)).2.2
  · exact (hb z').2 ⟨axm.zero_unique hz h ▸ zw, num_zero h, h0 z' h⟩
  · obtain ⟨h1, h2, h3⟩ := (hb x).1 h
    exact (hb y).2 ⟨hw x y h1 s, num_succ h2 s, hs x y h2 h3 s⟩

theorem num_ord : ∀ x : M, Num Uni.mem x → IsOrd x :=
  num_ind cl_ord (fun _ h => ⟨fun y hy => absurd hy (h y), fun y hy => absurd hy (h y)⟩) fun _ _ _ h s => ord_succ h s
theorem num_mem : ∀ x : M, Num Uni.mem x → ∀ y, y ε x → Num Uni.mem y := by
  refine num_ind (by show Cl _; cl) (fun z h y hy => absurd hy (h y)) fun x y nx h s z hz => ?_
  exact ((s z).1 hz).elim (h z) fun e => e ▸ nx
theorem num_cases : ∀ x : M, Num Uni.mem x → IsZero Uni.mem x ∨ ∃ y, Num Uni.mem y ∧ IsSucc Uni.mem y x :=
  num_ind (by show Cl _; cl) (fun _ h => .inl h) fun x _ nx _ s => .inr ⟨x, nx, s⟩

theorem add_total {a : M} (ha : Num Uni.mem a) : ∀ b, Num Uni.mem b → ∃ c, Num Uni.mem c ∧ ∀ c', IsAdd Uni.mem a b c' ↔ c' = c := by
  refine num_ind (by show Cl _; cl) (fun z h => ⟨a, ha, fun c' => axm.add_zero h⟩) ?_
  rintro b b' _ ⟨c, hc, u⟩ s
  obtain ⟨c', sc⟩ := axm.exists_succ c
  refine ⟨c', num_succ hc sc, fun d => (axm.add_succ s).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, h, k⟩; exact axm.succ_unique ((u y).1 h ▸ k) sc
  · rintro rfl; exact ⟨c, (u c).2 rfl, sc⟩
theorem mul_total {a : M} (ha : Num Uni.mem a) : ∀ b, Num Uni.mem b → ∃ c, Num Uni.mem c ∧ ∀ c', IsMul Uni.mem a b c' ↔ c' = c := by
  obtain ⟨z0, hz0⟩ := (axm (M := M)).exists_zero
  refine num_ind (by show Cl _; cl) (fun z h => ⟨z0, num_zero hz0, fun c' => (axm.mul_zero h).trans
    ⟨fun k => axm.zero_unique k hz0, fun e => e ▸ hz0⟩⟩) ?_
  rintro b b' _ ⟨c, hc, u⟩ s
  obtain ⟨d, hd, v⟩ := add_total hc a ha
  refine ⟨d, hd, fun d' => (axm.mul_succ s).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, h, k⟩; exact (v d').1 ((u y).1 h ▸ k)
  · rintro rfl; exact ⟨c, (u c).2 rfl, (v d').2 rfl⟩
end Uni

open Uni

/-- The natural numbers of a model of ZF without Power Set. -/
def Om (M : Type u) [Uni M] : Type u := {x : M // Num Uni.mem x}

namespace Om
variable {M : Type u} [Uni M]

/-- A number as an ordinal. -/
def o (x : Om M) : Od M := ⟨x.1, num_ord x.1 x.2⟩
theorem o_inj {x y : Om M} (h : x.o = y.o) : x = y := Subtype.ext (congrArg (fun z : Od M => z.1) h)
noncomputable instance : LinearOrder (Om M) := LinearOrder.lift' o fun _ _ => o_inj
theorem lt_iff {x y : Om M} : x < y ↔ x.1 ε y.1 := Iff.rfl
theorem o_lt {x y : Om M} : x.o < y.o ↔ x < y := Iff.rfl

noncomputable instance : Zero (Om M) := ⟨⟨_, num_zero (axm (M := M)).exists_zero.choose_spec⟩⟩
theorem zero_spec : IsZero Uni.mem (0 : Om M).1 := (axm (M := M)).exists_zero.choose_spec
noncomputable def succ (x : Om M) : Om M := ⟨_, num_succ x.2 ((axm (M := M)).exists_succ x.1).choose_spec⟩
theorem succ_spec (x : Om M) : IsSucc Uni.mem x.1 x.succ.1 := ((axm (M := M)).exists_succ x.1).choose_spec
noncomputable instance : One (Om M) := ⟨succ 0⟩
noncomputable instance : Add (Om M) := ⟨fun x y => ⟨_, (add_total x.2 y.1 y.2).choose_spec.1⟩⟩
noncomputable instance : Mul (Om M) := ⟨fun x y => ⟨_, (mul_total x.2 y.1 y.2).choose_spec.1⟩⟩
theorem add_spec {x y : Om M} {c : M} : IsAdd Uni.mem x.1 y.1 c ↔ c = (x + y).1 := (add_total x.2 y.1 y.2).choose_spec.2 c
theorem mul_spec {x y : Om M} {c : M} : IsMul Uni.mem x.1 y.1 c ↔ c = (x * y).1 := (mul_total x.2 y.1 y.2).choose_spec.2 c

theorem eq_zero {x : Om M} (h : IsZero Uni.mem x.1) : x = 0 := Subtype.ext (axm.zero_unique h zero_spec)
theorem eq_succ {x y : Om M} (h : IsSucc Uni.mem x.1 y.1) : y = x.succ := Subtype.ext (axm.succ_unique h x.succ_spec)

/-! ### Arithmetic definitions inside the model of set theory -/

/-- The graph of a term. -/
theorem cl_tm (t : ArTerm (Om M) n) : ∃ G : (Fin n → M) → M → Prop, (Cl fun e : Fin (n+1) → M => G (fun i => e i.succ) (e 0)) ∧
    ∀ (e : Fin n → Om M) x, G (fun i => (e i).1) x ↔ x = (t.val id e).1 := by
  have bin : ∀ {A : M → M → M → Prop}, C3 A → ∀ {G H : (Fin n → M) → M → Prop},
      (Cl fun e : Fin (n+1) → M => G (fun i => e i.succ) (e 0)) → (Cl fun e : Fin (n+1) → M => H (fun i => e i.succ) (e 0)) →
      Cl fun e : Fin (n+1) → M => ∃ y z, G (fun i => e i.succ) y ∧ H (fun i => e i.succ) z ∧ A y z (e 0) := by
    intro A hA G H hG hH
    refine .ex (.ex (.and ?_ (.and ?_ (.of3 hA (.var 1) (.var 0) (.var 2)))))
    · exact hG.sub (m := n+3) (f := fun i => Fin.cases (fun e => e 1) (fun i e => e i.succ.succ.succ) i)
        fun i => Fin.cases (.var 1) (fun i => .var i.succ.succ.succ) i
    · exact hH.sub (m := n+3) (f := fun i => Fin.cases (fun e => e 0) (fun i e => e i.succ.succ.succ) i)
        fun i => Fin.cases (.var 0) (fun i => .var i.succ.succ.succ) i
  induction t with
  | var i => exact ⟨fun e x => x = e i, .eq (.var 0) (.var i.succ), fun e x => Iff.rfl⟩
  | con c => exact ⟨fun e x => x = c.1, .eq (.var 0) (.con c.1), fun e x => Iff.rfl⟩
  | zero => exact ⟨fun e x => x = (0 : Om M).1, .eq (.var 0) (.con _), fun e x => Iff.rfl⟩
  | one => exact ⟨fun e x => x = (1 : Om M).1, .eq (.var 0) (.con _), fun e x => Iff.rfl⟩
  | add s t a b =>
    obtain ⟨G, hG, a⟩ := a; obtain ⟨H, hH, b⟩ := b
    refine ⟨fun e x => ∃ y z, G e y ∧ H e z ∧ IsAdd Uni.mem y z x, bin cl_add hG hH, fun e x => ⟨?_, fun k => ⟨_, _, (a e _).2 rfl, (b e _).2 rfl, add_spec.2 k⟩⟩⟩
    rintro ⟨y, z, p, q, k⟩
    obtain rfl := (a _ _).1 p; obtain rfl := (b _ _).1 q
    exact add_spec.1 k
  | mul s t a b =>
    obtain ⟨G, hG, a⟩ := a; obtain ⟨H, hH, b⟩ := b
    refine ⟨fun e x => ∃ y z, G e y ∧ H e z ∧ IsMul Uni.mem y z x, bin cl_mul hG hH, fun e x => ⟨?_, fun k => ⟨_, _, (a e _).2 rfl, (b e _).2 rfl, mul_spec.2 k⟩⟩⟩
    rintro ⟨y, z, p, q, k⟩
    obtain rfl := (a _ _).1 p; obtain rfl := (b _ _).1 q
    exact mul_spec.1 k

/-- Relations definable in arithmetic are definable in set theory. -/
theorem cl_dfn {P : (Fin n → Om M) → Prop} (h : Dfn P) :
    ∃ Q : (Fin n → M) → Prop, Cl Q ∧ ∀ e : Fin n → Om M, Q (fun i => (e i).1) ↔ P e := by
  obtain ⟨φ, h⟩ := h
  suffices ∃ Q : (Fin n → M) → Prop, Cl Q ∧ ∀ e : Fin n → Om M, Q (fun i => (e i).1) ↔ φ.Sat id e from
    this.imp fun Q k => ⟨k.1, fun e => (k.2 e).trans (h e)⟩
  clear h P
  have two : ∀ {n} (s t : ArTerm (Om M) n) {A : M → M → Prop}, C2 A → ∃ Q : (Fin n → M) → Prop, Cl Q ∧
      ∀ e : Fin n → Om M, Q (fun i => (e i).1) ↔ A (s.val id e).1 (t.val id e).1 := by
    intro n s t A hA
    obtain ⟨G, hG, a⟩ := cl_tm s; obtain ⟨H, hH, b⟩ := cl_tm t
    refine ⟨fun e => ∃ x y, G e x ∧ H e y ∧ A x y, ?_, fun e => ⟨?_, fun h => ⟨_, _, (a e _).2 rfl, (b e _).2 rfl, h⟩⟩⟩
    · refine .ex (.ex (.and ?_ (.and ?_ (.of2 hA (.var 1) (.var 0)))))
      · exact hG.sub (m := n+2) (f := fun i => Fin.cases (fun e => e 1) (fun i e => e i.succ.succ) i)
          fun i => Fin.cases (.var 1) (fun i => .var i.succ.succ) i
      · exact hH.sub (m := n+2) (f := fun i => Fin.cases (fun e => e 0) (fun i e => e i.succ.succ) i)
          fun i => Fin.cases (.var 0) (fun i => .var i.succ.succ) i
    · rintro ⟨x, y, hx, hy, k⟩
      rw [(a _ _).1 hx, (b _ _).1 hy] at k; exact k
  induction φ with
  | eq s t =>
    obtain ⟨Q, hQ, k⟩ := two s t (A := fun x y => x = y) (by show Cl _; cl)
    exact ⟨Q, hQ, fun e => (k e).trans Subtype.ext_iff.symm⟩
  | lt s t => exact two s t (A := fun x y => x ε y) (by show Cl _; cl)
  | and _ _ a b =>
    obtain ⟨P, hP, a⟩ := a; obtain ⟨Q, hQ, b⟩ := b
    exact ⟨_, hP.and hQ, fun e => and_congr (a e) (b e)⟩
  | not _ a => obtain ⟨P, hP, a⟩ := a; exact ⟨_, hP.not, fun e => not_congr (a e)⟩
  | @ex n φ a =>
    obtain ⟨P, hP, a⟩ := a
    refine ⟨fun e => ∃ x, Num Uni.mem x ∧ P (Fin.cases x e), .ex (.and (.of1 cl_num (.var 0)) ?_), fun e => ?_⟩
    · refine hP.iff fun e => iff_of_eq (congrArg P (funext fun i => ?_))
      exact Fin.cases rfl (fun _ => rfl) i
    · have q : ∀ x : Om M, (fun i => (push x e i).1) = (Fin.cases x.1 fun i => (e i).1 : Fin (n+1) → M) := fun x =>
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx⟩, (a _).1 ((q ⟨x, hx⟩).symm ▸ h)⟩
      · rintro ⟨x, h⟩; exact ⟨x.1, x.2, by rw [← q]; exact (a _).2 h⟩

theorem ind' {P : Om M → Prop} {Q : M → Prop} (hQ : C1 Q) (e : ∀ x : Om M, Q x.1 ↔ P x) (h0 : P 0) (hs : ∀ x, P x → P x.succ) : ∀ x, P x := by
  intro x
  refine (e x).1 (num_ind hQ (fun z h => ?_) (fun x y hx p s => ?_) x.1 x.2)
  · exact (e ⟨z, num_zero h⟩).2 (eq_zero (x := ⟨z, num_zero h⟩) h ▸ h0)
  · exact (e ⟨y, num_succ hx s⟩).2 (eq_succ (x := ⟨x, hx⟩) (y := ⟨y, num_succ hx s⟩) s ▸ hs _ ((e ⟨x, hx⟩).1 p))
theorem ind {P : Om M → Prop} (h : D1 P) (h0 : P 0) (hs : ∀ x, P x → P x.succ) : ∀ x, P x := by
  obtain ⟨Q, hQ, e⟩ := cl_dfn h
  refine ind' (Q := fun x => Q fun _ => x) (hQ.sub fun _ => .var 0) (fun x => e fun _ => x) h0 hs

/-! ### The axioms of arithmetic -/

theorem add_z (x : Om M) : x + 0 = x := (Subtype.ext (add_spec.1 ((axm.add_zero zero_spec).2 rfl))).symm
theorem add_s (x y : Om M) : x + y.succ = (x + y).succ :=
  (Subtype.ext (add_spec.1 ((axm.add_succ y.succ_spec).2 ⟨_, add_spec.2 rfl, succ_spec _⟩))).symm
theorem mul_z (x : Om M) : x * 0 = 0 := (Subtype.ext (mul_spec.1 ((axm.mul_zero zero_spec).2 zero_spec))).symm
theorem mul_s (x y : Om M) : x * y.succ = x * y + x :=
  (Subtype.ext (mul_spec.1 ((axm.mul_succ y.succ_spec).2 ⟨_, mul_spec.2 rfl, add_spec.2 rfl⟩))).symm
theorem s_eq (x : Om M) : x.succ = x + 1 := by show _ = x + succ 0; rw [add_s, add_z]

theorem z_add (x : Om M) : 0 + x = x := ind (P := fun x => 0 + x = x) (by show Dfn fun e : Fin 1 → Om M => (0 : Om M) + e 0 = e 0; exact .eq (.add (.con 0) (.var 0)) (.var 0)) (add_z 0) (fun x h => by rw [add_s, h]) x
theorem a_assoc (x y z : Om M) : x + y + z = x + (y + z) := by
  refine ind (P := fun z => x + y + z = x + (y + z)) (by show Dfn _; ar) ?_ (fun z h => ?_) z
  · rw [add_z, add_z]
  · rw [add_s, add_s, add_s, h]
theorem s_add (x y : Om M) : x.succ + y = (x + y).succ := by
  rw [s_eq, s_eq]
  refine ind (P := fun y => x + 1 + y = x + y + 1) (by show Dfn _; ar) (by rw [add_z, add_z]) (fun y h => ?_) y
  rw [add_s, add_s, h, s_eq, s_eq]
theorem a_comm (x y : Om M) : x + y = y + x := by
  refine ind (P := fun y => x + y = y + x) (by show Dfn _; ar) (by rw [add_z, z_add]) (fun y h => ?_) y
  rw [add_s, s_add, h]
theorem z_mul (x : Om M) : 0 * x = 0 := by
  refine ind (P := fun x => 0 * x = 0) (by show Dfn _; ar) (mul_z 0) (fun x h => ?_) x
  rw [mul_s, h, add_z]
theorem s_mul (x y : Om M) : x.succ * y = x * y + y := by
  rw [s_eq]
  refine ind (P := fun y => (x+1) * y = x * y + y) (by show Dfn _; ar) (by rw [mul_z, mul_z, add_z]) (fun y h => ?_) y
  rw [mul_s, mul_s, h, add_s, ← s_eq, add_s, a_assoc, a_assoc, a_comm y x]
theorem m_comm (x y : Om M) : x * y = y * x := by
  refine ind (P := fun y => x * y = y * x) (by show Dfn _; ar) (by rw [mul_z, z_mul]) (fun y h => ?_) y
  rw [mul_s, s_mul, h]
theorem m_add (x y z : Om M) : x * (y + z) = x * y + x * z := by
  refine ind (P := fun z => x * (y + z) = x * y + x * z) (by show Dfn _; ar) (by rw [add_z, mul_z, add_z]) (fun z h => ?_) z
  rw [add_s, mul_s, mul_s, h, a_assoc]
theorem m_assoc (x y z : Om M) : x * y * z = x * (y * z) := by
  refine ind (P := fun z => x * y * z = x * (y * z)) (by show Dfn _; ar) (by rw [mul_z, mul_z, mul_z]) (fun z h => ?_) z
  rw [mul_s, mul_s, m_add, h]
theorem m_one (x : Om M) : x * 1 = x := by show x * succ 0 = x; rw [mul_s, mul_z, z_add]

noncomputable instance : CommSemiring (Om M) where
  add_assoc := a_assoc
  zero_add := z_add
  add_zero := add_z
  add_comm := a_comm
  nsmul := nsmulRec
  mul_assoc := m_assoc
  one_mul x := by rw [m_comm, m_one]
  mul_one := m_one
  zero_mul := z_mul
  mul_zero := mul_z
  left_distrib := m_add
  right_distrib x y z := by rw [m_comm, m_add, m_comm z x, m_comm z y]
  mul_comm := m_comm

theorem lt_s {x y : Om M} : x < y + 1 ↔ x ≤ y := by
  rw [← s_eq]
  exact (y.succ_spec x.1).trans (or_congr_right (Subtype.ext_iff (a1 := x.o) (a2 := y.o)).symm)
theorem s_le {x y : Om M} (h : x < y) : x + 1 ≤ y := not_lt.1 fun k => absurd (lt_s.1 k) (not_le.2 h)
theorem s_lt {x y : Om M} (h : x < y) : x + 1 < y + 1 := lt_s.2 (s_le h)
theorem z_le (x : Om M) : 0 ≤ x := not_lt.1 fun h => zero_spec x.1 h

theorem add_lt (x y z : Om M) (h : x < y) : x + z < y + z := by
  refine ind (P := fun z => x + z < y + z) (by show Dfn _; ar) (by rwa [add_z, add_z]) (fun z k => ?_) z
  rw [add_s, add_s, s_eq, s_eq]; exact s_lt k
theorem le_ad (x y : Om M) : x ≤ x + y := by
  rcases (z_le y).eq_or_lt with h | h
  · rw [← h, add_z]
  · have := add_lt 0 y x h; rw [z_add, a_comm] at this; exact this.le
theorem ex_ad {x y : Om M} (h : x ≤ y) : ∃ z, y = x + z := by
  refine ind (P := fun y => x ≤ y → ∃ z, y = x + z) (by show Dfn _; ar) (fun k => ⟨0, ?_⟩) (fun y ih k => ?_) y h
  · rw [add_z]; exact le_antisymm (z_le x) k
  · rcases k.eq_or_lt with e | e
    · exact ⟨0, by rw [add_z]; exact e.symm⟩
    · rw [s_eq] at e
      obtain ⟨z, rfl⟩ := ih (lt_s.1 e)
      exact ⟨z.succ, (add_s _ _).symm⟩
theorem mul_p {x y : Om M} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨z, rfl⟩ := ex_ad (s_le hy)
  rw [z_add, a_comm, m_add, m_one, a_comm]; exact hx.trans_le (le_ad _ _)

instance : IsOrderedAddMonoid (Om M) where
  add_le_add_left x y h z := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (add_lt x y z h).le
instance : Nontrivial (Om M) := ⟨0, 1, (lt_s.2 (z_le 0) |>.trans_eq (z_add 1)).ne⟩
instance : IsStrictOrderedRing (Om M) :=
  have : IsOrderedCancelAddMonoid (Om M) := { le_of_add_le_add_left := fun z x y h => not_lt.1 fun k => absurd (add_lt y x z k) (not_lt.2 (by rwa [a_comm x z, a_comm y z])) }
  have key : ∀ {a b c : Om M}, 0 < c → a < b → c * a < c * b := fun {a b c} hc h => by
    obtain ⟨z, rfl⟩ := ex_ad (s_le h)
    rw [a_assoc, m_add]
    have p : 0 < c * (1 + z) := mul_p hc ((lt_s.2 (z_le z)).trans_eq (a_comm _ _))
    have := add_lt 0 _ (c * a) p; rwa [z_add, a_comm] at this
  { zero_le_one := z_le 1
    mul_lt_mul_of_pos_left := fun c hc a b h => key hc h
    mul_lt_mul_of_pos_right := fun c hc a b h => by rw [m_comm a c, m_comm b c]; exact key hc h }
instance : CanonicallyOrderedAdd (Om M) where
  exists_add_of_le := ex_ad
  le_self_add := le_ad
  le_add_self x y := (le_ad x y).trans_eq (a_comm x y)
instance : Peano (Om M) where
  succ_le := s_le
  induct φ h0 hs x := ind (P := fun x => φ.Sat id (push x Fin.elim0)) ⟨φ, fun e => iff_of_eq (congrArg _ (funext fun i => by
      obtain rfl : i = 0 := Fin.eq_zero i; rfl))⟩ h0 (fun x h => by rw [s_eq]; exact hs x h) x

/-- **Truth at the natural numbers of the model is truth in this structure.** -/
theorem omega_iff (σ : ArFml Empty 0) : σ.Omega (Uni.mem (M := M)) ↔ σ.True (Om M) := by
  have val : ∀ {n} (t : ArTerm Empty n) (e : Fin n → Om M) (x : M), t.In Uni.mem (fun i => (e i).1) x ↔
      x = (t.val (fun c => c.elim) e).1 := by
    intro n t e
    induction t with
    | var i => exact fun x => Iff.rfl
    | con c => exact c.elim
    | zero => exact fun x => ⟨fun h => axm.zero_unique h zero_spec, fun h => h ▸ zero_spec⟩
    | one => exact fun x => ⟨fun ⟨z, h, k⟩ => axm.succ_unique (axm.zero_unique h zero_spec ▸ k) (succ_spec 0), fun h => ⟨_, zero_spec, h ▸ succ_spec 0⟩⟩
    | add s t a b =>
      refine fun x => ⟨?_, fun h => ⟨_, _, (a _).2 rfl, (b _).2 rfl, add_spec.2 h⟩⟩
      rintro ⟨y, z, p, q, k⟩
      obtain rfl := (a _).1 p; obtain rfl := (b _).1 q
      exact add_spec.1 k
    | mul s t a b =>
      refine fun x => ⟨?_, fun h => ⟨_, _, (a _).2 rfl, (b _).2 rfl, mul_spec.2 h⟩⟩
      rintro ⟨y, z, p, q, k⟩
      obtain rfl := (a _).1 p; obtain rfl := (b _).1 q
      exact mul_spec.1 k
  have sat : ∀ {n} (φ : ArFml Empty n) (e : Fin n → Om M), φ.In Uni.mem (fun i => (e i).1) ↔ φ.Sat (fun c => c.elim) e := by
    intro n φ
    induction φ with
    | eq s t => exact fun e => ⟨fun ⟨x, h, k⟩ => Subtype.ext (((val s e x).1 h).symm.trans ((val t e x).1 k)),
        fun h => ⟨_, (val s e _).2 rfl, (val t e _).2 (congrArg Subtype.val h)⟩⟩
    | lt s t => exact fun e => ⟨fun ⟨x, y, h, k, l⟩ => by rw [(val s e x).1 h, (val t e y).1 k] at l; exact l,
        fun h => ⟨_, _, (val s e _).2 rfl, (val t e _).2 rfl, h⟩⟩
    | and _ _ a b => exact fun e => and_congr (a e) (b e)
    | not _ a => exact fun e => not_congr (a e)
    | @ex n φ a =>
      intro e
      have q : ∀ x : Om M, (fun i => (push x e i).1) = push x.1 fun i => (e i).1 := fun x =>
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx⟩, (a _).1 ((q ⟨x, hx⟩).symm ▸ h)⟩
      · rintro ⟨x, h⟩; exact ⟨x.1, x.2, by rw [← q]; exact (a _).2 h⟩
  have e : (Fin.elim0 : Fin 0 → M) = fun i => ((Fin.elim0 : Fin 0 → Om M) i).1 := funext fun i => i.elim0
  exact (iff_of_eq (congrArg (σ.In Uni.mem) e)).trans (sat σ Fin.elim0)

/-! ### Bounded classes -/

theorem cl_dfn3 {P : Om M → Om M → Om M → Prop} (h : Dfn fun e : Fin 3 → Om M => P (e 0) (e 1) (e 2)) :
    ∃ Q : M → M → M → Prop, C3 Q ∧ ∀ x y z : Om M, Q x.1 y.1 z.1 ↔ P x y z := by
  obtain ⟨Q, hQ, e⟩ := cl_dfn h
  have eta : ∀ {α : Type u} (e : Fin 3 → α), (fun i => e i) = ![e 0, e 1, e 2] := fun e => funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  refine ⟨fun x y z => Q ![x, y, z], hQ.iff fun e => iff_of_eq (congrArg Q (eta e)), fun x y z => ?_⟩
  exact (iff_of_eq (congrArg Q (eta fun i => (![x, y, z] i).1).symm)).trans (e ![x, y, z])

theorem d1_adjoin (c m n : Om M) (p : Prop) : D1 fun y : Om M => (y < n ∧ ∃ w, c = (1 + (y+1) * m) * w) ∨ (y = n ∧ p) := by
  show Dfn fun e : Fin 1 → Om M => (e 0 < n ∧ ∃ w, c = (1 + (e 0 + 1) * m) * w) ∨ (e 0 = n ∧ p)
  ar

/-- A bounded class of numbers definable in set theory is definable in arithmetic. -/
theorem d1_of_cl {P : M → Prop} (hP : C1 P) (b : Om M) (hb : ∀ x : Om M, P x.1 → x ≤ b) : D1 fun x : Om M => P x.1 := by
  obtain ⟨Q, hQ, e⟩ := cl_dfn3 (P := Peano.Cod (N := Om M)) (by show Dfn _; unfold Peano.Cod; ar)
  have key : ∀ n : Om M, ∃ c m, ∀ y : Om M, y < n → (Peano.Cod c m y ↔ P y.1) := by
    refine ind' (Q := fun n => ∃ c m, (Num Uni.mem c ∧ Num Uni.mem m) ∧ ∀ y, y ε n → (Q c m y ↔ P y)) ?_ (fun n => ⟨?_, ?_⟩)
      ⟨0, 0, fun y hy => absurd hy (not_lt.2 (z_le y))⟩ ?_
    · refine .ex (.ex (.and (by cl) (.all (.imp (by cl) (.bi (.of3 hQ (.var 2) (.var 1) (.var 0)) (by cl))))))
    · rintro ⟨c, m, ⟨hc, hm⟩, h⟩; exact ⟨⟨c, hc⟩, ⟨m, hm⟩, fun y hy => (e ⟨c, hc⟩ ⟨m, hm⟩ y).symm.trans (h y.1 hy)⟩
    · rintro ⟨c, m, h⟩; exact ⟨c.1, m.1, ⟨c.2, m.2⟩, fun y hy => (e c m ⟨y, num_mem _ n.2 y hy⟩).trans (h ⟨y, num_mem _ n.2 y hy⟩ hy)⟩
    · rintro n ⟨c, m, h⟩
      obtain ⟨c', m', h'⟩ := Peano.exists_code (P := fun y => (y < n ∧ ∃ w, c = (1 + (y+1) * m) * w) ∨ (y = n ∧ P n.1)) (d1_adjoin c m n _) n
      refine ⟨c', m', fun y hy => ?_⟩
      have l := lt_s.1 (hy.trans_eq (s_eq n))
      rw [h' y l]
      rcases l.eq_or_lt with rfl | l
      · exact ⟨fun k => k.elim (fun k => absurd k.1 (lt_irrefl _)) fun k => k.2, fun k => .inr ⟨rfl, k⟩⟩
      · exact ⟨fun k => k.elim (fun k => (h y l).1 k.2) fun k => absurd k.1 l.ne, fun k => .inl ⟨l, (h y l).2 k⟩⟩
  obtain ⟨c, m, h⟩ := key (b+1)
  have : Dfn fun e : Fin 1 → Om M => e 0 ≤ b ∧ ∃ w, c = (1 + (e 0 + 1) * m) * w := by ar
  exact this.iff fun x => ⟨fun k => (h _ (lt_s.2 k.1)).1 k.2, fun k => ⟨hb _ k, (h _ (lt_s.2 (hb _ k))).2 k⟩⟩

/-- The same for relations. -/
theorem d2_of_cl {P : M → M → Prop} (hP : C2 P) (b : Om M) (hb : ∀ x y : Om M, P x.1 y.1 → x ≤ b ∧ y ≤ b) :
    D2 fun x y : Om M => P x.1 y.1 := by
  obtain ⟨Q, hQ, e⟩ := cl_dfn3 (P := fun p x y : Om M => p = x * (b+1) + y) (.eq (.var 0) (.add (.mul (.var 1) (.con _)) (.var 2)))
  have inj : ∀ {x y x' y' : Om M}, y ≤ b → y' ≤ b → x * (b+1) + y = x' * (b+1) + y' → x = x' ∧ y = y' := by
    have low : ∀ {x y x' y' : Om M}, y ≤ b → x * (b+1) + y = x' * (b+1) + y' → ¬x < x' := fun {x y x' y'} hy h l => by
      have := calc x * (b+1) + y < x * (b+1) + (b+1) := by gcongr; exact lt_s.2 hy
        _ = (x+1) * (b+1) := by ring
        _ ≤ x' * (b+1) := by gcongr; exact s_le l
        _ ≤ x' * (b+1) + y' := le_ad _ _
      exact absurd h this.ne
    intro x y x' y' hy hy' h
    obtain rfl := le_antisymm (not_lt.1 (low hy' h.symm)) (not_lt.1 (low hy h))
    exact ⟨rfl, add_left_cancel h⟩
  have d := d1_of_cl (P := fun p => ∃ x y, (Num Uni.mem x ∧ Num Uni.mem y) ∧ Q p x y ∧ P x y)
    (.ex (.ex (.and (by cl) (.and (.of3 hQ (.var 2) (.var 1) (.var 0)) (by cl))))) (b * (b+1) + b) fun p ⟨x, y, ⟨hx, hy⟩, q, r⟩ => by
      have q := (e p ⟨x, hx⟩ ⟨y, hy⟩).1 q
      have := hb ⟨x, hx⟩ ⟨y, hy⟩ r
      rw [q]; exact add_le_add (mul_le_mul_of_nonneg_right this.1 (z_le _)) this.2
  have : Dfn fun e : Fin 2 → Om M => (e 0 ≤ b ∧ e 1 ≤ b) ∧ ∃ x y, (Num Uni.mem x ∧ Num Uni.mem y) ∧ Q (e 0 * (b+1) + e 1).1 x y ∧ P x y :=
    .and (by ar) (Dfn.of1 d (.add (.mul (.var 0) (.con _)) (.var 1)))
  refine this.iff fun v => ⟨?_, fun h => ⟨hb _ _ h, _, _, ⟨(v 0).2, (v 1).2⟩, (e _ _ _).2 rfl, h⟩⟩
  rintro ⟨⟨l0, l1⟩, x, y, ⟨hx, hy⟩, q, r⟩
  have q := (e _ ⟨x, hx⟩ ⟨y, hy⟩).1 q
  obtain ⟨h1, h2⟩ := inj l1 (hb ⟨x, hx⟩ ⟨y, hy⟩ r).2 q
  rw [h1, h2]; exact r

/-- Classes definable in arithmetic, inside the model of set theory. -/
theorem cl_d1 {X : Om M → Prop} (h : D1 X) : ∃ Q : M → Prop, C1 Q ∧ ∀ x : Om M, Q x.1 ↔ X x := by
  obtain ⟨Q, hQ, e⟩ := cl_dfn h
  exact ⟨fun x => Q fun _ => x, hQ.sub fun _ => .var 0, fun x => e fun _ => x⟩

end Om
end Samples
