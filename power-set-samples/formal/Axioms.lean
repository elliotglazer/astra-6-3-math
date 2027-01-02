import Interpretation

/-! The interpreted universe satisfies ZFC without Power Set, and with Power
Set when the projection uses one more sample. -/

open Classical

namespace Samples.SetChain
open Chain
variable {U : Type u} {s : Nat} {C : SetChain U s}

theorem any (x : U) : Any x := trivial

theorem Q_omega {v} (h : ¬C.lt C.omega v) (x : U) : C.Q v x ↔ C.lt x v :=
  ⟨Q_lt, fun k => .inr ⟨h, k⟩⟩

/-- Labels through the first limit are sets. -/
theorem inV_omega {v} (h : ¬C.lt C.omega v) : C.InV v := by
  have can : ∀ x, ¬C.lt C.omega x → C.Can x := fun x hx u l =>
    ⟨u, fun e => C.irrefl u (Q_lt (e.2 ((Q_omega hx u).2 l)))⟩
  have aω := any C.omega
  obtain ⟨r, _, hr⟩ := exists_can (C := C) (A := fun x => ¬C.lt C.omega x) (b := C.omega)
    (by dfn) (fun _ k => k)
  exact ⟨r, (hr v).2 h, fun x hx => ⟨can x ((hr x).1 hx), fun y hy =>
    (hr y).2 fun l => (hr x).1 hx (C.trans l (Q_lt hy))⟩⟩

/-- The interpreted natural numbers are the labels below the first limit. -/
noncomputable def nat (C : SetChain U s) : C.Sets := ⟨C.omega, inV_omega (C.irrefl _)⟩

theorem mem_nat (x : C.Sets) : C.Mem x C.nat ↔ C.lt x.1 C.omega := Q_omega (C.irrefl _) _

theorem nat_mem {x : C.Sets} (h : C.Mem x C.nat) (z : C.Sets) :
    C.Mem z x ↔ C.lt z.1 x.1 := Q_omega (lt_le ((mem_nat x).1 h)) _

theorem infinity : (∃ x, C.Mem x C.nat ∧ ∀ y, ¬C.Mem y x) ∧
    ∀ x, C.Mem x C.nat → ∃ y, C.Mem y C.nat ∧ ∀ z, C.Mem z y ↔ C.Mem z x ∨ z = x := by
  constructor
  · obtain ⟨z, hz⟩ := (omega_lim (C := C)).1
    obtain ⟨p, _, hp⟩ := Def.least (C := C.toChain) (A := fun x => x = x) (by dfn) ⟨z, rfl⟩
    have l := lt_of_le_lt (hp z rfl) hz
    refine ⟨⟨p, inV_omega (lt_le l)⟩, (mem_nat _).2 l, fun y k => hp y.1 rfl (Q_lt k)⟩
  · intro x hx
    have l := (mem_nat x).1 hx
    obtain ⟨y0, l1, l2⟩ := (omega_lim (C := C)).2 x.1 l
    have ax := any x.1
    obtain ⟨y, ly, m⟩ := Def.least (C := C.toChain) (A := fun y => C.lt x.1 y) (by dfn) ⟨y0, l1⟩
    have lω := lt_of_le_lt (m y0 l1) l2
    have hy : C.Mem ⟨y, inV_omega (lt_le lω)⟩ C.nat := (mem_nat _).2 lω
    refine ⟨_, hy, fun z => (nat_mem hy z).trans ⟨fun k => ?_, fun k => ?_⟩⟩
    · rcases C.tri z.1 x.1 with t | t | t
      · exact .inl ((nat_mem hx z).2 t)
      · exact .inr (Subtype.ext t)
      · exact absurd k (m z.1 t)
    · rcases k with k | k
      · exact C.trans ((nat_mem hx z).1 k) ly
      · exact k ▸ ly

theorem separation {n} (φ : SetFml (n+1)) (e : Fin n → C.Sets) (a : C.Sets) :
    ∃ b, ∀ x, C.Mem x b ↔ C.Mem x a ∧ φ.Holds C.Mem (push x e) := by
  obtain ⟨P, hP, h⟩ := def_holds (C := C) (m := 1) φ
    (fun i => Fin.cases (fun e => e 0) (fun i _ => (e i).1) i)
    (fun i => Fin.cases (.var 0) (fun _ => .con (any _)) i)
  obtain ⟨b, hb⟩ := sets_of (C := C) (A := fun x => C.Q a.1 x ∧ P (fun _ => x)) (b := a.1)
    (.and (.rel avail_Q (.con (any _)) (.var 0)) (hP.iff fun e => by
      have : (fun _ => e 0) = e := funext fun i => congrArg e (Subsingleton.elim _ _)
      rw [this])) (fun x k => lt_le (Q_lt k.1))
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => h _ _ fun i =>
    Fin.cases rfl (fun _ => rfl) i)⟩

theorem collection {n} (φ : SetFml (n+2)) (e : Fin n → C.Sets) (a : C.Sets)
    (tot : ∀ x, C.Mem x a → ∃ y, φ.Holds C.Mem (push y (push x e))) :
    ∃ b, ∀ x, C.Mem x a → ∃ y, C.Mem y b ∧ φ.Holds C.Mem (push y (push x e)) := by
  obtain ⟨P, hP, h⟩ := def_holds (C := C) (m := 2) φ
    (fun i => Fin.cases (fun e => e 1) (fun i => Fin.cases (fun e => e 0) (fun i _ => (e i).1) i) i)
    (fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun _ => .con (any _)) i) i)
  have key : ∀ x y : C.Sets, P (push x.1 (push y.1 Fin.elim0)) ↔
      φ.Holds C.Mem (push y (push x e)) := fun x y => h _ _ fun i =>
    Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  obtain ⟨b, hb⟩ := sets_collect (C := C) (R := fun x y => P (push x (push y Fin.elim0)))
    (hP.iff fun e => by
      have : push (e 0) (push (e 1) Fin.elim0) = e := funext fun i =>
        Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
      rw [this]) a fun x hx => (tot x hx).imp fun y => (key x y).2
  exact ⟨b, fun x hx => (hb x hx).imp fun y r => ⟨r.1, (key x y).1 r.2⟩⟩

theorem Def.sub3 {S : U → Prop} {P : U → U → U → Prop}
    (h : C.Def S (fun e : Fin 3 → U => P (e 0) (e 1) (e 2))) {n} {τ σ ρ : (Fin n → U) → U}
    (a : Term S τ) (b : Term S σ) (c : Term S ρ) : C.Def S (fun e => P (τ e) (σ e) (ρ e)) :=
  Def.sub h (fun i => Fin.cases τ (fun i => Fin.cases σ (fun _ => ρ) i) i)
    (fun i => Fin.cases a (fun i => Fin.cases b (fun _ => c) i) i)

/-- The label order on a set is a set, and well-orders it. -/
theorem wellOrdering (a : C.Sets) : ∃ r, WellOrders C.Mem r a := by
  have hI := avail_InV (C := C)
  have hQ := avail_Q (C := C)
  have aa := any a.1
  obtain ⟨P, hP, key⟩ := def_pair (C := C)
  -- bound the pairs with a fixed first entry, then collect over that entry
  have one : ∀ x : C.Sets, ∃ b, ∀ y, C.InV y → C.Q a.1 y → ∀ p, C.InV p → P p x.1 y →
      ¬C.lt b p := by
    intro x
    obtain ⟨b, hb⟩ := sets_collect (C := C) (R := fun y p => P p x.1 y)
      (Def.sub3 hP (.var 1) (.con (any _)) (.var 0)) a
      (fun y _ => (sets_kpair x y).imp fun p => (key p x y).2)
    refine ⟨b.1, fun y iy hy p ip k => ?_⟩
    obtain ⟨q, hq, k'⟩ := hb ⟨y, iy⟩ hy
    have : (⟨p, ip⟩ : C.Sets) = q := Sets.ext fun z =>
      ((key ⟨p, ip⟩ x ⟨y, iy⟩).1 k z).trans ((key q x ⟨y, iy⟩).1 k' z).symm
    have : p = q.1 := congrArg Subtype.val this
    exact this ▸ lt_le (Q_lt hq)
  obtain ⟨b, hb⟩ := collect (C := C)
    (R := fun x b => C.Q a.1 x → ∀ y, C.InV y → C.Q a.1 y → ∀ p, C.InV p → P p x y → ¬C.lt b p)
    (.imp (.rel hQ (.con aa) (.var 0)) (.all (.imp (.una hI (.var 0))
      (.imp (.rel hQ (.con aa) (.var 0)) (.all (.imp (.una hI (.var 0))
        (.imp (Def.sub3 hP (.var 0) (.var 2) (.var 1)) (.not (.lt (.var 3) (.var 0)))))))))) a.1 (by
      intro x _
      by_cases k : C.Q a.1 x
      · obtain ⟨b, hb⟩ := one ⟨x, a.2.mem k⟩; exact ⟨b, fun _ => hb⟩
      · exact ⟨x, fun h => absurd h k⟩)
  obtain ⟨r, hr⟩ := sets_of (C := C)
    (A := fun p => C.InV p ∧ ∃ x, ∃ y, ((C.Q a.1 x ∧ C.Q a.1 y) ∧ C.lt x y) ∧ P p x y) (b := b)
    (.and (.una hI (.var 0)) (.ex (.ex (.and (by dfn)
      (Def.sub3 hP (.var 2) (.var 1) (.var 0)))))) (by
      rintro p ⟨ip, x, y, ⟨⟨hx, hy⟩, _⟩, k⟩
      obtain ⟨b', l, h⟩ := hb x (lt_le (Q_lt hx))
      exact le_trans (h hx y (a.2.mem hy) hy p ip k) l)
  have R : ∀ x y : C.Sets, C.Mem x a → C.Mem y a →
      ((∃ p, IsPair C.Mem p x y ∧ C.Mem p r) ↔ C.lt x.1 y.1) := by
    intro x y hx hy
    constructor
    · rintro ⟨p, hp, m⟩
      obtain ⟨_, x', y', ⟨⟨hx', hy'⟩, l⟩, k⟩ := (hr p).1 m
      have := pair_inj hp ((key p ⟨x', a.2.mem hx'⟩ ⟨y', a.2.mem hy'⟩).1 k)
      rw [this.1, this.2]; exact l
    · intro l
      obtain ⟨p, hp⟩ := sets_kpair x y
      exact ⟨p, hp, (hr p).2 ⟨p.2, x.1, y.1, ⟨⟨hx, hy⟩, l⟩, (key p x y).2 hp⟩⟩
  refine ⟨r, fun x hx k => C.irrefl _ ((R x x hx hx).1 k), fun x y z hx hy hz k k' =>
    (R x z hx hz).2 (C.trans ((R x y hx hy).1 k) ((R y z hy hz).1 k')), fun x y hx hy => ?_,
    fun b sub ne => ?_⟩
  · rcases C.tri x.1 y.1 with l | l | l
    · exact .inl ((R x y hx hy).2 l)
    · exact .inr (.inl (Subtype.ext l))
    · exact .inr (.inr ((R y x hy hx).2 l))
  · have ab := any b.1
    obtain ⟨x, hx⟩ := ne
    obtain ⟨m, hm, l⟩ := Def.least (C := C.toChain) (A := fun x => C.Q b.1 x) (by dfn) ⟨x.1, hx⟩
    exact ⟨⟨m, b.2.mem hm⟩, hm, fun y hy k => l y.1 hy ((R y ⟨m, b.2.mem hm⟩ (sub y hy)
      (sub ⟨m, b.2.mem hm⟩ hm)).1 k)⟩

/-- **ZFC without Power Set.** The projection may stop at the sample carrying
the face. -/
theorem zfcMinus (C : SetChain U s) : ZFCminus C.Mem where
  extensionality _ _ h := Sets.ext h
  foundation a ne := by
    have hQ := avail_Q (C := C)
    have aa := any a.1
    obtain ⟨x, hx⟩ := ne
    obtain ⟨m, hm, l⟩ := Def.least (C := C.toChain) (A := fun x => C.Q a.1 x) (by dfn) ⟨x.1, hx⟩
    exact ⟨⟨m, a.2.mem hm⟩, hm, fun y hy k => l y.1 k (Q_lt hy)⟩
  pairing := sets_pair
  union a := by
    have hQ := avail_Q (C := C)
    have aa := any a.1
    obtain ⟨u, hu⟩ := sets_of (C := C) (A := fun x => ∃ y, C.Q a.1 y ∧ C.Q y x) (b := a.1)
      (by dfn) (fun x ⟨y, h, k⟩ => lt_le (C.trans (Q_lt k) (Q_lt h)))
    exact ⟨u, fun x => (hu x).trans ⟨fun ⟨y, h, k⟩ => ⟨⟨y, a.2.mem h⟩, h, k⟩,
      fun ⟨y, h, k⟩ => ⟨y.1, h, k⟩⟩⟩
  infinity := ⟨C.nat, infinity⟩
  separation := separation
  collection := collection
  wellOrdering := wellOrdering

/-- **ZFC.** The projection uses at least one sample beyond the face. -/
theorem zfc (C : SetChain U s) (hs : 1 ≤ s) : ZFC C.Mem where
  toZFCminus := zfcMinus C
  powerSet a := by
    have hQ := avail_Q (C := C)
    have hI := avail_InV (C := C)
    have aa := any a.1
    obtain ⟨b, hb⟩ := subsets_bounded (C := C) hs a.1
    obtain ⟨v, hv⟩ := sets_of (C := C) (A := fun x => C.InV x ∧ ∀ y, C.Q x y → C.Q a.1 y) (b := b)
      (by dfn) (fun x k => hb x k.1.can fun y hy => Q_lt (k.2 y hy))
    exact ⟨v, fun x => (hv x).trans ⟨fun h y hy => h.2 y.1 hy,
      fun h => ⟨x.2, fun y hy => h ⟨y, x.2.mem hy⟩ hy⟩⟩⟩

end Samples.SetChain
