import Countable
import Rows

/-! Types of pairs in a set with a relation, inside a model of set theory. The rank
is a natural number of the model and may be nonstandard. Equality of types is a
relation between pairs. It has finitely many classes for each rank. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

def C5 (P : M → M → M → M → M → Prop) : Prop := Cl fun e : Fin 5 → M => P (e 0) (e 1) (e 2) (e 3) (e 4)
def C6 (P : M → M → M → M → M → M → Prop) : Prop := Cl fun e : Fin 6 → M => P (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)
def C7 (P : M → M → M → M → M → M → M → Prop) : Prop := Cl fun e : Fin 7 → M => P (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6)
theorem Cl.of5 {P : M → M → M → M → M → Prop} (h : C5 P) {n} {f g k l m : (Fin n → M) → M} (a : Vt f) (b : Vt g)
    (c : Vt k) (d : Vt l) (e : Vt m) : Cl fun x => P (f x) (g x) (k x) (l x) (m x) :=
  Cl.sub h (f := ![f, g, k, l, m]) fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
theorem Cl.of6 {P : M → M → M → M → M → M → Prop} (h : C6 P) {n} {f g k l m o : (Fin n → M) → M} (a : Vt f) (b : Vt g)
    (c : Vt k) (d : Vt l) (e : Vt m) (r : Vt o) : Cl fun x => P (f x) (g x) (k x) (l x) (m x) (o x) :=
  Cl.sub h (f := ![f, g, k, l, m, o]) fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => r
theorem Cl.of7 {P : M → M → M → M → M → M → M → Prop} (h : C7 P) {n} {f g k l m o p : (Fin n → M) → M} (a : Vt f) (b : Vt g)
    (c : Vt k) (d : Vt l) (e : Vt m) (r : Vt o) (s : Vt p) : Cl fun x => P (f x) (g x) (k x) (l x) (m x) (o x) (p x) :=
  Cl.sub h (f := ![f, g, k, l, m, o, p]) fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => r | 6 => s

/-! ### Finite sets -/

/-- One request for each member of a set of size `d`. -/
theorem requests_sz {P : M → M → Prop} (hP : C2 P) (mono : ∀ a {Q Q'}, (∀ y, y ε Q → y ε Q') → P a Q → P a Q')
    {D : M} {q d : Om M} (hD : Sz D d.1) (ans : ∀ a, a ε D → ∃ Q, Sz Q q.1 ∧ P a Q) :
    ∃ Q, Sz Q (q * d).1 ∧ ∀ a, a ε D → P a Q := by
  have := Sz.ind (P := fun s n => (∀ y, y ε s → y ε D) → ∃ Q c, (IsMul Uni.mem q.1 n c ∧ Sz Q c) ∧ ∀ a, a ε s → P a Q)
    (by show Cl _; cl) (fun z n hz hn _ => ⟨z, z, ⟨(axm.mul_zero hn).2 hz, .emp hz z⟩,
      fun a ha => absurd ha (hz a)⟩) (fun s n t n' hn ih sn k sub => ?_) d.1 d.2 D hD fun _ h => h
  · obtain ⟨Q, c, ⟨m, sz⟩, h⟩ := this
    exact ⟨Q, Om.mul_spec.1 m ▸ sz, h⟩
  · have st : ∀ y, y ε s → y ε t := fun y hy => k.elim (fun e => e ▸ hy) fun ⟨x, _, ht⟩ => (ht y).2 (.inl hy)
    obtain ⟨Q, c, ⟨m, sz⟩, h⟩ := ih fun y hy => sub y (st y hy)
    let l : Om M := ⟨n, hn⟩
    have e : c = (q * l).1 := Om.mul_spec.1 m
    have m' : IsMul Uni.mem q.1 n' (q * l + q).1 := (axm.mul_succ sn).2 ⟨c, m, e ▸ Om.add_spec.2 rfl⟩
    rcases k with rfl | ⟨x, hx, ht⟩
    · exact ⟨Q, _, ⟨m', Sz.mono (m := q * l) (e ▸ sz) le_self_add⟩, h⟩
    · obtain ⟨Q', sz', h'⟩ := ans x (sub x hx)
      obtain ⟨u, hu⟩ := ex_un2 Q Q'
      refine ⟨u, _, ⟨m', Sz.un (m := q * l) (e ▸ sz) sz' hu⟩, fun a ha => ?_⟩
      rcases (ht a).1 ha with ha | rfl
      · exact mono a (fun y hy => (hu y).2 (.inl hy)) (h a ha)
      · exact mono a (fun y hy => (hu y).2 (.inr hy)) h'

/-- The pairs from a finite set are members of a finite set. -/
theorem sz_prod {B : M} {b : Om M} (h : Sz B b.1) : ∃ Q, Sz Q (1 * b * b).1 ∧ ∀ p q r, p ε B → q ε B → IsPair Uni.mem r p q → r ε Q := by
  obtain ⟨Q, sQ, hQ⟩ := requests_sz (P := fun p Q => ∀ q r, q ε B → IsPair Uni.mem r p q → r ε Q) (by show Cl _; cl)
    (fun p _ _ l h q r hq hr => l r (h q r hq hr)) h (q := 1 * b) fun p _ => by
      obtain ⟨Q, sQ, hQ⟩ := requests_sz (P := fun q Q => ∀ r, IsPair Uni.mem r p q → r ε Q) (by show Cl _; cl)
        (fun q _ _ l h r hr => l r (h r hr)) h (q := 1) fun q _ => by
          obtain ⟨r, hr⟩ := axm.exists_pair p q
          obtain ⟨s, h1, h2⟩ := sz_one r
          exact ⟨s, h1, fun r' hr' => (h2 r').2 (ext fun u => (hr' u).trans (hr u).symm)⟩
      exact ⟨Q, sQ, fun q r hq => hQ q hq r⟩
  exact ⟨Q, sQ, fun p q r hp => hQ p hp q r⟩

/-- A set with an injective relation to a finite set is no larger. -/
theorem Sz.inj {L F n : M} (h : Sz F n) {R : M → M → Prop} (hR : C2 R) (t : ∀ z, z ε L → ∃ r, r ε F ∧ R z r)
    (u : ∀ z z' r, z ε L → z' ε L → R z r → R z' r → z = z') : Sz L n := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨f, hf⟩ := ex_rel2 (R := fun k z => ∃ r, (r ε F ∧ R z r) ∧ OnPair Uni.mem e k r ∧ ∀ y, OnPair Uni.mem e k y → y = r) (by show Cl _; cl) n L
  refine ⟨f, fun k x r => ((hf k x).1 r).1.1, fun z hz => ?_⟩
  obtain ⟨r, hr, r'⟩ := t z hz
  obtain ⟨k, hk, uk⟩ := h2 r hr
  refine ⟨k, (hf _ _).2 ⟨⟨h1 k r hk, hz⟩, r, ⟨hr, r'⟩, hk, uk⟩, fun z' hz' => ?_⟩
  obtain ⟨⟨_, k1⟩, s, ⟨_, k2⟩, k3, _⟩ := (hf _ _).1 hz'
  exact u z' z r k1 hz (uk s k3 ▸ k2) r'

/-- Finitely many properties divide a set into finitely many classes. -/
theorem reps_fin : ∀ {m : ℕ} {P : Fin m → M → Prop} (_ : ∀ i, C1 (P i)) (A : M), ∃ B, Fi B ∧ (∀ u, u ε B → u ε A) ∧
    ∀ u, u ε A → ∃ v, v ε B ∧ ∀ i, P i u ↔ P i v
  | 0, _, _, A => by
    by_cases h : ∃ u, u ε A
    · obtain ⟨u, hu⟩ := h
      obtain ⟨s, fs, hs⟩ := fi_one u
      exact ⟨s, fs, fun v hv => (hs v).1 hv ▸ hu, fun v _ => ⟨u, (hs u).2 rfl, fun i => i.elim0⟩⟩
    · obtain ⟨z, hz⟩ := ex_emp (M := M)
      exact ⟨z, fi_zero hz, fun u hu => absurd hu (hz u), fun u hu => absurd ⟨u, hu⟩ h⟩
  | m+1, P, hP, A => by
    have h0 := hP 0
    obtain ⟨A1, h1⟩ := sep (P := P 0) h0 A
    obtain ⟨A2, h2⟩ := sep (P := fun u => ¬P 0 u) (by show Cl _; cl) A
    obtain ⟨B1, f1, s1, k1⟩ := reps_fin (fun i => hP i.succ) A1
    obtain ⟨B2, f2, s2, k2⟩ := reps_fin (fun i => hP i.succ) A2
    obtain ⟨B, hB⟩ := ex_un2 B1 B2
    refine ⟨B, f1.un f2 B hB, fun u hu => ((hB u).1 hu).elim (fun h => ((h1 u).1 (s1 u h)).1) fun h => ((h2 u).1 (s2 u h)).1, fun u hu => ?_⟩
    by_cases q : P 0 u
    · obtain ⟨v, hv, k⟩ := k1 u ((h1 u).2 ⟨hu, q⟩)
      exact ⟨v, (hB v).2 (.inl hv), Fin.cases (iff_of_true q ((h1 v).1 (s1 v hv)).2) k⟩
    · obtain ⟨v, hv, k⟩ := k2 u ((h2 u).2 ⟨hu, q⟩)
      exact ⟨v, (hB v).2 (.inr hv), Fin.cases (iff_of_false q ((h2 v).1 (s2 v hv)).2) k⟩

/-- The same for properties indexed by a finite set of the model. -/
theorem Fi.reps {F : M} (hF : Fi F) {G : M → M → Prop} (hG : C2 G) (A : M) : ∃ B, Fi B ∧ (∀ u, u ε B → u ε A) ∧
    ∀ u, u ε A → ∃ v, v ε B ∧ ∀ f, f ε F → (G u f ↔ G v f) := by
  refine hF.ind (P := fun F => ∀ A, ∃ B, Fi B ∧ (∀ u, u ε B → u ε A) ∧ ∀ u, u ε A → ∃ v, v ε B ∧ ∀ f, f ε F → (G u f ↔ G v f))
    (by show Cl _; cl) (fun z hz A => ?_) (fun s t x ih _ ht A => ?_) A
  · obtain ⟨B, a, b, c⟩ := reps_fin (P := fun i : Fin 0 => i.elim0) (fun i => i.elim0) A
    exact ⟨B, a, b, fun u hu => (c u hu).imp fun v hv => ⟨hv.1, fun f hf => absurd hf (hz f)⟩⟩
  · obtain ⟨A1, h1⟩ := sep (P := fun u => G u x) (by show Cl _; cl) A
    obtain ⟨A2, h2⟩ := sep (P := fun u => ¬G u x) (by show Cl _; cl) A
    obtain ⟨B1, f1, s1, k1⟩ := ih A1
    obtain ⟨B2, f2, s2, k2⟩ := ih A2
    obtain ⟨B, hB⟩ := ex_un2 B1 B2
    refine ⟨B, f1.un f2 B hB, fun u hu => ((hB u).1 hu).elim (fun h => ((h1 u).1 (s1 u h)).1) fun h => ((h2 u).1 (s2 u h)).1, fun u hu => ?_⟩
    by_cases q : G u x
    · obtain ⟨v, hv, k⟩ := k1 u ((h1 u).2 ⟨hu, q⟩)
      exact ⟨v, (hB v).2 (.inl hv), fun f hf => ((ht f).1 hf).elim (k f) fun e => e ▸ iff_of_true q ((h1 v).1 (s1 v hv)).2⟩
    · obtain ⟨v, hv, k⟩ := k2 u ((h2 u).2 ⟨hu, q⟩)
      exact ⟨v, (hB v).2 (.inr hv), fun f hf => ((ht f).1 hf).elim (k f) fun e => e ▸ iff_of_false q ((h2 v).1 (s2 v hv)).2⟩

/-! ### The definition -/

/-- The set `c` relates the pair of `x`, `y` to the pair of `x'`, `y'`. -/
def On4 (c x y x' y' : M) : Prop := ∃ p q, (IsPair Uni.mem p x y ∧ IsPair Uni.mem q x' y') ∧ OnPair Uni.mem c p q
theorem cl_on4 : C5 (On4 (M := M)) := by show Cl _; unfold On4; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := On4) cl_on4 ?_ ?_ ?_ ?_ ?_) <;> vt)

/-- Equal atomic types. -/
def At (e x y x' y' : M) : Prop := ((x ε y ↔ x' ε y') ∧ (y ε x ↔ y' ε x')) ∧
  (OnPair Uni.mem e x y ↔ OnPair Uni.mem e x' y') ∧ (OnPair Uni.mem e y x ↔ OnPair Uni.mem e y' x')
/-- One more step back and forth. -/
def Bf4 (δ c x y x' y' : M) : Prop := On4 c x y x' y' ∧ (∀ z, z ε δ → ∃ z', z' ε δ ∧ On4 c x z x' z' ∧ On4 c z y z' y') ∧
  ∀ z', z' ε δ → ∃ z, z ε δ ∧ On4 c x z x' z' ∧ On4 c z y z' y'
theorem cl_at : C5 (At (M := M)) := by show Cl _; unfold At; cl
theorem cl_bf4 : C6 (Bf4 (M := M)) := by show Cl _; unfold Bf4; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of5 (P := At) cl_at ?_ ?_ ?_ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Bf4) cl_bf4 ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

/-- `w` is the pair of the pairs of `x`, `y` and of `x'`, `y'`, all in `δ`. -/
def Qd (δ w x y x' y' : M) : Prop := ((x ε δ ∧ y ε δ) ∧ x' ε δ ∧ y' ε δ) ∧ ∃ p q, (IsPair Uni.mem p x y ∧ IsPair Uni.mem q x' y') ∧ IsPair Uni.mem w p q
theorem cl_qd : C6 (Qd (M := M)) := by show Cl _; unfold Qd; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Qd) cl_qd ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

def Ini (e δ c : M) : Prop := ∀ w, w ε c ↔ ∃ x y x' y', Qd δ w x y x' y' ∧ At e x y x' y'
def Nxt (δ c c' : M) : Prop := ∀ w, w ε c' ↔ ∃ x y x' y', Qd δ w x y x' y' ∧ Bf4 δ c x y x' y'

/-- The pairs of `x`, `y` and of `x'`, `y'` have the same type of rank `k` in the set `δ` with the relation `e`. -/
def Ty (e δ k x y x' y' : M) : Prop := ∃ a, Ini e δ a ∧ ∃ c, Rec Uni.mem (Nxt δ) a k c ∧ On4 c x y x' y'
theorem cl_Ty : C7 (Ty (M := M)) := by
  have h1 : C3 (Ini (M := M)) := by show Cl _; unfold Ini; cl
  have h2 : C3 (Nxt (M := M)) := by show Cl _; unfold Nxt; cl
  show Cl _; unfold Ty Rec; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of7 (P := Ty) cl_Ty ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

theorem on4_of {δ c : M} {R : M → M → M → M → Prop} (h : ∀ w, w ε c ↔ ∃ x y x' y', Qd δ w x y x' y' ∧ R x y x' y') (x y x' y' : M) :
    On4 c x y x' y' ↔ ((x ε δ ∧ y ε δ) ∧ x' ε δ ∧ y' ε δ) ∧ R x y x' y' := by
  constructor
  · rintro ⟨p, q, ⟨hp, hq⟩, w, hw, k⟩
    obtain ⟨x1, y1, x2, y2, ⟨i, p', q', ⟨hp', hq'⟩, hw'⟩, r⟩ := (h w).1 k
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hw hw'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hp hp'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hq hq'
    exact ⟨i, r⟩
  · rintro ⟨i, r⟩
    obtain ⟨p, hp⟩ := axm.exists_pair x y
    obtain ⟨q, hq⟩ := axm.exists_pair x' y'
    obtain ⟨w, hw⟩ := axm.exists_pair p q
    exact ⟨p, q, ⟨hp, hq⟩, w, hw, (h w).2 ⟨x, y, x', y', ⟨i, p, q, ⟨hp, hq⟩, hw⟩, r⟩⟩

theorem ex_quad (δ : M) {R : M → M → M → M → Prop} (hR : C4 R) : ∃ c, ∀ w, w ε c ↔ ∃ x y x' y', Qd δ w x y x' y' ∧ R x y x' y' := by
  obtain ⟨a, ha⟩ := ex_prod δ
  obtain ⟨b, hb⟩ := ex_prod a
  obtain ⟨c, hc⟩ := sep (P := fun w => ∃ x y x' y', Qd δ w x y x' y' ∧ R x y x' y') (by show Cl _; cl) b
  exact ⟨c, fun w => (hc w).trans (and_iff_right_of_imp fun ⟨x, y, x', y', ⟨⟨⟨hx, hy⟩, hx', hy'⟩, p, q, ⟨hp, hq⟩, hw⟩, _⟩ =>
    hb p q w (ha x y p hx hy hp) (ha x' y' q hx' hy' hq) hw)⟩

theorem nxt_val (δ a : M) : ∀ n : M, Num Uni.mem n → ∃ c, Rec Uni.mem (Nxt δ) a n c ∧ ∀ c', Rec Uni.mem (Nxt δ) a n c' → c' = c := by
  have h2 : C2 (Nxt δ) := by show Cl _; unfold Nxt; cl
  have h3 := cl_rec h2
  refine num_ind (by show Cl _; cl) (fun z hz => ⟨a, (axm.rec_zero hz).2 rfl, fun c' h => (axm.rec_zero hz).1 h⟩) ?_
  rintro n n' _ ⟨c, r, u⟩ sn
  obtain ⟨d, hd⟩ := ex_quad δ (R := Bf4 δ c) (by show Cl _; cl)
  refine ⟨d, (axm.rec_succ sn).2 ⟨c, r, hd⟩, fun d' h' => ?_⟩
  obtain ⟨c', r', g⟩ := (axm.rec_succ sn).1 h'
  exact ext fun w => (g w).trans (u c' r' ▸ (hd w).symm)

theorem ex_ini (e δ : M) : ∃ a, Ini e δ a ∧ ∀ a', Ini e δ a' → a' = a := by
  obtain ⟨a, ha⟩ := ex_quad δ (R := At e) (by show Cl _; cl)
  exact ⟨a, ha, fun a' h => ext fun w => (h w).trans (ha w).symm⟩

section
variable {e δ : M}

theorem ty_zero {k : M} (hk : IsZero Uni.mem k) {x y x' y' : M} :
    Ty e δ k x y x' y' ↔ ((x ε δ ∧ y ε δ) ∧ x' ε δ ∧ y' ε δ) ∧ At e x y x' y' := by
  obtain ⟨a, ha, u⟩ := ex_ini e δ
  rw [← on4_of ha]
  constructor
  · rintro ⟨a', ha', c, r, h⟩
    rw [u a' ha'] at r
    exact (axm.rec_zero hk).1 r ▸ h
  · exact fun h => ⟨a, ha, a, (axm.rec_zero hk).2 rfl, h⟩

theorem ty_succ {k k' : M} (nk : Num Uni.mem k) (sk : IsSucc Uni.mem k k') {x y x' y' : M} :
    Ty e δ k' x y x' y' ↔ ((x ε δ ∧ y ε δ) ∧ x' ε δ ∧ y' ε δ) ∧ Ty e δ k x y x' y' ∧
      (∀ z, z ε δ → ∃ z', z' ε δ ∧ Ty e δ k x z x' z' ∧ Ty e δ k z y z' y') ∧
      ∀ z', z' ε δ → ∃ z, z ε δ ∧ Ty e δ k x z x' z' ∧ Ty e δ k z y z' y' := by
  obtain ⟨a, ha, u⟩ := ex_ini e δ
  obtain ⟨c, r, uc⟩ := nxt_val δ a k nk
  obtain ⟨d, hd⟩ := ex_quad δ (R := Bf4 δ c) (by show Cl _; cl)
  have t : ∀ {x y x' y'}, Ty e δ k x y x' y' ↔ On4 c x y x' y' := fun {x y x' y'} =>
    ⟨fun ⟨a', ha', c', r', h⟩ => by rw [u a' ha'] at r'; exact uc c' r' ▸ h, fun h => ⟨a, ha, c, r, h⟩⟩
  simp only [t]
  refine Iff.trans ?_ (on4_of (c := d) hd x y x' y')
  constructor
  · rintro ⟨a', ha', d', r', h⟩
    rw [u a' ha'] at r'
    obtain ⟨c', r1, g⟩ := (axm.rec_succ sk).1 r'
    rw [uc c' r1] at g
    exact (ext fun w => (g w).trans (hd w).symm : d' = d) ▸ h
  · exact fun h => ⟨a, ha, d, (axm.rec_succ sk).2 ⟨c, r, hd⟩, h⟩

theorem Ty.dom {k : M} (nk : Num Uni.mem k) {x y x' y' : M} (h : Ty e δ k x y x' y') : (x ε δ ∧ y ε δ) ∧ x' ε δ ∧ y' ε δ := by
  rcases num_cases k nk with hz | ⟨j, nj, sj⟩
  · exact ((ty_zero hz).1 h).1
  · exact ((ty_succ nj sj).1 h).1

theorem ty_refl : ∀ k : M, Num Uni.mem k → ∀ x y, x ε δ → y ε δ → Ty e δ k x y x y := by
  refine num_ind (by show Cl _; cl) (fun z hz x y hx hy => (ty_zero hz).2 ⟨⟨⟨hx, hy⟩, hx, hy⟩, ⟨Iff.rfl, Iff.rfl⟩, Iff.rfl, Iff.rfl⟩) ?_
  intro k k' nk ih sk x y hx hy
  exact (ty_succ nk sk).2 ⟨⟨⟨hx, hy⟩, hx, hy⟩, ih x y hx hy, fun z hz => ⟨z, hz, ih x z hx hz, ih z y hz hy⟩, fun z hz => ⟨z, hz, ih x z hx hz, ih z y hz hy⟩⟩

theorem ty_symm : ∀ k : M, Num Uni.mem k → ∀ x y x' y', Ty e δ k x y x' y' → Ty e δ k x' y' x y := by
  refine num_ind (by show Cl _; cl) (fun z hz x y x' y' h => ?_) ?_
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩, f, g⟩ := (ty_zero hz).1 h
    exact (ty_zero hz).2 ⟨⟨b, a⟩, ⟨c.symm, d.symm⟩, f.symm, g.symm⟩
  · intro k k' nk ih sk x y x' y' h
    obtain ⟨⟨a, b⟩, c, d, f⟩ := (ty_succ nk sk).1 h
    exact (ty_succ nk sk).2 ⟨⟨b, a⟩, ih _ _ _ _ c, fun z hz => let ⟨w, hw, r, s⟩ := f z hz; ⟨w, hw, ih _ _ _ _ r, ih _ _ _ _ s⟩,
      fun z hz => let ⟨w, hw, r, s⟩ := d z hz; ⟨w, hw, ih _ _ _ _ r, ih _ _ _ _ s⟩⟩

theorem ty_trans : ∀ k : M, Num Uni.mem k → ∀ x y x' y' x'' y'', Ty e δ k x y x' y' → Ty e δ k x' y' x'' y'' → Ty e δ k x y x'' y'' := by
  refine num_ind (by show Cl _; cl) (fun z hz x y x' y' x'' y'' h h' => ?_) ?_
  · obtain ⟨⟨a, b⟩, ⟨c, d⟩, f, g⟩ := (ty_zero hz).1 h
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩, f', g'⟩ := (ty_zero hz).1 h'
    exact (ty_zero hz).2 ⟨⟨a, b'⟩, ⟨c.trans c', d.trans d'⟩, f.trans f', g.trans g'⟩
  · intro k k' nk ih sk x y x' y' x'' y'' h h'
    obtain ⟨⟨a, b⟩, c, d, f⟩ := (ty_succ nk sk).1 h
    obtain ⟨⟨a', b'⟩, c', d', f'⟩ := (ty_succ nk sk).1 h'
    exact (ty_succ nk sk).2 ⟨⟨a, b'⟩, ih _ _ _ _ _ _ c c', fun z hz => by
      obtain ⟨w, hw, r, s⟩ := d z hz
      obtain ⟨v, hv, r', s'⟩ := d' w hw
      exact ⟨v, hv, ih _ _ _ _ _ _ r r', ih _ _ _ _ _ _ s s'⟩, fun z hz => by
      obtain ⟨w, hw, r, s⟩ := f' z hz
      obtain ⟨v, hv, r', s'⟩ := f w hw
      exact ⟨v, hv, ih _ _ _ _ _ _ r' r, ih _ _ _ _ _ _ s' s⟩⟩

theorem ty_mono {j k : Om M} (l : j ≤ k) {x y x' y' : M} : Ty e δ k.1 x y x' y' → Ty e δ j.1 x y x' y' := by
  obtain ⟨m, rfl⟩ := le_iff_exists_add.1 l
  refine Om.ind' (P := fun m : Om M => Ty e δ (j+m).1 x y x' y' → Ty e δ j.1 x y x' y')
    (Q := fun m => ∀ k, IsAdd Uni.mem j.1 m k → Ty e δ k x y x' y' → Ty e δ j.1 x y x' y') (by show Cl _; cl)
    (fun m => ⟨fun h => h _ (Om.add_spec.2 rfl), fun h k hk => (Om.add_spec.1 hk) ▸ h⟩) (by rw [add_zero]; exact id) (fun m ih h => ih ?_) m
  rw [Om.add_s] at h
  exact ((ty_succ (j+m).2 (Om.succ_spec _)).1 h).2.1

theorem Ty.at {k : Om M} {x y x' y' : M} (h : Ty e δ k.1 x y x' y') : At e x y x' y' :=
  ((ty_zero Om.zero_spec).1 (ty_mono (zero_le : 0 ≤ k) h)).2

/-- **Finitely many types**, for every rank. -/
theorem ty_reps (e δ : M) (oδ : IsOrd δ) : ∀ k : M, Num Uni.mem k → ∃ B, Fi B ∧ ∀ x y, x ε δ → y ε δ → ∃ p, p ε B ∧ ∃ x' y', IsPair Uni.mem p x' y' ∧ Ty e δ k x y x' y' := by
  obtain ⟨q, hq⟩ := ex_prod δ
  obtain ⟨A, hA⟩ := sep (P := fun p => ∃ x y, (x ε δ ∧ y ε δ) ∧ IsPair Uni.mem p x y) (by show Cl _; cl) q
  have mA : ∀ {x y p}, x ε δ → y ε δ → IsPair Uni.mem p x y → p ε A := fun {x y p} hx hy hp => (hA p).2 ⟨hq x y p hx hy hp, x, y, ⟨hx, hy⟩, hp⟩
  refine num_ind (by show Cl _; cl) (fun z hz => ?_) ?_
  · obtain ⟨B, fB, sB, h⟩ := reps_fin (P := ![fun p : M => ∃ x y, IsPair Uni.mem p x y ∧ x ε y, fun p => ∃ x y, IsPair Uni.mem p x y ∧ y ε x,
        fun p => ∃ x y, IsPair Uni.mem p x y ∧ OnPair Uni.mem e x y, fun p => ∃ x y, IsPair Uni.mem p x y ∧ OnPair Uni.mem e y x])
      (fun | 0 => by show Cl fun v : Fin 1 → M => ∃ x y, IsPair Uni.mem (v 0) x y ∧ x ε y; cl
           | 1 => by show Cl fun v : Fin 1 → M => ∃ x y, IsPair Uni.mem (v 0) x y ∧ y ε x; cl
           | 2 => by show Cl fun v : Fin 1 → M => ∃ x y, IsPair Uni.mem (v 0) x y ∧ OnPair Uni.mem e x y; cl
           | 3 => by show Cl fun v : Fin 1 → M => ∃ x y, IsPair Uni.mem (v 0) x y ∧ OnPair Uni.mem e y x; cl) A
    refine ⟨B, fB, fun x y hx hy => ?_⟩
    obtain ⟨p, hp⟩ := axm.exists_pair x y
    obtain ⟨v, hv, k⟩ := h p (mA hx hy hp)
    obtain ⟨_, x', y', ⟨hx', hy'⟩, hp'⟩ := (hA v).1 (sB v hv)
    have get : ∀ {R : M → M → Prop} {p x y}, IsPair Uni.mem p x y → ((∃ x y, IsPair Uni.mem p x y ∧ R x y) ↔ R x y) := fun {R p x y} hp =>
      ⟨fun ⟨_, _, h, r⟩ => by obtain ⟨rfl, rfl⟩ := axm.pair_inj hp h; exact r, fun r => ⟨_, _, hp, r⟩⟩
    have a0 := (get (R := fun x y => x ε y) hp).symm.trans ((k 0).trans (get hp'))
    have a1 := (get (R := fun x y => y ε x) hp).symm.trans ((k 1).trans (get hp'))
    have a2 := (get (R := fun x y => OnPair Uni.mem e x y) hp).symm.trans ((k 2).trans (get hp'))
    have a3 := (get (R := fun x y => OnPair Uni.mem e y x) hp).symm.trans ((k 3).trans (get hp'))
    exact ⟨v, hv, x', y', hp', (ty_zero hz).2 ⟨⟨⟨hx, hy⟩, hx', hy'⟩, ⟨a0, a1⟩, a2, a3⟩⟩
  · rintro k k' nk ⟨B, ⟨n, nn, sB⟩, hB⟩ sk
    obtain ⟨Q, sQ, hQ⟩ := sz_prod (b := ⟨n, nn⟩) sB
    let G u r := ∃ p1 p2, ((p1 ε B ∧ p2 ε B) ∧ IsPair Uni.mem r p1 p2) ∧ ∃ x y, IsPair Uni.mem u x y ∧ ∃ x1 y1 x2 y2, (IsPair Uni.mem p1 x1 y1 ∧ IsPair Uni.mem p2 x2 y2) ∧
      ∃ z, z ε δ ∧ Ty e δ k x z x1 y1 ∧ Ty e δ k z y x2 y2
    obtain ⟨C, fC, sC, h⟩ := Fi.reps ⟨_, Subtype.prop _, sQ⟩ (G := G) (by show Cl _; cl) A
    refine ⟨C, fC, fun x y hx hy => ?_⟩
    obtain ⟨p, hp⟩ := axm.exists_pair x y
    obtain ⟨v, hv, g⟩ := h p (mA hx hy hp)
    obtain ⟨_, x', y', ⟨hx', hy'⟩, hp'⟩ := (hA v).1 (sC v hv)
    -- a middle label on one side has one of the same types on the other
    have go : ∀ {p v x y x' y'}, (∀ r, r ε Q → (G p r ↔ G v r)) → IsPair Uni.mem p x y → IsPair Uni.mem v x' y' → x ε δ → y ε δ →
        ∀ z, z ε δ → ∃ z', z' ε δ ∧ Ty e δ k x z x' z' ∧ Ty e δ k z y z' y' := by
      intro p v x y x' y' g hp hv hx hy z hz
      obtain ⟨p1, h1, x1, y1, q1, t1⟩ := hB x z hx hz
      obtain ⟨p2, h2, x2, y2, q2, t2⟩ := hB z y hz hy
      obtain ⟨r, hr⟩ := axm.exists_pair p1 p2
      obtain ⟨p1', p2', ⟨_, hr'⟩, x3, y3, hv', x1', y1', x2', y2', ⟨q1', q2'⟩, z', hz', s1, s2⟩ := (g r (hQ p1 p2 r h1 h2 hr)).1
        ⟨p1, p2, ⟨⟨h1, h2⟩, hr⟩, x, y, hp, x1, y1, x2, y2, ⟨q1, q2⟩, z, hz, t1, t2⟩
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hr hr'
      obtain ⟨rfl, rfl⟩ := axm.pair_inj hv hv'
      obtain ⟨rfl, rfl⟩ := axm.pair_inj q1 q1'
      obtain ⟨rfl, rfl⟩ := axm.pair_inj q2 q2'
      exact ⟨z', hz', ty_trans k nk _ _ _ _ _ _ t1 (ty_symm k nk _ _ _ _ s1), ty_trans k nk _ _ _ _ _ _ t2 (ty_symm k nk _ _ _ _ s2)⟩
    have f1 := go g hp hp' hx hy
    have f2 := go (fun r hr => (g r hr).symm) hp' hp hx' hy'
    refine ⟨v, hv, x', y', hp', (ty_succ nk sk).2 ⟨⟨⟨hx, hy⟩, hx', hy'⟩, ?_, f1, fun z hz => ?_⟩⟩
    · obtain ⟨z, hz, t1, t2⟩ := f1 x hx
      have a := (Ty.at (k := ⟨k, nk⟩) t1).1
      have e : z = x' := (tri (oδ.mem hz) (oδ.mem hx')).elim (fun l => absurd (a.2.2 l) (irr x)) fun h => h.elim id fun l => absurd (a.1.2 l) (irr x)
      exact e ▸ t2
    · obtain ⟨w, hw, r, s⟩ := f2 z hz
      exact ⟨w, hw, ty_symm k nk _ _ _ _ r, ty_symm k nk _ _ _ _ s⟩
end

/-! ### Least answers -/

/-- `z` is the least label with its types over `x` and `y`. -/
def Lz (e δ k x y z : M) : Prop := z ε δ ∧ ∀ z', z' ε z → ¬(Ty e δ k x z x z' ∧ Ty e δ k z y z' y)
theorem cl_lz : C6 (Lz (M := M)) := by show Cl _; unfold Lz; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of6 (P := Lz) cl_lz ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)

theorem exists_lz {e : M} {δ : Od M} (k : Om M) {x y z : M} (hx : x ε δ.1) (hy : y ε δ.1) (hz : z ε δ.1) :
    ∃ m, Lz e δ.1 k.1 x y m ∧ (m ε z ∨ m = z) ∧ Ty e δ.1 k.1 x z x m ∧ Ty e δ.1 k.1 z y m y := by
  obtain ⟨m, ⟨hm, h⟩, l⟩ := least (P := fun m => m ε δ.1 ∧ Ty e δ.1 k.1 x z x m ∧ Ty e δ.1 k.1 z y m y) (by show Cl _; cl)
    ⟨⟨z, δ.2.mem hz⟩, hz, ty_refl _ k.2 _ _ hx hz, ty_refl _ k.2 _ _ hz hy⟩
  refine ⟨m.1, ⟨hm, fun z' hz' h' => ?_⟩, le_def.1 (l ⟨z, δ.2.mem hz⟩ ⟨hz, ty_refl _ k.2 _ _ hx hz, ty_refl _ k.2 _ _ hz hy⟩), h⟩
  have := l ⟨z', m.2.mem hz'⟩ ⟨δ.2.tr hz' hm, ty_trans _ k.2 _ _ _ _ _ _ h.1 h'.1, ty_trans _ k.2 _ _ _ _ _ _ h.2 h'.2⟩
  exact absurd this (not_le.2 hz')

/-- One number bounds the least answers over all pairs. -/
theorem lz_sz (e : M) (δ : Od M) (k : Om M) : ∃ q : Om M, ∀ x y, x ε δ.1 → y ε δ.1 → ∃ Q, Sz Q q.1 ∧ ∀ z, z ε Q ↔ Lz e δ.1 k.1 x y z := by
  obtain ⟨B, ⟨b, nb, sB⟩, hB⟩ := ty_reps e δ.1 δ.2 k.1 k.2
  let b' : Om M := ⟨b, nb⟩
  obtain ⟨Q, sQ, hQ⟩ := sz_prod (b := b') sB
  refine ⟨1 * b' * b', fun x y hx hy => ?_⟩
  obtain ⟨L, hL⟩ := sep (P := fun z => Lz e δ.1 k.1 x y z) (by show Cl _; cl) δ.1
  have hL : ∀ z, z ε L ↔ Lz e δ.1 k.1 x y z := fun z => (hL z).trans (and_iff_right_of_imp fun h => h.1)
  refine ⟨L, sQ.inj (R := fun z r => ∃ p1 p2 x1 y1 x2 y2, IsPair Uni.mem r p1 p2 ∧ (IsPair Uni.mem p1 x1 y1 ∧ IsPair Uni.mem p2 x2 y2) ∧
    Ty e δ.1 k.1 x z x1 y1 ∧ Ty e δ.1 k.1 z y x2 y2) (by show Cl _; cl) (fun z hz => ?_) ?_, hL⟩
  · have hz := ((hL z).1 hz).1
    obtain ⟨p1, h1, x1, y1, q1, t1⟩ := hB x z hx hz
    obtain ⟨p2, h2, x2, y2, q2, t2⟩ := hB z y hz hy
    obtain ⟨r, hr⟩ := axm.exists_pair p1 p2
    exact ⟨r, hQ p1 p2 r h1 h2 hr, p1, p2, x1, y1, x2, y2, hr, ⟨q1, q2⟩, t1, t2⟩
  · rintro z z' r hz hz' ⟨p1, p2, x1, y1, x2, y2, hr, ⟨q1, q2⟩, t1, t2⟩ ⟨p1', p2', x1', y1', x2', y2', hr', ⟨q1', q2'⟩, t1', t2'⟩
    obtain ⟨rfl, rfl⟩ := axm.pair_inj hr hr'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj q1 q1'
    obtain ⟨rfl, rfl⟩ := axm.pair_inj q2 q2'
    have s1 := ty_trans _ k.2 _ _ _ _ _ _ t1 (ty_symm _ k.2 _ _ _ _ t1')
    have s2 := ty_trans _ k.2 _ _ _ _ _ _ t2 (ty_symm _ k.2 _ _ _ _ t2')
    have a := (hL z).1 hz
    have a' := (hL z').1 hz'
    rcases tri (δ.2.mem a.1) (δ.2.mem a'.1) with l | l | l
    · exact absurd ⟨ty_symm _ k.2 _ _ _ _ s1, ty_symm _ k.2 _ _ _ _ s2⟩ (a'.2 z l)
    · exact l
    · exact absurd ⟨s1, s2⟩ (a.2 z' l)

end Samples.Uni
