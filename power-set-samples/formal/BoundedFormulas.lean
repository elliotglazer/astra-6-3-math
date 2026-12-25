import Certificate

/-! One bounded formula for a condition in all models of arithmetic, and the
formula for certificates. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

/-- A term, uniformly in the structure. -/
def Te {n : ℕ} (f : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N) : Prop :=
  ∃ t : ArTerm Empty n, ∀ (N : Type) [CommSemiring N] [LinearOrder N] (e : Fin n → N), t.val (fun c : Empty => (c.elim : N)) e = f N e

/-- A bounded formula, uniformly in the structure. -/
def Bf {n : ℕ} (P : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → Prop) : Prop :=
  ∃ φ : ArFml Empty n, φ.Bounded ∧ ∀ (N : Type) [CommSemiring N] [LinearOrder N] (e : Fin n → N),
    φ.Sat (fun c : Empty => (c.elim : N)) e ↔ P N e

namespace Te
variable {n : ℕ} {f g : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N}
theorem var (i : Fin n) : Te fun N _ _ (e : Fin n → N) => e i := ⟨.var i, fun _ _ _ _ => rfl⟩
theorem zero : Te fun N _ _ (_ : Fin n → N) => (0 : N) := ⟨.zero, fun _ _ _ _ => rfl⟩
theorem one : Te fun N _ _ (_ : Fin n → N) => (1 : N) := ⟨.one, fun _ _ _ _ => rfl⟩
theorem add (hf : Te f) (hg : Te g) : Te fun N _ _ e => f N e + g N e :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.add s t, fun N _ _ e => by dsimp only; rw [← h, ← k]; rfl⟩
theorem mul (hf : Te f) (hg : Te g) : Te fun N _ _ e => f N e * g N e :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.mul s t, fun N _ _ e => by dsimp only; rw [← h, ← k]; rfl⟩
theorem cast : ∀ s : ℕ, Te fun N _ _ (_ : Fin n → N) => (s : N)
  | 0 => let ⟨t, h⟩ := zero (n := n); ⟨t, fun N _ _ e => (h N e).trans Nat.cast_zero.symm⟩
  | s+1 => let ⟨t, h⟩ := (cast s).add (one (n := n)); ⟨t, fun N _ _ e => (h N e).trans (Nat.cast_succ s).symm⟩
theorem two : Te fun N _ _ (_ : Fin n → N) => (2 : N) :=
  let ⟨t, h⟩ := (one (n := n)).add one; ⟨t, fun N _ _ e => (h N e).trans one_add_one_eq_two⟩
end Te

namespace Bf
variable {n : ℕ} {P Q : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → Prop}
  {f g : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N}
theorem iff (h : Bf P) (e : ∀ (N : Type) [CommSemiring N] [LinearOrder N] x, P N x ↔ Q N x) : Bf Q :=
  let ⟨φ, b, k⟩ := h; ⟨φ, b, fun N _ _ x => (k N x).trans (e N x)⟩
theorem eq (hf : Te f) (hg : Te g) : Bf fun N _ _ e => f N e = g N e :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.eq s t, .eq s t, fun N _ _ e => by dsimp only; rw [← h, ← k]; exact Iff.rfl⟩
theorem lt (hf : Te f) (hg : Te g) : Bf fun N _ _ e => f N e < g N e :=
  let ⟨s, h⟩ := hf; let ⟨t, k⟩ := hg; ⟨.lt s t, .lt s t, fun N _ _ e => by dsimp only; rw [← h, ← k]; exact Iff.rfl⟩
theorem not (h : Bf P) : Bf fun N _ _ e => ¬P N e :=
  let ⟨φ, b, h⟩ := h; ⟨.not φ, .not b, fun N _ _ e => not_congr (h N e)⟩
theorem and (h : Bf P) (k : Bf Q) : Bf fun N _ _ e => P N e ∧ Q N e :=
  let ⟨φ, b, h⟩ := h; let ⟨ψ, c, k⟩ := k; ⟨.and φ ψ, .and b c, fun N _ _ e => and_congr (h N e) (k N e)⟩
theorem or (h : Bf P) (k : Bf Q) : Bf fun N _ _ e => P N e ∨ Q N e := (h.not.and k.not).not.iff fun N _ _ e => by tauto
theorem imp (h : Bf P) (k : Bf Q) : Bf fun N _ _ e => P N e → Q N e := (h.and k.not).not.iff fun N _ _ e => by tauto
theorem bi (h : Bf P) (k : Bf Q) : Bf fun N _ _ e => P N e ↔ Q N e :=
  ((h.imp k).and (k.imp h)).iff fun N _ _ e => by tauto
theorem le (hf : Te f) (hg : Te g) : Bf fun N _ _ e => f N e ≤ g N e := (lt hg hf).not.iff fun _ _ _ _ => not_lt
/-- Quantifiers bounded by a variable. -/
theorem ex {P : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N → Prop} (i : Fin n)
    (h : Bf fun N _ _ (e : Fin (n+1) → N) => P N (fun i => e i.succ) (e 0)) : Bf fun N _ _ e => ∃ x, x < e i ∧ P N e x :=
  let ⟨_, b, h⟩ := h; ⟨_, .ex i b, fun _ _ _ _ => exists_congr fun _ => and_congr_right fun _ => h _ _⟩
theorem all {P : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N → Prop} (i : Fin n)
    (h : Bf fun N _ _ (e : Fin (n+1) → N) => P N (fun i => e i.succ) (e 0)) : Bf fun N _ _ e => ∀ x, x < e i → P N e x :=
  (ex (P := fun N _ _ e x => ¬P N e x) i h.not).not.iff fun N _ _ e => by push Not; rfl
end Bf

syntax "te" : tactic
macro_rules | `(tactic| te) => `(tactic| repeat' (first
  | exact Te.var _ | exact Te.zero | exact Te.one | exact Te.two | exact Te.cast _
  | with_reducible apply Te.add | with_reducible apply Te.mul))
/-- Proves that a condition is a bounded formula. New predicates are added to `bf_atom`. -/
syntax "bf_atom" : tactic
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.eq) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.lt) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.le) <;> te)
syntax "bf" : tactic
macro_rules | `(tactic| bf) => `(tactic| repeat' (first
  | bf_atom
  | with_reducible apply Bf.ex
  | with_reducible apply Bf.all
  | with_reducible apply Bf.and
  | with_reducible apply Bf.or
  | with_reducible apply Bf.bi
  | with_reducible apply Bf.not
  | with_reducible apply Bf.imp))

/-! ### Coded relations -/

section
variable {N : Type u} [CommSemiring N] [LinearOrder N]

/-- Membership in a coded set, with a bound for the quotient. -/
def Ab (b c m p : N) : Prop := ∃ w, w < b ∧ c = (1 + (p + 1) * m) * w

/-- The relations on numbers up to `l` given by one coded set. -/
def dec (b l c m : N) : CRel N where
  n i v := (i ≤ l ∧ v ≤ l) ∧ Ab b c m (jj 0 (jj i v))
  D i x := (i ≤ l ∧ x ≤ l) ∧ Ab b c m (jj 1 (jj i x))
  E t x := (t ≤ l ∧ x ≤ l) ∧ Ab b c m (jj 2 (jj t x))
  G i k x := (i ≤ l ∧ k ≤ l ∧ x ≤ l) ∧ Ab b c m (jj 3 (jj i (jj k x)))
  Q i x y x' y' := (i ≤ l ∧ (x ≤ l ∧ y ≤ l) ∧ x' ≤ l ∧ y' ≤ l) ∧ Ab b c m (jj 4 (jj i (jj (jj x y) (jj x' y'))))

/-- `b` bounds a code for a certificate for `d` and all its labels. -/
def HasCert (s : ℕ) (b d : N) : Prop :=
  ∃ l, l < b ∧ (d < l ∧ ∃ c, c < b ∧ ∃ m, m < b ∧ Cert s l d (dec b l c m))
end

section
variable {n : ℕ} {b c m r f g h k l : ∀ (N : Type) [CommSemiring N] [LinearOrder N], (Fin n → N) → N}
theorem Te.jj (hf : Te f) (hg : Te g) : Te fun N _ _ e => Samples.jj (f N e) (g N e) := ((hf.add hg).mul (hf.add hg)).add hf
theorem Te.four : Te fun N _ _ (_ : Fin n → N) => (4 : N) :=
  let ⟨t, h⟩ := (Te.two (n := n)).add Te.two; ⟨t, fun N _ _ e => (h N e).trans two_add_two_eq_four⟩
theorem Te.three : Te fun N _ _ (_ : Fin n → N) => (3 : N) :=
  let ⟨t, h⟩ := (Te.two (n := n)).add Te.one; ⟨t, fun N _ _ e => (h N e).trans two_add_one_eq_three⟩

theorem Bf.ab (i : Fin n) (hc : Te c) (hm : Te m) (hf : Te f) : Bf fun N _ _ e => Ab (e i) (c N e) (m N e) (f N e) := by
  obtain ⟨t1, h1⟩ := hc; obtain ⟨t2, h2⟩ := hm; obtain ⟨t3, h3⟩ := hf
  -- terms under one more quantifier
  have lift : ∀ t : ArTerm Empty n, Te fun N _ _ (e : Fin (n+1) → N) => t.val (fun c : Empty => (c.elim : N)) fun i => e i.succ := fun t => by
    induction t with
    | var i => exact .var i.succ
    | con c => exact c.elim
    | zero => exact .zero
    | one => exact .one
    | add _ _ a b => exact .add a b
    | mul _ _ a b => exact .mul a b
  refine (Bf.ex (P := fun N _ _ e w => t1.val (fun c : Empty => (c.elim : N)) e = (1 + (t3.val (fun c : Empty => (c.elim : N)) e + 1) *
    t2.val (fun c : Empty => (c.elim : N)) e) * w) i (.eq (lift t1) (.mul (.add .one (.mul (.add (lift t3) .one) (lift t2))) (.var 0)))).iff
    fun N _ _ e => ?_
  rw [h1, h2, h3]; rfl
theorem Bf.size (i : Fin n) (hr : Te r) (hc : Te c) (hm : Te m) (hf : Te f) (hg : Te g) :
    Bf fun N _ _ e => (dec (e i) (r N e) (c N e) (m N e)).n (f N e) (g N e) :=
  .and (.and (.le hf hr) (.le hg hr)) (.ab i hc hm (.jj .zero (.jj hf hg)))
theorem Bf.D (i : Fin n) (hr : Te r) (hc : Te c) (hm : Te m) (hf : Te f) (hg : Te g) :
    Bf fun N _ _ e => (dec (e i) (r N e) (c N e) (m N e)).D (f N e) (g N e) :=
  .and (.and (.le hf hr) (.le hg hr)) (.ab i hc hm (.jj .one (.jj hf hg)))
theorem Bf.E (i : Fin n) (hr : Te r) (hc : Te c) (hm : Te m) (hf : Te f) (hg : Te g) :
    Bf fun N _ _ e => (dec (e i) (r N e) (c N e) (m N e)).E (f N e) (g N e) :=
  .and (.and (.le hf hr) (.le hg hr)) (.ab i hc hm (.jj .two (.jj hf hg)))
theorem Bf.G (i : Fin n) (hr : Te r) (hc : Te c) (hm : Te m) (hf : Te f) (hg : Te g) (hh : Te h) :
    Bf fun N _ _ e => (dec (e i) (r N e) (c N e) (m N e)).G (f N e) (g N e) (h N e) :=
  .and (.and (.le hf hr) (.and (.le hg hr) (.le hh hr))) (.ab i hc hm (.jj .three (.jj hf (.jj hg hh))))
theorem Bf.Q (i : Fin n) (hr : Te r) (hc : Te c) (hm : Te m) (hf : Te f) (hg : Te g) (hh : Te h) (hk : Te k) (hl : Te l) :
    Bf fun N _ _ e => (dec (e i) (r N e) (c N e) (m N e)).Q (f N e) (g N e) (h N e) (k N e) (l N e) :=
  .and (.and (.le hf hr) (.and (.and (.le hg hr) (.le hh hr)) (.and (.le hk hr) (.le hl hr))))
    (.ab i hc hm (.jj .four (.jj hf (.jj (.jj hg hh) (.jj hk hl)))))
end
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.size) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.D) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.E) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.G) <;> te)
macro_rules | `(tactic| bf_atom) => `(tactic| (with_reducible apply Bf.Q) <;> te)

set_option maxHeartbeats 1000000 in
theorem bf_cert (s : ℕ) : Bf fun N _ _ (e : Fin 5 → N) => Cert s (e 2) (e 4) (dec (e 3) (e 2) (e 1) (e 0)) := by
  simp only [cert_iff]
  bf

/-- `HasCert` is one bounded formula in all models. Variable zero is the bound. -/
theorem exists_certFml (s : ℕ) : ∃ θ : ArFml Empty 2, θ.Bounded ∧ ∀ (N : Type) [CommSemiring N] [LinearOrder N] (d b : N),
    θ.Sat (fun c : Empty => (c.elim : N)) (push b (push d Fin.elim0)) ↔ HasCert s b d := by
  have : Bf fun N _ _ (e : Fin 2 → N) => HasCert s (e 0) (e 1) :=
    .ex 0 (.and (.lt (.var 2) (.var 0)) (.ex 1 (.ex 2 (bf_cert s))))
  obtain ⟨θ, b, h⟩ := this
  exact ⟨θ, b, fun N _ _ d y => h N _⟩

/-! ### Codes for certificates -/

section
variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N]

/-- Bounds and definability of the relations of a certificate. -/
structure CRel.Fin (K : CRel N) (l : N) : Prop where
  n : ∀ {i v}, K.n i v → i ≤ l ∧ v ≤ l
  D : ∀ {i x}, K.D i x → i ≤ l ∧ x ≤ l
  E : ∀ {t x}, K.E t x → t ≤ l ∧ x ≤ l
  G : ∀ {i k x}, K.G i k x → i ≤ l ∧ k ≤ l ∧ x ≤ l
  Q : ∀ {i x y x' y'}, K.Q i x y x' y' → i ≤ l ∧ (x ≤ l ∧ y ≤ l) ∧ x' ≤ l ∧ y' ≤ l
  dn : Dfn fun e : _root_.Fin 2 → N => K.n (e 0) (e 1)
  dD : Dfn fun e : _root_.Fin 2 → N => K.D (e 0) (e 1)
  dE : Dfn fun e : _root_.Fin 2 → N => K.E (e 0) (e 1)
  dG : Dfn fun e : _root_.Fin 3 → N => K.G (e 0) (e 1) (e 2)
  dQ : Dfn fun e : _root_.Fin 5 → N => K.Q (e 0) (e 1) (e 2) (e 3) (e 4)

/-- **Finite definable certificates have codes.** -/
theorem Cert.has {s : ℕ} {l d : N} {K : CRel N} (h : Cert s l d K) (hd : d < l) (f : K.Fin l) : ∃ b, HasCert s b d := by
  let P (p : N) : Prop := (∃ i v, K.n i v ∧ p = jj 0 (jj i v)) ∨ (∃ i x, K.D i x ∧ p = jj 1 (jj i x)) ∨ (∃ t x, K.E t x ∧ p = jj 2 (jj t x)) ∨
    (∃ i k x, K.G i k x ∧ p = jj 3 (jj i (jj k x))) ∨ ∃ i x y x' y', K.Q i x y x' y' ∧ p = jj 4 (jj i (jj (jj x y) (jj x' y')))
  have tj : ∀ {n} {f g : (Fin n → N) → N}, Tm f → Tm g → Tm fun e => jj (f e) (g e) := fun hf hg => ((hf.add hg).mul (hf.add hg)).add hf
  have hP : D1 P := by
    refine .or ?_ (.or ?_ (.or ?_ (.or ?_ ?_)))
    · refine .ex (.ex (.and ?_ (.eq (.var 2) (tj (.con 0) (tj (.var 1) (.var 0))))))
      exact (f.dn.sub (a := ![fun e => e 1, fun e => e 0]) fun | 0 => .var 1 | 1 => .var 0).iff fun _ => Iff.rfl
    · refine .ex (.ex (.and ?_ (.eq (.var 2) (tj (.con 1) (tj (.var 1) (.var 0))))))
      exact (f.dD.sub (a := ![fun e => e 1, fun e => e 0]) fun | 0 => .var 1 | 1 => .var 0).iff fun _ => Iff.rfl
    · refine .ex (.ex (.and ?_ (.eq (.var 2) (tj (.con 2) (tj (.var 1) (.var 0))))))
      exact (f.dE.sub (a := ![fun e => e 1, fun e => e 0]) fun | 0 => .var 1 | 1 => .var 0).iff fun _ => Iff.rfl
    · refine .ex (.ex (.ex (.and ?_ (.eq (.var 3) (tj (.con 3) (tj (.var 2) (tj (.var 1) (.var 0))))))))
      exact (f.dG.sub (a := ![fun e => e 2, fun e => e 1, fun e => e 0]) fun | 0 => .var 2 | 1 => .var 1 | 2 => .var 0).iff fun _ => Iff.rfl
    · refine .ex (.ex (.ex (.ex (.ex (.and ?_ (.eq (.var 5) (tj (.con 4) (tj (.var 4) (tj (tj (.var 3) (.var 2)) (tj (.var 1) (.var 0)))))))))))
      exact (f.dQ.sub (a := ![fun e => e 4, fun e => e 3, fun e => e 2, fun e => e 1, fun e => e 0])
        fun | 0 => .var 4 | 1 => .var 3 | 2 => .var 2 | 3 => .var 1 | 4 => .var 0).iff fun _ => Iff.rfl
  let u := jj l l
  let B := jj 4 (jj l (jj u u))
  have l1 : l ≤ u := le_add_self
  have uu : u ≤ jj u u := le_add_self
  obtain ⟨c, m, hc⟩ := Peano.exists_code hP B
  let b := l + c + m + 1
  have cb : c < b := by
    show c < l + c + m + 1
    exact lt_of_le_of_lt (le_add_self.trans le_self_add) (lt_add_one _)
  have ab : ∀ p ≤ B, Ab b c m p ↔ P p := fun p hp => by
    refine Iff.trans ⟨fun ⟨w, _, e⟩ => ⟨w, e⟩, fun ⟨w, e⟩ => ⟨w, lt_of_le_of_lt ?_ cb, e⟩⟩ (hc p hp)
    calc w = 1 * w := (one_mul w).symm
      _ ≤ (1 + (p+1)*m) * w := mul_le_mul_left le_self_add w
      _ = c := e.symm
  have n01 : (0 : N) ≠ 1 := zero_ne_one
  have n02 : (0 : N) ≠ 2 := two_ne_zero.symm
  have n03 : (0 : N) ≠ 3 := three_ne_zero.symm
  have n04 : (0 : N) ≠ 4 := four_ne_zero.symm
  have n12 : (1 : N) ≠ 2 := by norm_num
  have n13 : (1 : N) ≠ 3 := by norm_num
  have n14 : (1 : N) ≠ 4 := by norm_num
  have n23 : (2 : N) ≠ 3 := by norm_num
  have n24 : (2 : N) ≠ 4 := by norm_num
  have n34 : (3 : N) ≠ 4 := by norm_num
  have t4 : (0 : N) ≤ 4 ∧ (1 : N) ≤ 4 ∧ (2 : N) ≤ 4 ∧ (3 : N) ≤ 4 := by norm_num
  have e : K = dec b l c m := by
    have small : ∀ {q i x : N}, q ≤ 4 → i ≤ l → x ≤ l → jj q (jj i x) ≤ B := fun hq hi hx =>
      jj_mono hq (jj_mono hi ((hx.trans l1).trans uu))
    have q1 : K.n = (dec b l c m).n := by
      funext i v; refine propext ⟨fun r => ⟨f.n r, (ab _ (small t4.1 (f.n r).1 (f.n r).2)).2 (.inl ⟨i, v, r, rfl⟩)⟩, fun ⟨h, r⟩ => ?_⟩
      rcases (ab _ (small t4.1 h.1 h.2)).1 r with ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, _, r, e⟩ | ⟨_, _, _, _, _, r, e⟩
      · obtain ⟨_, e⟩ := jj_inj e; obtain ⟨rfl, rfl⟩ := jj_inj e; exact r
      · exact absurd (jj_inj e).1 n01
      · exact absurd (jj_inj e).1 n02
      · exact absurd (jj_inj e).1 n03
      · exact absurd (jj_inj e).1 n04
    have q2 : K.D = (dec b l c m).D := by
      funext i v; refine propext ⟨fun r => ⟨f.D r, (ab _ (small t4.2.1 (f.D r).1 (f.D r).2)).2 (.inr (.inl ⟨i, v, r, rfl⟩))⟩, fun ⟨h, r⟩ => ?_⟩
      rcases (ab _ (small t4.2.1 h.1 h.2)).1 r with ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, _, r, e⟩ | ⟨_, _, _, _, _, r, e⟩
      · exact absurd (jj_inj e).1 n01.symm
      · obtain ⟨_, e⟩ := jj_inj e; obtain ⟨rfl, rfl⟩ := jj_inj e; exact r
      · exact absurd (jj_inj e).1 n12
      · exact absurd (jj_inj e).1 n13
      · exact absurd (jj_inj e).1 n14
    have q3 : K.E = (dec b l c m).E := by
      funext i v; refine propext ⟨fun r => ⟨f.E r, (ab _ (small t4.2.2.1 (f.E r).1 (f.E r).2)).2 (.inr (.inr (.inl ⟨i, v, r, rfl⟩)))⟩, fun ⟨h, r⟩ => ?_⟩
      rcases (ab _ (small t4.2.2.1 h.1 h.2)).1 r with ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, _, r, e⟩ | ⟨_, _, _, _, _, r, e⟩
      · exact absurd (jj_inj e).1 n02.symm
      · exact absurd (jj_inj e).1 n12.symm
      · obtain ⟨_, e⟩ := jj_inj e; obtain ⟨rfl, rfl⟩ := jj_inj e; exact r
      · exact absurd (jj_inj e).1 n23
      · exact absurd (jj_inj e).1 n24
    have q4 : K.G = (dec b l c m).G := by
      have small : ∀ {i k x : N}, i ≤ l → k ≤ l → x ≤ l → jj 3 (jj i (jj k x)) ≤ B := fun hi hk hx =>
        jj_mono t4.2.2.2 (jj_mono hi ((jj_mono hk hx).trans uu))
      funext i k v; refine propext ⟨fun r => ⟨f.G r, (ab _ (small (f.G r).1 (f.G r).2.1 (f.G r).2.2)).2 (.inr (.inr (.inr (.inl ⟨i, k, v, r, rfl⟩))))⟩, fun ⟨h, r⟩ => ?_⟩
      rcases (ab _ (small h.1 h.2.1 h.2.2)).1 r with ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, _, r, e⟩ | ⟨_, _, _, _, _, r, e⟩
      · exact absurd (jj_inj e).1 n03.symm
      · exact absurd (jj_inj e).1 n13.symm
      · exact absurd (jj_inj e).1 n23.symm
      · obtain ⟨_, e1⟩ := jj_inj e; obtain ⟨rfl, e2⟩ := jj_inj e1; obtain ⟨rfl, rfl⟩ := jj_inj e2; exact r
      · exact absurd (jj_inj e).1 n34
    have q5 : K.Q = (dec b l c m).Q := by
      have small : ∀ {i x y x' y' : N}, i ≤ l ∧ (x ≤ l ∧ y ≤ l) ∧ x' ≤ l ∧ y' ≤ l → jj 4 (jj i (jj (jj x y) (jj x' y'))) ≤ B := fun h =>
        jj_mono le_rfl (jj_mono h.1 (jj_mono (jj_mono h.2.1.1 h.2.1.2) (jj_mono h.2.2.1 h.2.2.2)))
      funext i x y x' y'; refine propext ⟨fun r => ⟨f.Q r, (ab _ (small (f.Q r))).2 (.inr (.inr (.inr (.inr ⟨i, x, y, x', y', r, rfl⟩))))⟩, fun ⟨h, r⟩ => ?_⟩
      rcases (ab _ (small h)).1 r with ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, r, e⟩ | ⟨_, _, _, r, e⟩ | ⟨_, _, _, _, _, r, e⟩
      · exact absurd (jj_inj e).1 n04.symm
      · exact absurd (jj_inj e).1 n14.symm
      · exact absurd (jj_inj e).1 n24.symm
      · exact absurd (jj_inj e).1 n34.symm
      · obtain ⟨_, e1⟩ := jj_inj e; obtain ⟨rfl, e2⟩ := jj_inj e1; obtain ⟨e3, e'⟩ := jj_inj e2
        obtain ⟨rfl, rfl⟩ := jj_inj e3; obtain ⟨rfl, rfl⟩ := jj_inj e'; exact r
    calc K = ⟨K.n, K.D, K.E, K.G, K.Q⟩ := rfl
      _ = _ := by rw [q1, q2, q3, q4, q5]
  refine ⟨b, l, ?_, hd, c, cb, m, ?_, e ▸ h⟩
  · exact lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_one _)
  · exact lt_of_le_of_lt le_add_self (lt_add_one _)
end

end Samples
