import Codes
import Clauses
import Bounds

/-! A chain for the rule with one motion. Taking every sixth sample gives a
`Chain`. Clause (b) is used on the original samples, where common witnesses for
two rows are found within two stages (`fast`). -/

open Classical

namespace Samples
namespace Squares
variable {U : Type u} {S : Squares U}

/-! ### Every sixth sample -/

/-- Bounded tables with available level sets. -/
def Nice (S : Squares U) (A : U → U → Int) : Prop :=
  (∃ L : Int, 0 ≤ L ∧ ∀ x y, -L ≤ A x y ∧ A x y ≤ L) ∧ ∀ v : Int, S.B (fun x y => A x y = v)

theorem Nice.bit {R : U → U → Prop} (h : S.B R) : S.Nice (fun x y => bit (R x y)) := by
  refine ⟨⟨1, by omega, fun x y => by have := bit_range (R x y); dsimp only; omega⟩, fun v => ?_⟩
  by_cases v1 : v = 1
  · exact h.iff fun x y => by rw [v1]; exact bit_one.symm
  · by_cases v0 : v = 0
    · exact h.not.iff fun x y => by
        rw [v0]; dsimp only
        rcases bit_cases (R x y) with ⟨a, e⟩ | ⟨a, e⟩ <;> rw [e] <;> simp [a]
    · exact (B.const False).iff fun x y => ⟨False.elim, fun e => by
        have := bit_range (R x y); dsimp only at e; omega⟩

theorem range_bound (F : Int → Int) (L : Int) : ∀ N : Nat, ∃ K : Int, 0 ≤ K ∧ ∀ n, n < N →
    -K ≤ F ((n : Int) - L) ∧ F ((n : Int) - L) ≤ K
  | 0 => ⟨0, by omega, fun _ h => by omega⟩
  | N+1 => by
    obtain ⟨K, K0, h⟩ := range_bound F L N
    let f := F ((N : Int) - L)
    refine ⟨K + (f.natAbs : Int), by omega, fun n hn => ?_⟩
    by_cases e : n = N
    · subst e; show -(K + (f.natAbs : Int)) ≤ f ∧ f ≤ K + (f.natAbs : Int); omega
    · have := h n (by omega); omega

theorem index {L a : Int} (h : -L ≤ a ∧ a ≤ L) : ∃ n : Nat, n < (2*L+1).toNat ∧ a = (n : Int) - L :=
  ⟨(a+L).toNat, by omega, by omega⟩

theorem Nice.map {A : U → U → Int} (h : S.Nice A) (F : Int → Int) : S.Nice (fun x y => F (A x y)) := by
  obtain ⟨⟨L, _, b⟩, l⟩ := h
  obtain ⟨K, K0, k⟩ := range_bound F L (2*L+1).toNat
  refine ⟨⟨K, K0, fun x y => ?_⟩, fun v => ?_⟩
  · obtain ⟨n, hn, e⟩ := index (b x y)
    dsimp only; rw [e]; exact k n hn
  · refine (B.exLt (fun n => (l ((n : Int) - L)).and (B.const (F ((n : Int) - L) = v))) (2*L+1).toNat).iff
      fun x y => ⟨fun ⟨n, _, e, f⟩ => by dsimp only; rw [e]; exact f, fun e => ?_⟩
    obtain ⟨n, hn, e'⟩ := index (b x y)
    exact ⟨n, hn, e', e' ▸ e⟩

/-- Level sets of sums along a turn. -/
theorem Nice.turn {A A' : U → U → Int} (h : S.Nice A) (k : S.Nice A') (v : Int) :
    S.B (fun x y => ∃ z, A x z + A' z y = v) := by
  obtain ⟨⟨L, _, b⟩, l⟩ := h
  refine (B.exLt (fun n => B.comp (l ((n : Int) - L)) (k.2 (v - ((n : Int) - L)))) (2*L+1).toNat).iff
    fun x y => ⟨fun ⟨n, _, z, e, f⟩ => ⟨z, by omega⟩, fun ⟨z, e⟩ => ?_⟩
  obtain ⟨n, hn, e'⟩ := index (b x z)
  exact ⟨n, hn, z, e', by omega⟩

theorem Nice.add {A A' : U → U → Int} (h : S.Nice A) (k : S.Nice A') :
    S.Nice (fun x y => A x y + A' x y) := by
  obtain ⟨⟨L, L0, b⟩, l⟩ := h
  obtain ⟨⟨L', L0', b'⟩, l'⟩ := k
  refine ⟨⟨L+L', by omega, fun x y => by have := b x y; have := b' x y; dsimp only; omega⟩, fun v => ?_⟩
  refine (B.exLt (fun n => (l ((n : Int) - L)).and (l' (v - ((n : Int) - L)))) (2*L+1).toNat).iff
    fun x y => ⟨fun ⟨n, _, e, f⟩ => by dsimp only; omega, fun e => ?_⟩
  obtain ⟨n, hn, e'⟩ := index (b x y)
  exact ⟨n, hn, e', by dsimp only at e; omega⟩

/-- Products over all labels. -/
theorem Nice.prod {A A' : U → U → Int} (h : S.Nice A) (k : S.Nice A') :
    ∃ T, S.Nice T ∧ ∀ x y, (∃ z, T x y = A x z + A' z y) ∧ ∀ z, T x y ≤ A x z + A' z y := by
  obtain ⟨L, L0, b⟩ := h.1
  obtain ⟨L', L0', b'⟩ := k.1
  have ex : ∀ x y, ∃ t : Int, (∃ z, t = A x z + A' z y) ∧ ∀ z, t ≤ A x z + A' z y := fun x y => by
    obtain ⟨z, _, l⟩ := exists_min (fun _ => True) (fun z => A x z + A' z y + L + L') ⟨S.p, trivial⟩
      fun z _ => by have := b x z; have := b' z y; omega
    exact ⟨_, ⟨z, rfl⟩, fun w => by have := l w trivial; omega⟩
  let T x y := (ex x y).choose
  have hT : ∀ x y, (∃ z, T x y = A x z + A' z y) ∧ ∀ z, T x y ≤ A x z + A' z y :=
    fun x y => (ex x y).choose_spec
  refine ⟨T, ⟨⟨L+L', by omega, fun x y => ?_⟩, fun v => ?_⟩, hT⟩
  · obtain ⟨⟨z, e⟩, _⟩ := hT x y
    have := b x z; have := b' z y; omega
  · let N := (v + L + L').toNat
    refine ((h.turn k v).and (B.exLt (fun n => h.turn k (v - 1 - (n : Int))) N).not).iff fun x y => ?_
    obtain ⟨⟨z, e⟩, l⟩ := hT x y
    constructor
    · rintro ⟨⟨w, f⟩, no⟩
      have := l w
      apply Classical.byContradiction
      intro ne
      have := b x z; have := b' z y
      exact no ⟨(v - 1 - T x y).toNat, by omega, z, by omega⟩
    · intro f
      exact ⟨⟨z, by omega⟩, fun ⟨n, _, w, f'⟩ => by have := l w; omega⟩

/-- The conditions of `Rule` on every sixth sample. -/
noncomputable def rule (S : Squares U) (n : Nat) : Rule U where
  lt := S.lt
  irrefl := S.irrefl
  trans := S.trans
  tri := S.tri
  d := n
  D i := S.D (6*i)
  mono := mono (by omega)
  p := S.p
  q := S.q
  p_mem := S.p_mem
  q_mem := S.q_mem
  p_lt_q := S.p_lt_q
  p_le _ := S.p_le _
  Vis i A := ∃ A', S.Nice A' ∧ ∀ x y, S.D (6*i) x → S.D (6*i) y → A' x y = A x y
  ext e := fun ⟨A', h, k⟩ => ⟨A', h, fun x y hx hy => (k x y hx hy).trans (e x y hx hy)⟩
  const c _ := ⟨_, (Nice.bit (B.const True)).map (fun _ => c), fun _ _ _ _ => rfl⟩
  add := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, h.add h', fun x y hx hy => by
    dsimp only; rw [k x y hx hy, k' x y hx hy]⟩
  smul c := fun ⟨_, h, k⟩ => ⟨_, h.map (fun m => c * m), fun x y hx hy => by
    dsimp only; rw [k x y hx hy]⟩
  vis_lt _ := ⟨_, Nice.bit B.lt, fun _ _ _ _ => rfl⟩
  vis_gt _ := ⟨_, Nice.bit B.lt.flip, fun _ _ _ _ => rfl⟩
  prod := by
    rintro i A B' T _ ⟨A', h, k⟩ ⟨B'', h', k'⟩ sp
    obtain ⟨T', hT, l⟩ := h.prod h'
    refine ⟨T', hT, fun x y hx hy => ?_⟩
    have up : ∀ {x}, S.D (6*i) x → S.D (6*(i+1)) x := mono (by omega)
    obtain ⟨⟨z, hz, e⟩, l1⟩ := sp x y hx hy
    obtain ⟨⟨w, f⟩, l2⟩ := l x y
    obtain ⟨w, hw, a, b⟩ := six_steps (h.2 (A' x w)) (h'.2 (B'' w y)) hx hy ⟨w, rfl, rfl⟩
    have := l1 w hw
    have := l2 z
    rw [k x z (up hx) hz, k' z y hz (up hy)] at this
    rw [k x w (up hx) hw] at a
    rw [k' w y hw (up hy)] at b
    omega
  E := S.E
  E_lt := S.E_lt
  vis_E _ := ⟨⟨_, Nice.bit B.E.flip, fun _ _ _ _ => rfl⟩, ⟨_, Nice.bit B.E, fun _ _ _ _ => rfl⟩⟩
  first := by
    rintro i A a _ ha ⟨⟨A', h, k⟩, _⟩ ⟨x, hx, fx⟩
    have ha2 : S.D (6*(i+2)) a := mono (by omega) ha
    obtain ⟨m, hm, e, l⟩ := (h.2 (A' x a)).least ha ⟨x, rfl⟩
    have hm2 : S.D (6*(i+2)) m := mono (by omega) hm
    have e' := e
    rw [k m a hm2 ha2, k x a hx ha2] at e'
    refine ⟨m, mono (by omega) hm, ⟨hm2, fun z hz => by have := fx z hz; omega⟩, fun z ⟨hz, fz⟩ => l z ?_⟩
    have a1 := fz m hm2
    have a2 := fx z hz
    show A' z a = A' x a
    rw [k z a hz ha2, k x a hx ha2]; omega
  row := by
    rintro i A a _ ha ⟨⟨A', h, k⟩, _⟩ ⟨x, hx, fx⟩ b
    have ha2 : S.D (6*(i+2)) a := mono (by omega) ha
    have f : ∀ z, S.D (6*(i+2)) z → (A' z a = A' x a ↔ ∀ w, S.D (6*(i+2)) w → A w a ≤ A z a) := by
      intro z hz
      rw [k z a hz ha2, k x a hx ha2]
      exact ⟨fun e w hw => by have := fx w hw; omega, fun e => by
        have := e x hx; have := fx z hz; omega⟩
    obtain ⟨t, ht, r⟩ := exact_row ((h.2 (A' x a)).and B.lt.flip.not) (fun _ _ h => h.2) ha
    refine ⟨t, mono (by omega) ht, fun z hz => (r z).trans ⟨fun e => ⟨hz, (f z hz).1 e.1⟩, fun e =>
      ⟨(f z hz).2 e.2, b z e⟩⟩⟩

noncomputable def chain (S : Squares U) : Chain U where
  at_ := S.rule
  depth _ := rfl
  lt := S.lt
  E := S.E
  D i := S.D (6*i)
  Vis i A := ∃ A', S.Nice A' ∧ ∀ x y, S.D (6*i) x → S.D (6*i) y → A' x y = A x y
  lt_eq _ := rfl
  E_eq _ := rfl
  D_eq _ := rfl
  Vis_eq _ := rfl
  cover x := (S.cover x).imp fun _ h => mono (by omega) h

theorem avail_iff {R : U → U → Prop} : S.chain.Avail R ↔ S.B R := by
  constructor
  · intro h i
    obtain ⟨⟨A, n, k⟩, _⟩ := h i i
    refine S.ext (fun x y hx hy => ?_) (n.2 1 i)
    have := k x y (mono (by omega) hx) (mono (by omega) hy)
    dsimp only at this ⊢
    exact congrArg bit (propext (by rw [this]; exact bit_one))
  · exact fun h _ _ => ⟨⟨_, Nice.bit h, fun _ _ _ _ => rfl⟩, ⟨_, Nice.bit h.flip, fun _ _ _ _ => rfl⟩⟩

/-! ### Two stages for two rows -/

/-- **Common witnesses two stages later**, for parameters in the third block
and witnesses in the second. -/
theorem fast {R Q : U → U → Prop} (hR : S.B R) (hQ : S.B Q) {i a b} (hi : 2 ≤ i) (ha : S.D (i+2) a)
    (hb : S.D (i+2) b) (ka : S.κ a = 2) (kb : S.κ b = 2) (h : ∃ z, S.κ z = 1 ∧ R a z ∧ Q b z) :
    ∃ z, S.D (i+4) z ∧ S.κ z = 1 ∧ R a z ∧ Q b z := by
  have main : ∀ {R Q : U → U → Prop}, S.B R → S.B Q → ∀ {a b}, S.D (i+2) a → S.D (i+2) b → S.κ a = 2 →
      S.κ b = 2 → S.lt a b → (∃ z, S.κ z = 1 ∧ R a z ∧ Q b z) →
      ∃ z, S.D (i+4) z ∧ S.κ z = 1 ∧ R a z ∧ Q b z := by
    intro R Q hR hQ a b ha hb ka kb hab h
    apply Classical.byContradiction
    intro none
    -- a cost with zeros at the failures `y < u`, in a column `x` standing for `u`
    let W (Q : U → U → Prop) (c : Nat) (y x : U) : Prop :=
      S.κ y = 2 ∧ S.κ x = c ∧ ∃ z, S.κ z = 1 ∧ R y z ∧ Q z x
    let W' (Q : U → U → Prop) (c : Nat) (y x : U) : Prop :=
      S.κ y = 2 ∧ S.κ x = c ∧ ∃ z, S.D (i+4) z ∧ S.κ z = 1 ∧ R y z ∧ Q z x
    let K (Q L : U → U → Prop) (c : Nat) (y x : U) : Int :=
      1 - (bit (W Q c y x) - bit (W' Q c y x)) + bit ((S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x)
    have sub' : ∀ {Q c y x}, W' Q c y x → W Q c y x := fun ⟨a, b, z, _, h⟩ => ⟨a, b, z, h⟩
    have cost : ∀ {Q L : U → U → Prop} (c : Nat), S.B Q → S.B L →
        S.Vis (i+3) (K Q L c) ∧ (∀ y x, 0 ≤ K Q L c y x) ∧
        (∀ y x, ¬(S.κ y = 2 ∧ S.κ x = c) → K Q L c y x = 1) ∧
        ∀ y x, K Q L c y x = 0 ↔ (W Q c y x ∧ ¬W' Q c y x) ∧ L y x := by
      intro Q L c hQ hL
      have hW : S.B (W Q c) := ((B.κ 2).and ((B.κ c).flip.and (B.comp ((B.κ 1).flip.and hR) hQ))).iff
        fun y x => and_congr_right fun _ => and_congr_right fun _ =>
          exists_congr fun z => and_assoc
      have hW' : S.Vis (i+3) (fun y x => bit (W' Q c y x)) :=
        comp1 (a := 2) (b := 1) (c := c) (fun h => by omega) hR hQ (i+3)
      have rect : S.B (fun y x => S.κ y = 2 ∧ S.κ x = c) := (B.κ 2).and (B.κ c).flip
      refine ⟨S.add (sub (S.const 1) (sub (hW _) hW')) (rect.and hL.not _), fun y x => ?_, fun y x n => ?_,
        fun y x => ?_⟩
      · have := bit_range (W Q c y x); have := bit_range (W' Q c y x)
        have := bit_range ((S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x)
        dsimp only [K]; omega
      · dsimp only [K]
        rw [bit_false fun h : W Q c y x => n ⟨h.1, h.2.1⟩, bit_false fun h : W' Q c y x => n ⟨h.1, h.2.1⟩,
          bit_false fun h : (S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x => n h.1]; rfl
      · dsimp only [K]
        have r := bit_range ((S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x)
        rcases bit_cases (W Q c y x) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
        rcases bit_cases (W' Q c y x) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e1, e2]
        · exact ⟨fun h => by omega, fun h => absurd h2 h.1.2⟩
        · constructor
          · intro h
            refine ⟨⟨h1, h2⟩, Classical.byContradiction fun n => ?_⟩
            rw [bit_true (p := (S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x) ⟨⟨h1.1, h1.2.1⟩, n⟩] at h; omega
          · rintro ⟨_, l⟩
            rw [bit_false fun h : (S.κ y = 2 ∧ S.κ x = c) ∧ ¬L y x => h.2 l]; rfl
        · exact absurd (sub' h2) h1
        · exact ⟨fun h => by omega, fun h => absurd h.1.1 h1⟩
    -- a bad column in `D 1`
    obtain ⟨k1, k2, k3, k4⟩ := cost 2 hQ.flip B.lt
    let Col : U → U → Prop := fun q x => S.κ q = 0 ∧ S.κ x = 2 ∧
      ∃ y, S.D (i+3) y ∧ S.κ y = 2 ∧ True ∧ K (fun z x => Q x z) S.lt 2 y x = 0
    have hC : S.Vis (i+2) (fun q x => bit (Col q x)) :=
      leg (a := 0) (b := 2) (c := 2) (fun h => by omega) (B.const True) k1 k2 k3
    have down : ∀ n x, n ≤ i+1 → S.D (n+1) x → Col S.p x → ∃ u, S.D 1 u ∧ Col S.p u := by
      intro n
      induction n with
      | zero => exact fun x _ hx c => ⟨x, hx, c⟩
      | succ n ih =>
        intro x hn hx c
        obtain ⟨m, hm, m0, _⟩ := one (i := n) (K := fun x q => 1 - bit (Col q x)) (p_in n)
          (sub (S.const 1) (S.flip (restrict (a := 0) (c := 2) (by omega) (by omega) hC
            fun _ _ h => ⟨h.1, h.2.1⟩))) (fun x _ => by have := bit_range (Col S.p x); omega) hx
          (by rw [bit_true c]; rfl)
        exact ih m (by omega) hm (bit_one.1 (by omega))
    obtain ⟨u, hu, _, ku, y0, hy0, _, _, z0⟩ := down (i+1) b (Nat.le_refl _) hb
      ⟨κ_zero.2 rfl, kb, a, S.mono1 ha, ka, trivial, (k4 a b).2
        ⟨⟨⟨ka, kb, h⟩, fun ⟨_, _, z, hz, h⟩ => none ⟨z, hz, h⟩⟩, hab⟩⟩
    -- represented by an anchor `t` from the second block
    obtain ⟨t, ht, lt⟩ := Lam.surj (a := 2) (a' := 1) (by omega) (.inl rfl) hu ku
    have kt := lt.1.1
    have hL : S.B (S.Lam 2 1) := B.Lam (by omega)
    have hQ' : S.B (fun z t => ∃ x, Q x z ∧ S.Lam 2 1 t x) :=
      B.comp_fun hQ.flip hL.flip fun h k => Lam.fun h k
    have hG : S.B (fun y t => ∃ x, S.lt y x ∧ S.Lam 2 1 t x) :=
      B.comp_fun B.lt hL.flip fun h k => Lam.fun h k
    obtain ⟨m1, m2, m3, m4⟩ := cost 1 hQ' hG
    have eQ : ∀ z, (∃ x, Q x z ∧ S.Lam 2 1 t x) ↔ Q u z := fun z =>
      ⟨fun ⟨x, q, l⟩ => lt.fun l ▸ q, fun q => ⟨u, q, lt⟩⟩
    have same : ∀ y, K (fun z t => ∃ x, Q x z ∧ S.Lam 2 1 t x) (fun y t => ∃ x, S.lt y x ∧ S.Lam 2 1 t x) 1 y t = 0 ↔
        K (fun z x => Q x z) S.lt 2 y u = 0 := by
      intro y
      rw [m4, k4]
      have e1 : W (fun z t => ∃ x, Q x z ∧ S.Lam 2 1 t x) 1 y t ↔ W (fun z x => Q x z) 2 y u := by
        dsimp only [W]; simp only [eQ, kt, ku]
      have e2 : W' (fun z t => ∃ x, Q x z ∧ S.Lam 2 1 t x) 1 y t ↔ W' (fun z x => Q x z) 2 y u := by
        dsimp only [W']; simp only [eQ, kt, ku]
      rw [e1, e2]
      exact and_congr_right fun _ => ⟨fun ⟨x, l, k⟩ => lt.fun k ▸ l, fun l => ⟨u, l, lt⟩⟩
    obtain ⟨β, v, hβ, kβ, zβ, bu, hv, _, r⟩ := expose (a := 2) (b := 1) (J := fun y t => S.Lam 2 1 t y)
      (by omega) m1 m2 m3 (mono hi ht) kt hL.flip (mono (by omega) hu) (lt_le (S.E_lt lt.1.2.2))
      (fun y => ⟨fun l => l.fun lt, fun e => e ▸ lt⟩) hy0 ((same y0).2 z0)
      fun y _ h => ((k4 y u).1 ((same y).1 h)).2
    have hu2 : S.D (i+2) u := mono (by omega) hu
    -- the first two members of `v` in the third block are `β` and `u`
    have f : S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) β v :=
      Fst.of (B.mem 2) hv ⟨kβ, (r β hβ).2 (.inl rfl)⟩ fun z hz ⟨_, e⟩ l => by
        rcases (r z hz).1 e with h | h
        · exact S.irrefl _ (h ▸ l)
        · exact lt_le bu (h ▸ l)
    have hRest : S.B (fun z t => (S.κ z = 2 ∧ S.E t z) ∧ ¬S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) z t) :=
      (B.mem 2).and (B.mem 2).Fst.not
    have g : S.Fst (fun z t => (S.κ z = 2 ∧ S.E t z) ∧ ¬S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) z t) u v :=
      Fst.of hRest hv ⟨⟨ku, (r u hu2).2 (.inr rfl)⟩, fun k => S.irrefl u (k.fun f ▸ bu)⟩ fun z hz ⟨⟨_, e⟩, n⟩ l => by
        rcases (r z hz).1 e with h | h
        · exact n (h ▸ f)
        · exact S.irrefl _ (h ▸ l)
    obtain ⟨⟨⟨_, _, z, kz, rz, qz⟩, no⟩, _⟩ := (k4 β u).1 ((same β).1 zβ)
    have hX : S.B (fun z v => S.κ z = 1 ∧ (∃ y, R y z ∧ S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) y v) ∧
        ∃ y, Q y z ∧ S.Fst (fun z t => (S.κ z = 2 ∧ S.E t z) ∧
          ¬S.Fst (fun z t => S.κ z = 2 ∧ S.E t z) z t) y v) :=
      (B.κ 1).and ((B.comp_fun hR.flip (B.mem 2).Fst fun h k => Fst.fun h k).and
        (B.comp_fun hQ.flip hRest.Fst fun h k => Fst.fun h k))
    obtain ⟨m, hm, ⟨km, ⟨y, ry, fy⟩, y', qy, gy⟩, _⟩ := hX.least hv ⟨z, kz, ⟨β, rz, f⟩, u, qz, g⟩
    exact no ⟨kβ, ku, m, mono (by omega) hm, km, fy.fun f ▸ ry, gy.fun g ▸ qy⟩
  rcases S.tri a b with l | l | l
  · exact main hR hQ ha hb ka kb l h
  · subst l
    obtain ⟨m, hm, h, _⟩ := ((B.κ 1).and (hR.flip.and hQ.flip)).least ha h
    exact ⟨m, S.mono1 hm, h⟩
  · obtain ⟨z, hz, k, q, r⟩ := main hQ hR hb ha kb ka l (h.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩)
    exact ⟨z, hz, k, r, q⟩

/-- The maximizers of column `a` on `D j`. -/
def Face (S : Squares U) (j : Nat) (A : U → U → Int) (a x : U) : Prop :=
  S.D j x ∧ ∀ z, S.D j z → A z a ≤ A x a

end Squares

/-- Chains with all clauses of the rule with one motion, with delay `s` in (b). -/
structure MotionChain (U : Type u) (s : Nat) extends Squares U where
  limit : ∃ w z, lt z w ∧ ∀ x, lt x w → ∃ y, lt x y ∧ lt y w
  top : ∀ i, ∃ c, D i c ∧ ∀ x, D i x → ¬lt c x
  six : ∀ {i A c}, D i c → (∀ x, D i x → ¬lt c x) → Vis (i+2) A →
    (∀ x, toSquares.Face (i+2) A c x → lt c x) →
    Certificate lt E (fun k => D (i+2+s) k ∧ ¬lt c k)
      (fun t => D (i+1) t ∧ toSquares.Face (i+2) A c t) →
    ∀ x, toSquares.Face (i+2) A c x → ∃ g, D (i+1) g ∧ ¬lt g x

namespace MotionChain
open Chain
variable {U : Type u} {s : Nat} {C : MotionChain U s}

theorem sixes (C : MotionChain U s) : Sixes C.toSquares.chain C.D s where
  mono1 := C.mono1
  cover := C.cover
  top := C.top
  late := by
    intro A hA b hb h
    have hA := Squares.avail_iff.1 hA
    obtain ⟨i, hi⟩ := C.cover b
    obtain ⟨j, hj⟩ := C.cover h
    obtain ⟨t, ht, l, r⟩ := Squares.request hA (Squares.mono (Nat.le_add_right i j) hi) hb
    refine ⟨t, l h (Squares.mono (by omega) hj), fun x => Classical.byContradiction fun n => ?_⟩
    have hX : C.toSquares.B (fun x t => ¬(C.E t x ↔ A x)) :=
      ((Squares.B.E.flip.and hA.not).or (Squares.B.E.flip.not.and hA)).iff fun x t => by
        by_cases e : C.E t x <;> by_cases f : A x <;> simp [e, f]
    obtain ⟨m, hm, k, _⟩ := hX.least ht ⟨x, n⟩
    exact k (r m hm)
  least h := (Squares.avail_iff.1 h).least
  six := by
    intro i c X hc tc hX ab ⟨y, hy, Xy⟩ cert x hx Xx
    have f : ∀ x, C.toSquares.Face (i+2) (fun x y => bit (X x y)) c x ↔ C.D (i+2) x ∧ X x c := by
      intro x
      refine and_congr_right fun _ => ⟨fun k => ?_, fun k z _ => by
        dsimp only; rw [bit_true k]; exact (bit_range _).2⟩
      have := k y (C.mono1 hy)
      dsimp only at this
      rw [bit_true Xy] at this
      exact bit_one.1 (by have := bit_range (X x c); omega)
    have e : (fun t => C.D (i+1) t ∧ X t c) = fun t => C.D (i+1) t ∧
        C.toSquares.Face (i+2) (fun x y => bit (X x y)) c t :=
      funext fun t => propext (and_congr_right fun h =>
        ⟨fun k => (f t).2 ⟨C.mono1 h, k⟩, fun k => ((f t).1 k).2⟩)
    exact C.six hc tc (Squares.avail_iff.1 hX (i+2)) (fun x k => ab x ((f x).1 k).2)
      (e ▸ cert) x ((f x).2 ⟨hx, Xx⟩)

end MotionChain

namespace Sixes
open Chain
variable {U : Type u} {C : Chain U} {D : Nat → U → Prop} {s : Nat}

/-- Families told apart by an available relation are bounded, for any delay.
This is what Replacement needs. -/
def base (S : Sixes C D s) (limit : ∃ w z, C.lt z w ∧ ∀ x, C.lt x w → ∃ y, C.lt x y ∧ C.lt y w) :
    SetChain U 0 where
  toChain := C
  Row := C.E
  avail_Row := avail_E
  Row_lt := E_lt
  limit := limit
  late := S.late
  bounded := by
    intro Φ hΦ z hz inj h _ _ inv av d
    obtain ⟨W, hW, w⟩ := d.wit.resolve_left (by omega)
    have step : ∀ {i t t'}, D (i+1) t' → Φ t → Φ t' →
        (∀ k, ¬C.lt h k → C.E t k → C.E t' k) → (∃ k, ¬C.lt h k ∧ C.E t' k ∧ ¬C.E t k) →
        ∃ k, D (i+2+s) k ∧ ¬C.lt h k ∧ C.E t' k ∧ ¬C.E t k := by
      intro i t t' ht' f f' sub e
      obtain ⟨e, all⟩ := w t t' f f' sub e
      obtain ⟨m, hm, wm, _⟩ := S.least hW ht' e
      exact ⟨m, S.mono (by omega) hm, all m wm⟩
    refine S.bounded (h := h) hΦ hz inj inv av fun i _ t t' ht ht' f f' ne => ?_
    have o := d.nested t t' f f'
    obtain ⟨k, lk, n⟩ := d.apart t t' f f' ne
    refine ⟨?_, o⟩
    rcases o with o | o
    · obtain ⟨k, hk, lk, r, n⟩ := step ht' f f' o ⟨k, lk, Classical.byContradiction fun q =>
        n ⟨o k lk, fun e => Classical.byContradiction fun m => q ⟨e, m⟩⟩⟩
      exact ⟨k, hk, lk, fun e => n (e.2 r)⟩
    · obtain ⟨k, hk, lk, r, n⟩ := step ht f' f o ⟨k, lk, Classical.byContradiction fun q =>
        n ⟨fun e => Classical.byContradiction fun m => q ⟨e, m⟩, o k lk⟩⟩
      exact ⟨k, hk, lk, fun e => n (e.1 r)⟩

end Sixes

namespace MotionChain
open Chain
variable {U : Type u} {s : Nat} {C : MotionChain U s}

/-- With one more sample every family of nested rows is bounded. Its rows are
copied with `d ≤ h` replaced by a label for `{d}`. The copies contain the first
label and the replacements do not, so `fast` applies. -/
theorem strong (C : MotionChain U s) (hs : 1 ≤ s) {Φ : U → Prop}
    (hΦ : C.toSquares.chain.Def C.toSquares.chain.Pt (fun e : Fin 1 → U => Φ (e 0)))
    {a h : U} (ha : C.toSquares.chain.Pt a) (hh : C.toSquares.chain.Pt h)
    (la : C.lt h a)
    (nested : ∀ t t', Φ t → Φ t' →
      (∀ k, ¬C.lt h k → C.E t k → C.E t' k) ∨ ∀ k, ¬C.lt h k → C.E t' k → C.E t k)
    (apart : ∀ t t', Φ t → Φ t' → (¬∀ k, ¬k = a → (C.E t k ↔ C.E t' k)) →
      ∃ k, ¬C.lt h k ∧ ¬(C.E t k ↔ C.E t' k)) :
    ∃ g, ∀ t, Φ t → ∀ k, C.E t k → ¬C.lt g k := by
  let S := C.sixes
  let M : SetChain U 0 := S.base C.limit
  have hE : M.toChain.Avail (fun t x => C.E t x) := avail_E (C := M.toChain)
  have hl : M.toChain.Avail (fun t x => C.lt t x) := avail_lt (C := M.toChain)
  have hΦu : M.toChain.Avail (fun t _ => Φ t) := Def.avail (hΦ.sub1 (.var 0))
  have pp : M.toChain.Pt C.p := by
    refine pt_of_unique (A := fun x => ¬∃ y, C.lt y x) (by dfn) (fun ⟨y, l⟩ => C.p_le y l) fun x n => ?_
    rcases C.tri x C.p with l | l | l
    · exact absurd l (C.p_le x)
    · exact l
    · exact absurd ⟨_, l⟩ n
  have ha : M.toChain.Pt a := ha
  have hh : M.toChain.Pt h := hh
  -- labels for singletons, without the first label in the row
  let Cod : U → U → Prop := fun k d => (¬C.E k C.p ∧ ¬k = C.p) ∧ (∀ x, C.E k x ↔ x = d ∧ ¬d = C.p)
  have hCod : M.toChain.Avail Cod := Def.avail <| by
    show M.toChain.Def M.toChain.Pt (fun e : Fin 2 → U => (¬C.E (e 0) C.p ∧ ¬(e 0) = C.p) ∧
      (∀ x, C.E (e 0) x ↔ x = e 1 ∧ ¬e 1 = C.p))
    dfn
  have exc : ∀ d, ∃ k, Cod k d := by
    intro d
    have ad : Any d := trivial
    have ap : Any C.p := trivial
    obtain ⟨t, l, r⟩ := SetChain.late_row (C := M) (A := fun x => x = d ∧ ¬d = C.p) (b := d) (by dfn)
      (fun x e => e.1 ▸ C.irrefl _) C.p
    exact ⟨t, ⟨fun e => by have := (r _).1 e; exact this.2 this.1.symm, fun e => C.irrefl _ (e ▸ l)⟩, r⟩
  let Cd : U → U → Prop := fun k d => Cod k d ∧ ∀ w, C.lt w k → ¬Cod w d
  have hCd : M.toChain.Avail Cd := Def.avail <| by
    show M.toChain.Def M.toChain.Pt (fun e : Fin 2 → U => Cod (e 0) (e 1) ∧
      ∀ w, C.lt w (e 0) → ¬Cod w (e 1))
    dfn
  have cinj : ∀ {k d d'}, Cd k d → Cd k d' → d = d' := by
    intro k d d' x y
    by_cases e : d = C.p
    · by_cases e' : d' = C.p
      · exact e.trans e'.symm
      · exact absurd (((x.1.2 d').1 ((y.1.2 d').2 ⟨rfl, e'⟩)).2) (fun n => n e)
    · exact ((y.1.2 d).1 ((x.1.2 d).2 ⟨rfl, e⟩)).1
  have exCd : ∀ d, ∃ k, Cd k d := by
    intro d
    have ad : Any d := trivial
    obtain ⟨k, c, l⟩ := Def.least (C := M.toChain) (A := fun k => Cod k d) (by dfn) (exc d)
    exact ⟨k, c, fun w lw cw => l w cw lw⟩
  obtain ⟨β, pβ, ⟨aβ, cβ⟩, _⟩ := Def.least_pt (C := M.toChain)
    (A := fun b => ¬C.lt b a ∧ ∀ d, ¬C.lt h d → ∃ k, ¬C.lt b k ∧ Cd k d) (by dfn) (by
      obtain ⟨b, hb⟩ := SetChain.collect (C := M) (R := fun d k => Cd k d) (by dfn) h
        fun d _ => exCd d
      obtain ⟨m, m1, m2⟩ := SetChain.exists_ub (C := M) b a
      exact ⟨m, m2, fun d hd => (hb d hd).imp fun k k' => ⟨le_trans k'.1 m1, k'.2⟩⟩)
  obtain ⟨z, b, pb, hz, inj, lo, hi, lb⟩ := SetChain.six_above (C := M) pβ
  let Ro (t T : U) : Prop := ∀ k, ¬k = z 0 → (C.E T k ↔ k = C.p ∨
    (¬C.lt β k ∧ ∃ d, ¬C.lt h d ∧ C.E t d ∧ Cd k d) ∨ (C.E t k ∧ C.lt b k))
  let Ψ : U → Prop := fun T => ∃ t, Φ t ∧ Ro t T
  have z0 := hz 0
  have hΨ : M.toChain.Def M.toChain.Pt (fun e : Fin 1 → U => Ψ (e 0)) := by
    show M.toChain.Def M.toChain.Pt (fun e : Fin 1 → U => ∃ t, Φ t ∧ ∀ k, ¬k = z 0 → (C.E (e 0) k ↔
      k = C.p ∨ (¬C.lt β k ∧ ∃ d, ¬C.lt h d ∧ C.E t d ∧ Cd k d) ∨ (C.E t k ∧ C.lt b k)))
    dfn
  have pz : ∀ i, ¬z i = C.p := fun i e => C.p_le β (e ▸ lo i)
  have off0 : ∀ {k}, ¬C.lt β k → ¬k = z 0 := fun l e => l (e ▸ lo 0)
  have low : ∀ {k}, ¬C.lt β k → ¬C.lt b k := fun l k => l (C.trans lb k)
  -- membership below `β`
  have mem : ∀ {t T k d}, Ro t T → ¬C.lt h d → ¬C.lt β k → Cd k d → (C.E T k ↔ C.E t d) := by
    intro t T k d r hd hk c
    refine (r k (off0 hk)).trans ⟨fun e => ?_, fun e => .inr (.inl ⟨hk, d, hd, e, c⟩)⟩
    rcases e with e | ⟨_, d', _, e, c'⟩ | e
    · exact absurd e c.1.1.2
    · exact cinj c c' ▸ e
    · exact absurd e.2 (low hk)
  obtain ⟨g, bound⟩ := S.bounded (h := β) hΨ hz inj (by
      rintro T T' e ⟨t, f, r⟩
      exact ⟨t, f, fun k n => (e k n).symm.trans (r k n)⟩) (by
      rintro T ⟨t, _, r⟩ i i0 e
      rcases (r _ fun k => i0 (inj _ _ k)).1 e with e | e | e
      · exact pz i e
      · exact e.1 (lo i)
      · exact C.irrefl _ (C.trans e.2 (hi i))) (by
      rintro i i3 T T' hT hT' ⟨t, f, r⟩ ⟨t', f', r'⟩ ne
      have two : ∀ {t T}, Ro t T → C.toSquares.κ T = 2 := fun r => Squares.κ_two.2 ((r _ fun e => pz 0 e.symm).2 (.inl rfl))
      constructor
      · obtain ⟨d, hd, nd⟩ := apart t t' f f' fun e => ne fun k n => (r k n).trans <| by
          refine Iff.trans (or_congr_right (or_congr (and_congr_right fun _ => exists_congr fun d =>
            and_congr_right fun ld => and_congr_left fun _ => ?_) (and_congr_left fun l => e k ?_)))
            (r' k n).symm
          · exact e d fun q => ld (q ▸ la)
          · exact fun e => aβ (e ▸ C.trans lb l)
        obtain ⟨k, hk, c⟩ := cβ d hd
        have kk : C.toSquares.κ k = 1 := by
          have h0 : C.toSquares.κ k ≠ 0 := fun e => c.1.1.2 (Squares.κ_zero.1 e)
          have h2 : C.toSquares.κ k ≠ 2 := fun e => c.1.1.1 (Squares.κ_two.1 e)
          have := Squares.κ_lt (S := C.toSquares) k; omega
        have hβ : C.toSquares.B (fun _ z => ¬C.lt β z) := Squares.avail_iff.1 (Def.avail (C := M.toChain)
          (R := fun _ z => ¬C.lt β z) (by dfn))
        have find : ∀ {T T'}, C.D (i+1) T → C.D (i+1) T' → C.toSquares.κ T = 2 → C.toSquares.κ T' = 2 →
            C.E T k → ¬C.E T' k → ∃ k, C.D (i+3) k ∧ ¬C.lt β k ∧ C.E T k ∧ ¬C.E T' k := by
          intro T T' hT hT' k2 k2' e n
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
          obtain ⟨m, hm, _, ⟨e, l⟩, n⟩ := Squares.fast (Squares.B.E.and hβ) Squares.B.E.not
            (by omega : 2 ≤ j) hT hT' k2 k2' ⟨k, kk, ⟨e, hk⟩, n⟩
          exact ⟨m, hm, l, e, n⟩
        have m1 := mem r hd hk c
        have m2 := mem r' hd hk c
        by_cases e : C.E t d
        · obtain ⟨m, hm, l, e1, e2⟩ := find hT hT' (two r) (two r') (m1.2 e) fun x => nd
            ⟨fun _ => m2.1 x, fun _ => e⟩
          exact ⟨m, S.mono (by omega) hm, l, fun x => e2 (x.1 e1)⟩
        · obtain ⟨m, hm, l, e1, e2⟩ := find hT' hT (two r') (two r) (m2.2 (Classical.byContradiction
            fun x => nd ⟨fun y => absurd y e, fun y => absurd y x⟩)) fun x => e (m1.1 x)
          exact ⟨m, S.mono (by omega) hm, l, fun x => e2 (x.2 e1)⟩
      · have up : ∀ {t t' T T'}, Ro t T → Ro t' T' → (∀ k, ¬C.lt h k → C.E t k → C.E t' k) →
            ∀ k, ¬C.lt β k → C.E T k → C.E T' k := by
          intro t t' T T' r r' o k hk e
          rcases (r k (off0 hk)).1 e with e | ⟨_, d, ld, e, c⟩ | e
          · exact (r' k (off0 hk)).2 (.inl e)
          · exact (r' k (off0 hk)).2 (.inr (.inl ⟨hk, d, ld, o d ld e, c⟩))
          · exact absurd e.2 (low hk)
        exact (nested t t' f f').imp (up r r') (up r' r))
  obtain ⟨m, m1, m2⟩ := SetChain.exists_ub (C := M) g b
  refine ⟨m, fun t f k e l => ?_⟩
  have at' : Any t := trivial
  have ap : Any C.p := trivial
  have ab : Any b := trivial
  have aβ' : Any β := trivial
  have ah : Any h := trivial
  obtain ⟨n, n1, n2⟩ := SetChain.exists_ub (C := M) t β
  obtain ⟨T, _, r⟩ := SetChain.late_row (C := M) (A := fun k => k = C.p ∨
    (¬C.lt β k ∧ ∃ d, ¬C.lt h d ∧ C.E t d ∧ Cd k d) ∨ (C.E t k ∧ C.lt b k)) (b := n) (by dfn) (by
    rintro k (e | e | e)
    · exact e ▸ C.p_le n
    · exact le_trans (C := M.toChain) e.1 n2
    · exact le_trans (C := M.toChain) (lt_le (C := M.toChain) (C.E_lt e.1)) n1) t
  exact bound T ⟨t, f, fun k _ => r k⟩ k ((r k).2 (.inr (.inr ⟨e, lt_of_le_lt (C := M.toChain) m2 l⟩)))
    (lt_of_le_lt (C := M.toChain) m1 l)

/-- The rule with one motion gives the two principles. -/
noncomputable def toSetChain (C : MotionChain U s) : SetChain U s where
  toChain := C.toSquares.chain
  Row := C.E
  avail_Row := avail_E (C := C.toSquares.chain)
  Row_lt := C.E_lt
  limit := C.limit
  late := C.sixes.late
  bounded := by
    intro Φ hΦ z hz inj h hh lo inv av d
    by_cases hs : 1 ≤ s
    · exact C.strong hs hΦ (hz 0) hh (lo 0) d.nested d.apart
    · exact (C.sixes.base C.limit).bounded hΦ hz inj hh lo inv av
        ⟨d.nested, d.apart, .inr (d.wit.resolve_left hs)⟩

end MotionChain
end Samples
