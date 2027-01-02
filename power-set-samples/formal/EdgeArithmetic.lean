import Projection
import ArithmeticStrength

/-! The diameter-edge rule inside a model of Peano arithmetic, and the lower
bounds on the arithmetic of its schemes. The simplex of a list has squared
distances `1` and `1 - 1/(2N)`, for `N` the number of labels. Its Gram matrix is
`gram`, up to a common factor. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples

variable {N : Type u} [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N]

namespace IList
variable {d : ℕ} (C : IList N d)

/-- The labels of the face maximizing `A(x, b) - l * x` on sample `j`. A positive
rational tilt becomes integral after `A` is multiplied by its denominator. -/
def LFace (j : ℕ) (A : N → N → N) (b l x : N) : Prop :=
  C.D j x ∧ ∀ z, C.D j z → A z b + l * x ≤ A x b + l * z

/-- **The diameter-edge rule in `N`.** Dimension is tested on the part of the face
in sample `i+r`, and `K i b` lists the vertices spanning the target. If the
projection keeps the dimension, the face is the set of earlier ends of diameter
edges at some `v` of the middle sample, and one of them is in that sample. -/
def EdgeTests (r : ℕ) (K : ℕ → N → N → Prop) : Prop :=
  ∀ {i A b} (l : N), i + 2 ≤ d → C.D i b → C.Tab (i+2) A →
    Preserved (2 * C.n d + 1) C.gram (K i b) (fun x => C.D (i+r) x ∧ C.LFace (i+2) A b l x) →
    ∃ v y, (C.D (i+1) v ∧ C.D (i+1) y) ∧ C.E v y ∧ ∀ x, C.D (i+2) x → (C.E v x ↔ C.LFace (i+2) A b l x)

/-- The labels through `b` in the sample `m` stages after the tested part. -/
def sampled (r m : ℕ) (i : ℕ) (b k : N) : Prop := C.D (i+r+m) k ∧ k ≤ b

/-- **One test on three samples**, with the projection to the span of all labels
through `b`, as in the paper. -/
def EdgePasses : Prop := C.EdgeTests 2 fun _ b k => 1 ≤ k ∧ k ≤ b

variable {C}

theorem EdgeTests.mono {r} {K K' : ℕ → N → N → Prop} (h : C.EdgeTests r K') (l : ∀ i b k, K i b k → K' i b k) :
    C.EdgeTests r K := fun t hi hb hA p => h t hi hb hA (p.mono (l _ _))

theorem lface_zero {j A b x} : C.LFace j A b 0 x ↔ C.Face j A b x := by
  simp only [LFace, Face, zero_mul, add_zero]

theorem gram_diag (x : N) : C.gram x x = 4 * C.n d := ite_eq_left rfl
theorem gram_symm (x y : N) : C.gram x y = C.gram y x := by
  unfold gram; simp only [eq_comm (a := x), or_comm (a := C.E y x)]
theorem gram_off {x y : N} (h : x ≠ y) : C.gram x y = 0 ∨ C.gram x y = 1 := by
  unfold gram ibit; rw [ite_eq_right h]; split <;> simp
/-- Products with an earlier vertex. -/
theorem gram_lt {k t : N} (h : k < t) : C.gram k t = if C.E t k then 0 else 1 := by
  have n : ¬C.E k t := fun e => lt_asymm h (C.E_lt e).2
  unfold gram ibit; rw [ite_eq_right h.ne]
  by_cases e : C.E t k <;> simp [e, n]

section
variable [Peano N] {r : ℕ} {K : ℕ → N → N → Prop}

theorem two_le {i} (hi : i + 2 ≤ d) : 2 ≤ C.n d := by
  have a : 1 ≤ C.n 0 := Peano.one_le.2 C.pos.ne'
  have b : C.n 0 + 1 ≤ C.n 1 := Peano.succ_le (C.grow (by omega))
  calc (2 : N) = 1 + 1 := one_add_one_eq_two.symm
    _ ≤ C.n 0 + 1 := add_le_add_left a 1
    _ ≤ C.n 1 := b
    _ ≤ _ := n_mono (by omega) le_rfl

/-- A small tilt selects the first maximizer, and faces within the anchor are
fixed by the projection. -/
theorem EdgeTests.good (h : C.EdgeTests r K) (hK : ∀ i b k, C.D (i+r) k → k ≤ b → K i b k) : C.Good where
  first {i A a} hi ha hA := by
    have ha2 := D_mono (D_mono ha)
    obtain ⟨m, hm, l⟩ := Peano.least (def_face hA ha2) (exists_face hA ha2)
    obtain ⟨B, hB, e⟩ := face_eq hA ha2
    rw [e] at hm l ⊢
    let c := 2 * C.n d + 1
    have sm : ∀ {z}, C.D (i+2) z → z < c := fun hz => Peano.lt_succ.2 (D_le hz)
    -- a smaller entry loses more than the tilt can give back
    have gap : ∀ {z x : N} (w : N), C.D (i+2) x → B z a < B x a → c * B z a + x < c * B x a + w := fun {z x} w hx q => by
      calc c * B z a + x < c * B z a + c := add_lt_add_right (sm hx) _
        _ = c * (B z a + 1) := by ring
        _ ≤ c * B x a := mul_le_mul_right (Peano.succ_le q) _
        _ ≤ _ := le_self_add
    have only : ∀ x, C.LFace (i+2) (fun x y => c * B x y) a 1 x ↔ x = m := by
      intro x
      simp only [LFace, one_mul]
      constructor
      · rintro ⟨hx, k⟩
        have k := k m hm.1
        rcases (hm.2 x hx).lt_or_eq with q | q
        · exact absurd k (not_le.2 (gap x hm.1 q))
        · rw [q] at k
          exact le_antisymm (le_of_add_le_add_left k) (l x ⟨hx, fun z hz => q ▸ hm.2 z hz⟩)
      · rintro rfl
        refine ⟨hm.1, fun z hz => ?_⟩
        rcases (hm.2 z hz).lt_or_eq with q | q
        · exact (gap z hm.1 q).le
        · rw [q]; exact add_le_add_right (l z ⟨hz, fun w hw => q ▸ hm.2 w hw⟩) _
    obtain ⟨v, y, ⟨_, hy⟩, ey, f⟩ := h 1 hi ha (hB.mul c) (Preserved.point (sm hm.1) fun t ht => (only t).1 ht.2)
    have := (only y).1 ((f y (D_mono hy)).1 ey)
    exact ⟨m, this ▸ hy, hm, l⟩
  row {i A a} hi ha hA low := by
    have ha2 := D_mono (D_mono ha)
    have dF := def_face hA ha2
    obtain ⟨B, hB, e⟩ := face_eq hA ha2
    rw [e] at low dF ⊢
    have dD := def_D (C := C) (i+r)
    obtain ⟨v, _, ⟨hv, _⟩, _, f⟩ := h 0 hi ha hB <| by
      simp only [lface_zero]
      exact .within (two_le hi) rfl gram_diag gram_symm (fun _ _ => gram_off) (by show Dfn _; ar)
        (fun t ht => Peano.lt_succ.2 (D_le ht.1)) fun t ht => hK _ _ _ ht.1 (low t ht.2)
    exact ⟨v, hv, fun x hx => (f x hx).trans lface_zero⟩

/-- **Nested rows keep the dimension**, so the face has a bound in the middle
sample. -/
theorem EdgeTests.cert {s : ℕ} (h : C.EdgeTests r K) (hK : ∀ i b k, C.D (i+r+1+s) k → k ≤ b → K i b k)
    (g : C.Good) : (stage g).EdgeCert r s := by
  intro i A b hi hb hA _ ⟨hYb, h0, lb, nest⟩
  have hb2 := D_mono (D_mono hb)
  have dF := def_face hA.2 hb2
  obtain ⟨B, hB, e⟩ := face_eq hA.2 hb2
  change ∀ t, C.D (i+r) t ∧ C.incidence.Face (i+2) A b t → C.E t b at hYb
  change ∀ t t', C.D (i+r) t ∧ C.incidence.Face (i+2) A b t → C.D (i+r) t' ∧ C.incidence.Face (i+2) A b t' → t ≠ t' →
    (∃ k, C.D (i+r+1+s) k ∧ ¬h0 < k ∧ ¬(C.E t k ↔ C.E t' k)) ∧ ((∀ k, C.D (i+r+1+s) k → ¬h0 < k → C.E t k → C.E t' k) ∨
      ∀ k, C.D (i+r+1+s) k → ¬h0 < k → C.E t' k → C.E t k) at nest
  change ∃ g, C.D (i+1) g ∧ ∀ x, C.incidence.Face (i+2) A b x → x < g
  rw [e] at hYb nest dF ⊢
  have lb : h0 < b := lb
  have dD := def_D (C := C) (i+r)
  have dD' := def_D (C := C) (i+r+1+s)
  have hbK : C.D (i+r+1+s) b := by
    have : ∀ j, C.D (i+j) b := fun j => by
      induction j with
      | zero => exact hb
      | succ j ih => exact D_mono ih
    have := this (r+1+s); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  have p := Preserved.nested (b := 2 * C.n d + 1) (M := C.gram) (K := fun k => C.D (i+r+1+s) k ∧ k ≤ b)
    (Y := fun t => C.D (i+r) t ∧ C.Face (i+2) B b t) (a := b) C.def_E (by show Dfn _; ar) (by show Dfn _; ar)
    (fun t ht => Peano.lt_succ.2 (D_le ht.1)) ⟨hbK, le_rfl⟩ (fun k t ht l => gram_lt (l.trans_lt (C.E_lt (hYb t ht)).2))
    ⟨hYb, h0, lb, fun t t' ht ht' n => by
      obtain ⟨⟨k, hk, lk, q⟩, o⟩ := nest t t' ht ht' n
      exact ⟨⟨k, ⟨hk, (not_lt.1 lk).trans lb.le⟩, lk, q⟩, o.imp (fun o k hk => o k hk.1) fun o k hk => o k hk.1⟩⟩
  obtain ⟨v, _, ⟨hv, _⟩, _, f⟩ := h 0 hi hb hB (by
    simp only [lface_zero]; exact p.mono fun k hk => hK _ _ _ hk.1 hk.2)
  exact ⟨v, hv, fun x hx => (C.E_lt ((f x hx.1).2 (lface_zero.2 hx))).2⟩
end
end IList

variable [Peano N]

/-- Chains for the lists of the diameter-edge rule. -/
noncomputable def ILists0.edgeChains (L : ILists0 N) {r s : ℕ} (hr : 1 ≤ r) {K : ∀ {d}, IList N d → ℕ → N → N → Prop}
    (hK : ∀ {d} (C : IList N d) i b k, C.sampled r (1+s) i b k → K C i b k)
    (p : ∀ k, (L.C k).EdgeTests r (K (L.C k))) : L.Chains s :=
  have up : ∀ {d} {C : IList N d} {i x} j, C.D i x → C.D (i+j) x := fun {d C i x} j h => by
    induction j with
    | zero => exact h
    | succ j ih => exact IList.D_mono ih
  have good : ∀ {d} {C : IList N d}, C.EdgeTests r (K C) → C.Good := fun {d C} p =>
    p.good fun i b k hk l => hK C i b k ⟨up _ hk, l⟩
  L.stageChains (fun k => good (p k)) fun F =>
    ((Stages.edgeChain _ F (r := r) (s := s) fun k => IList.EdgeTests.cert (p k)
      (fun i b x hx l => hK _ i b x ⟨by rw [← Nat.add_assoc]; exact hx, l⟩) (good (p k))).toSetChain hr).toSetRows

/-- Truth of a sentence in the universe given by diameter edges. -/
theorem SelectionOf.edge_universe {r s : ℕ} (hr : 1 ≤ r) {K : ∀ {d}, IList N d → ℕ → N → N → Prop}
    (hK : ∀ {d} (C : IList N d) i b k, C.sampled r (1+s) i b k → K C i b k)
    (h : SelectionOf N fun C => C.EdgeTests r (K C)) (σ : ArFml Empty 0) :
    ∃ (U : Type u) (K : SetChain U s), σ.Omega K.Mem ↔ σ.True N :=
  SelectionOf.universe h (fun L p => L.edgeChains hr hK p) σ

/-- **The lower bound for diameter edges.** If the target reaches two samples past
the tested part, models of the scheme satisfy the arithmetic theorems of ZFC. -/
theorem edge_zfc_arithmetic {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) (h : SelectionOf N fun C => C.EdgeTests r (C.sampled r m))
    {σ : ArFml Empty 0} (hσ : ZFCProves.{u} σ) : σ.True N := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  obtain ⟨_, K, e⟩ := h.edge_universe (s := s) hr (fun _ _ _ _ h => h) σ
  exact e.1 (hσ _ _ (K.zfc (by omega)))

/-- If the target reaches one sample past the tested part, this holds for ZFC
without Power Set. -/
theorem edge_zfcMinus_arithmetic {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (h : SelectionOf N fun C => C.EdgeTests r (C.sampled r m))
    {σ : ArFml Empty 0} (hσ : ZFCminusProves.{u} σ) : σ.True N := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨_, K, e⟩ := h.edge_universe (s := s) hr (fun _ _ _ _ h => h) σ
  exact e.1 (hσ _ _ K.zfcMinus)

/-- **The lower bound for one test on three samples**, with the full target. -/
theorem edgePasses_zfc_arithmetic (h : SelectionOf N fun C => C.EdgePasses) {σ : ArFml Empty 0} (hσ : ZFCProves.{u} σ) :
    σ.True N := by
  obtain ⟨_, K, e⟩ := h.edge_universe (s := 1) (by omega) (K := fun _ _ b k => 1 ≤ k ∧ k ≤ b)
    (fun C i b k h => ⟨IList.D_pos h.1, h.2⟩) σ
  exact e.1 (hσ _ _ (K.zfc le_rfl))

end Samples
