import Samples
import ArithmeticStrength

/-! **The natural numbers of every model of ZF satisfy both schemes**, for every
delay. So the arithmetic consequences of the schemes over Peano arithmetic are
exactly the arithmetic theorems of ZF, and of ZFC, in terms of models. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

namespace Uni
variable {M : Type u} [Uni M]

theorem unb_true (β : Od M) : ∃ x, β < x ∧ (fun _ : M => True) x.1 := let ⟨x, l, _⟩ := exists_gt β; ⟨x, l, trivial⟩

/-- With Power Set the next sample can have any large enough size, and two late
members of each unbounded class agree on all earlier labels. -/
theorem St.next_pow [Power M] {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) {E : M → M → Prop} (hE : C2 E) {R : ℕ}
    (late : ∀ (Θ : Set (T R)) (a c : Od M), (∀ x : Od M, tyO E R x a ∈ Θ → x ≤ c) →
      ∃ t : Od M, c < t ∧ ∀ x : Od M, E t.1 x.1 ↔ tyO E R x a ∈ Θ) (s : St W) :
    ∃ b, ∀ n, b < n → ∃ s' : St W, s'.n = n ∧ s.n < n ∧ (∀ x, x ε s.D → x ε s'.D) ∧
      (∀ P, Base (fun x y : Od M => E x.1 y.1) R P (In s.D) (In s'.D)) ∧
      ∀ K, Twin (fun x y : Od M => E x.1 y.1) R (In s.D) (In s'.D) K := by
  have WD : W.1 ε s.D := (s.mem _).2 (.inr s.om)
  obtain ⟨c, hc, top⟩ := s.fo.max ⟨_, WD⟩
  obtain ⟨K, sK⟩ := axm.exists_succ c.1
  obtain ⟨p, hp⟩ := Power.pow K
  obtain ⟨Q1, f1, z1, h1⟩ := ordinary (R := R) hE s.sz s.sz
  obtain ⟨Q2, f2, z2, l2, h2⟩ := rows hE late s.fo s.sz c
  obtain ⟨Q3, f3, z3, l3, h3⟩ := pairs (R := R) hE (Y := fun _ => True) (.const _) (K := K) (p := p) (fun t => by
      obtain ⟨y, hy⟩ := sep (P := fun k => E t.1 k) (by show Cl _; cl) K
      exact ⟨y, (hp y).2 fun k hk => ((hy k).1 hk).1, hy⟩) s.sz c fun Θ a _ h β o =>
        let ⟨x, a, b, k⟩ := h β o; ⟨x, a, b, k, trivial⟩
  obtain ⟨V, hV⟩ := ex_un2 Q1 Q2
  obtain ⟨Q, hQ⟩ := ex_un2 V Q3
  have fQ := (f1.un f2 hV).un f3 hQ
  obtain ⟨q, zQ⟩ : ∃ q : Om M, Sz Q q.1 := ⟨_, Sz.un (Sz.un z1 z2 hV) z3 hQ⟩
  obtain ⟨b, hb⟩ := fQ.1.bound
  refine ⟨max s.n (max b (s.n + s.n + q)), fun n hn => ?_⟩
  have ln := (le_max_left _ _).trans_lt hn
  have hn := (le_max_right _ _).trans_lt hn
  obtain ⟨s', rfl, sub, ans, _⟩ := s.next hW fQ zQ (Y := fun _ => True) (.const _) unb_true (le_refl W) ln
    ((le_max_right _ _).trans hn.le) fun k hk => (hb k hk).trans ((le_max_left _ _).trans_lt hn)
  have a1 : ∀ x, x ε Q1 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inl ((hV x).2 (.inl hx))))
  have a2 : ∀ x, x ε Q2 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inl ((hV x).2 (.inr hx))))
  have a3 : ∀ x, x ε Q3 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inr hx))
  have B := base_of hE ⟨_, WD⟩ top (fun t ht z hz => a1 z ((h1 z).2 ⟨t, ht, hz⟩)) (fun x hx => ⟨a2 x hx, l2 x hx, f2.2 x hx⟩) h2
  have Tw := twin_of top (fun x hx => ⟨a3 x hx, (l3 x hx).1, f3.2 x hx⟩) h3
  refine ⟨s', rfl, ln, sub, fun P => ⟨fun x y hx hy _ => B.wit x y hx hy (.inl hx), B.first, B.row⟩, fun K' a c' ha hc' Θ hb => ?_⟩
  obtain ⟨u, v, i1, i2, i3, i4, i5⟩ := Tw a c' ha hc' Θ hb
  exact ⟨u, v, i1, i2, i3, i4, fun k _ l => i5 k ((sK _).2 (le_def.1 (l.trans (top _ hc')))) l⟩
end Uni

open Uni
universe u

/-- At the natural numbers of every model of ZF all large enough sizes are the
sizes of a list numbering samples of its ordinals, for every delay. -/
theorem eventual_shadow (M : Type u) [Uni M] [Power M] (m : ℕ) :
    EventualOf (Om M) fun C => Nonempty (Shadow C m (Od M)) := by
  intro d x hx
  obtain ⟨W, hW⟩ := exists_om M
  obtain ⟨E, hE, low, late⟩ := exists_rows M d
  let Tw (j : ℕ) (s : ℕ → St W) := ∀ i < j, ∀ K, Twin (fun x y : Od M => E x.1 y.1) d (In (s i).D) (In (s (i+1)).D) K
  have key : ∀ k ≤ d, ∀ (n : ℕ → Om M) (s : ℕ → St W), 0 < (s 0).n → Ch E d (d-k) s → Tw (d-k) s → (∀ i ≤ d-k, (s i).n = n i) →
      Eventually (Om M) (fun C => Nonempty (Shadow C m (Od M))) d k n := by
    intro k
    induction k with
    | zero =>
      intro _ n s p h t e
      obtain ⟨C, c, k⟩ := exists_ilist hW hE low p h (m := m) fun i hi => t i (by omega) _
      exact ⟨C, c, fun i hi => (k i).trans (e i hi)⟩
    | succ k ih =>
      intro hk n s p h t e
      obtain ⟨b, hb⟩ := (s (d-(k+1))).next_pow hW hE late
      refine ⟨b, fun y hy => ?_⟩
      obtain ⟨s', hn, l, sub, g, g'⟩ := hb y hy
      have j : d - k = d - (k+1) + 1 := by omega
      have old : ∀ i ≤ d-(k+1), Function.update s (d-k) s' i = s i := fun i hi => Function.update_of_ne (by omega) _ _
      have new : Function.update s (d-k) s' (d-(k+1)+1) = s' := by rw [← j]; exact Function.update_self _ _ _
      have cs : ∀ i < d-k, i < d-(k+1) ∨ i = d-(k+1) := fun i hi => by omega
      refine ih (by omega) _ (Function.update s (d-k) s') (by rw [old 0 (Nat.zero_le _)]; exact p)
        ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ (fun i hi K => ?_) fun i hi => ?_
      · rcases cs i hi with hi | rfl
        · rw [old i hi.le, old (i+1) hi]; exact h.lt i hi
        · rw [old _ le_rfl, new, hn]; exact l
      · rcases cs i hi with hi | rfl
        · rw [old i hi.le, old (i+1) hi]; exact h.sub i hi
        · rw [old _ le_rfl, new]; exact sub
      · rcases cs i hi with hi | rfl
        · rw [old i hi.le, old (i+1) hi, old (i-1) (by omega)]; exact h.base i hi
        · rw [old _ le_rfl, new]; exact g _
      · rcases cs i hi with hi | rfl
        · rw [old i hi.le, old (i+1) hi]; exact t i hi K
        · rw [old _ le_rfl, new]; exact g' K
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (by omega : i < d-(k+1)+1+1) with hi | rfl
        · rw [old i (by omega), Function.update_of_ne (by omega)]; exact e i (by omega)
        · rw [new, ← j, Function.update_self]; exact hn
  obtain ⟨s, e⟩ := St.start hW x hx
  exact key d le_rfl _ (fun _ => s) (by rw [e]; exact hx) ⟨fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩
    (fun i hi => by omega) fun _ _ => e

/-- **The eventual scheme holds at the natural numbers of every model of ZF**,
for every delay. -/
theorem eventual_omega (M : Type u) [Uni M] [Power M] (m : ℕ) : Eventual (Om M) m :=
  (eventual_shadow M m).mono fun _ ⟨s⟩ => s.passes

/-- **The selection scheme holds at the natural numbers of every model of ZF.** -/
theorem selection_omega (M : Type u) [Uni M] [Power M] (m : ℕ) : Selection (Om M) m := (eventual_omega M m).selection

/-- `σ` holds in every model of Peano arithmetic satisfying the selection scheme
with delay `s`. By completeness these are the consequences of the scheme. -/
def SelectionProves (s : ℕ) (σ : ArFml Empty 0) : Prop :=
  ∀ (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N],
    Selection N s → σ.True N
/-- The same for the eventual scheme. -/
def EventualProves (s : ℕ) (σ : ArFml Empty 0) : Prop :=
  ∀ (N : Type u) [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N] [Peano N],
    Eventual N s → σ.True N

/-- Every consequence of the scheme is a theorem of ZF, for every delay. -/
theorem SelectionProves.zf {s : ℕ} {σ : ArFml Empty 0} (h : SelectionProves.{u} s σ) : ZFProves.{u} σ := fun M mem ax =>
  letI : Uni M := ⟨mem, ax.toZFminus⟩
  haveI : Power M := ⟨ax.powerSet⟩
  (Om.omega_iff (M := M) σ).2 (h (Om M) (selection_omega M s))
theorem EventualProves.zf {s : ℕ} {σ : ArFml Empty 0} (h : EventualProves.{u} s σ) : ZFProves.{u} σ := fun M mem ax =>
  letI : Uni M := ⟨mem, ax.toZFminus⟩
  haveI : Power M := ⟨ax.powerSet⟩
  (Om.omega_iff (M := M) σ).2 (h (Om M) (eventual_omega M s))

/-- **The scheme and ZFC have the same arithmetic consequences**, as soon as
clause (b) sees one sample more. -/
theorem selection_iff_zfc {s : ℕ} (hs : 1 ≤ s) (σ : ArFml Empty 0) : SelectionProves.{u} s σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax => h.zf M mem ax.toZF, fun h _ _ _ _ _ _ k => zfc_arithmetic hs k h⟩

/-- The same for the eventual scheme. -/
theorem eventual_iff_zfc {s : ℕ} (hs : 1 ≤ s) (σ : ArFml Empty 0) : EventualProves.{u} s σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax => h.zf M mem ax.toZF, fun h _ _ _ _ _ _ k => zfc_arithmetic_eventual hs k h⟩

/-- **ZF and ZFC have the same arithmetic theorems.** The usual proof uses the
constructible universe. This one goes through the scheme. -/
theorem zf_iff_zfc (σ : ArFml Empty 0) : ZFProves.{u} σ ↔ ZFCProves.{u} σ :=
  ⟨fun h M mem ax => h M mem ax.toZF, fun h => SelectionProves.zf ((selection_iff_zfc le_rfl σ).2 h)⟩

end Samples
