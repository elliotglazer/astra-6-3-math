import PeanoPunctures.Spectrum
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Counting refinements and thinning finite lists of records

A record need not be constant on an orbit. Number only the orbits meeting
each fiber. No measurability of these numbers or of chosen representatives
is used. The perfect-set step assumes a homogeneous perfect subset property
for each coordinate separately.
-/

open Cardinal Set Function

namespace PeanoPunctures

variable {A B : Type} {n : ℕ}

/-- Each coarse record meets only countably many fine classes. -/
def CountableRefinement (r : Setoid A) (u : A → B) : Prop :=
  ∀ y, (Quotient.mk r '' (u ⁻¹' {y})).Countable

theorem CountableRefinement.bound {r : Setoid A} {u : A → Fin n → B}
    (h : CountableRefinement r u) (hb : #B ≤ ℵ₁) : #(Quotient r) ≤ ℵ₁ := by
  choose num hnum using fun y ↦ countable_iff_exists_injOn.mp (h y)
  let code (q : Quotient r) := (u q.out, num (u q.out) q)
  have inj : Injective code := by
    intro q t he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    rw [← he₁] at he₂
    exact hnum _ ⟨q.out, rfl, q.out_eq⟩ ⟨t.out, he₁.symm, t.out_eq⟩ he₂
  refine (mk_le_of_injective inj).trans ?_
  have le : #(Fin n → B) ≤ ℵ₁ := by
    rw [mk_arrow, lift_id, lift_id, mk_fin, power_natCast]
    exact (pow_le_pow_left' hb n).trans (power_nat_le aleph0_lt_aleph_one.le)
  rw [mk_prod, lift_id, lift_id, mk_nat]
  exact (mul_le_mul_left le ℵ₀).trans
    (mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero).le

variable [MetricSpace A]

/-- Every nonempty perfect set has a nonempty perfect subset on which
the record takes one value. -/
def Homogeneous (u : A → B) : Prop :=
  ∀ P : Set A, P.Nonempty → Perfect P →
    ∃ Q ⊆ P, Q.Nonempty ∧ Perfect Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, u x = u y

theorem homogeneous_finite {u : A → Fin n → B}
    (h : ∀ i, Homogeneous (fun x ↦ u x i)) : Homogeneous u := by
  intro P hP hp
  have aux (s : Finset (Fin n)) :
      ∃ Q ⊆ P, Q.Nonempty ∧ Perfect Q ∧ ∀ x ∈ Q, ∀ y ∈ Q, ∀ i ∈ s, u x i = u y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨P, Subset.rfl, hP, hp, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨Q, hq, hn, hper, he⟩ := ih
      obtain ⟨T, ht, hm, htper, hf⟩ := h i Q hn hper
      refine ⟨T, ht.trans hq, hm, htper, fun x hx y hy j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hf _ hx _ hy
      · exact he _ (ht hx) _ (ht hy) _ hj
  obtain ⟨Q, hq, hn, hper, he⟩ := aux Finset.univ
  exact ⟨Q, hq, hn, hper, fun x hx y hy ↦ funext fun i ↦ he x hx y hy i (Finset.mem_univ i)⟩

theorem CountableRefinement.thin [CompleteSpace A] {r : Setoid A} {u : A → B}
    (h : CountableRefinement r u) (hu : Homogeneous u)
    (P : Set A) (hne : P.Nonempty) (hp : Perfect P) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ r.r a b := by
  classical
  obtain ⟨Q, hq, hn, hper, he⟩ := hu P hne hp
  obtain ⟨a, ha⟩ := hn
  obtain ⟨num, hinj⟩ := countable_iff_exists_injOn.mp (h (u a))
  have mem (x : A) (hx : x ∈ Q) : Quotient.mk r x ∈ Quotient.mk r '' (u ⁻¹' {u a}) :=
    ⟨x, he x hx a ha, rfl⟩
  obtain ⟨f, hf, _, fi⟩ := hper.exists_nat_bool_injection ⟨a, ha⟩
  let g (s : Set ℕ) := f (fun i ↦ decide (i ∈ s))
  have hg (s : Set ℕ) : g s ∈ Q := hf (mem_range_self _)
  by_contra bad
  apply cantor_injective (fun s ↦ num (Quotient.mk r (g s)))
  intro s t hst
  have eq : g s = g t := by
    by_contra ne
    exact bad ⟨_, hq (hg s), _, hq (hg t), ne,
      Quotient.exact (hinj (mem _ (hg s)) (mem _ (hg t)) hst)⟩
  ext i
  simpa using congrFun (fi eq) i

end PeanoPunctures
