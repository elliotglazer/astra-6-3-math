import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Univ
import Mathlib.SetTheory.Ordinal.Family
import Model
import Axioms

/-! The small ordinals give a model of every clause. This file uses Mathlib. -/

open Set hiding univ
open Cardinal

namespace Samples.Ordinals

/-- The bounded sets of small ordinals. -/
abbrev Bdd : Type 1 := {A : Set Ordinal.{0} // BddAbove A}

theorem mk_small_le {α : Type 1} [Small.{0} α] : #α ≤ Cardinal.univ.{0, 1} := by
  have h := lift_lt_univ #(Shrink.{0} α)
  have e : #α = lift.{1} #(Shrink.{0} α) := by
    have := Cardinal.mk_congr_lift (equivShrink.{0} α)
    simp
  rw [e]; exact h.le

theorem mk_bdd : #Bdd ≤ Cardinal.univ.{0, 1} := by
  let f : Bdd → Σ o : Ordinal.{0}, Set (Iic o) := fun A => ⟨A.2.some, {x | x.1 ∈ A.1}⟩
  have hf : Function.Injective f := by
    have back : ∀ A : Bdd, A.1 = {x | ∃ h : x ≤ (f A).1, (⟨x, h⟩ : Iic (f A).1) ∈ (f A).2} := by
      intro A; ext x
      exact ⟨fun h => ⟨A.2.some_mem h, h⟩, fun ⟨_, h⟩ => h⟩
    intro A B e
    apply Subtype.ext
    rw [back A, back B, e]
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  rw [mk_ordinal]
  have : (⨆ o : Ordinal.{0}, #(Set (Iic o))) ≤ Cardinal.univ.{0, 1} := ciSup_le' fun _ => mk_small_le
  exact (mul_le_mul_right this _).trans (mul_eq_self aleph0_lt_univ.le).le

/-- Each bounded set receives an unbounded class of indices. -/
theorem exists_index : Nonempty (Bdd × Ordinal.{0} ↪ Ordinal.{0}) := by
  rw [← Cardinal.le_def, mk_ordinal, mk_prod, lift_id, lift_id, mk_ordinal]
  exact (mul_le_mul_left mk_bdd _).trans (mul_eq_self aleph0_lt_univ.le).le

noncomputable def index : Bdd × Ordinal.{0} ↪ Ordinal.{0} := exists_index.some

theorem unbounded_of_not_small {X : Set Ordinal.{0}} (h : ¬Small.{0} X) (b : Ordinal.{0}) :
    ∃ x ∈ X, b < x := by
  by_contra n
  push Not at n
  exact h (Ordinal.bddAbove_iff_small.1 ⟨b, n⟩)

noncomputable def long : Long Ordinal.{0} where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  tri := lt_trichotomy
  least A h := by
    obtain ⟨m, hm, l⟩ := Ordinal.lt_wf.has_min {x | A x} h
    exact ⟨m, hm, l⟩
  E t x := x < t ∧ ∃ A ξ, index (A, ξ) = t ∧ x ∈ A.1
  E_lt h := h.1
  late A b hb h := by
    let B : Bdd := ⟨{x | A x}, b, fun x hx => not_lt.1 (hb x hx)⟩
    have ns : ¬Small.{0} (range fun ξ => index (B, ξ)) := by
      intro k
      have inj : Function.Injective fun ξ => index (B, ξ) := fun x y e =>
        (Prod.ext_iff.1 (index.injective e)).2
      exact not_small_ordinal.{0} ((small_congr (Equiv.ofInjective _ inj)).2 k)
    obtain ⟨_, ⟨ξ, rfl⟩, l⟩ := unbounded_of_not_small ns (max h b)
    refine ⟨_, (le_max_left _ _).trans_lt l, fun x => ⟨?_, fun hx => ⟨?_, B, ξ, rfl, hx⟩⟩⟩
    · rintro ⟨_, A', ξ', e, hx⟩
      have := (Prod.ext_iff.1 (index.injective e)).1
      simp only at this
      subst this; exact hx
    · exact (not_lt.1 (hb x hx)).trans_lt ((le_max_right _ _).trans_lt l)
  twins X hX c := by
    by_contra n
    push Not at n
    let E (t x : Ordinal.{0}) : Prop := x < t ∧ ∃ A ξ, index (A, ξ) = t ∧ x ∈ A.1
    let f : {x | X x} → Set (Iic c) := fun u => {k | E u.1 k.1}
    have inj : Function.Injective f := by
      intro u v e
      by_contra ne
      obtain ⟨k, hk, d⟩ := n u.1 v.1 u.2 v.2 fun h => ne (Subtype.ext h)
      have := Set.ext_iff.1 e ⟨k, hk⟩
      simp only [f, E, mem_ofPred_eq] at this
      change (E u.1 k ↔ E v.1 k) at this
      exact by_contra fun _ => by grind
    have := small_of_injective.{0} inj
    obtain ⟨b, hb⟩ := Ordinal.bddAbove_iff_small.2 this
    obtain ⟨x, hx, l⟩ := hX b
    exact absurd (hb hx) (not_le.2 l)
  small c f := by
    have : Small.{0} (range fun p : Code × Iic c × Iic c => f p.1 p.2.1 p.2.2) := inferInstance
    obtain ⟨b, hb⟩ := Ordinal.bddAbove_iff_small.2 this
    exact ⟨b, fun T x y hx hy => not_lt.2 (hb ⟨(T, ⟨x, not_lt.1 hx⟩, ⟨y, not_lt.1 hy⟩), rfl⟩)⟩
  w := Ordinal.omega0
  z := 0
  z_lt := Ordinal.omega0_pos
  limit x hx := ⟨Order.succ x, Order.lt_succ x, Ordinal.isSuccLimit_omega0.succ_lt hx⟩

/-- The clauses hold for some chain, for every `s`. -/
theorem exists_chain (s : Nat) : ∃ U : Type 1, Nonempty (ClauseChain U s) :=
  ⟨_, ⟨long.chain s⟩⟩

end Samples.Ordinals
