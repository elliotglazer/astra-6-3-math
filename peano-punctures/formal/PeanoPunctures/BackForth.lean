import Mathlib.Order.CountableDenseLinearOrder

/-!
# Countable back-and-forth with prescribed initial matches

The match at a stage may be infinite. Every finite piece of the completed
bijection occurs at a single stage extending the initial one.
-/

open Order

namespace PeanoPunctures

theorem back_forth {A B P : Type*} [Countable A] [Countable B] [Preorder P]
    (start : P) (M : P → A → B → Prop)
    (grow : ∀ {p q}, p ≤ q → ∀ {a b}, M p a b → M q a b)
    (pair : ∀ p a b x y, M p a b → M p x y → (a = x ↔ b = y))
    (forth : ∀ p a, ∃ q, p ≤ q ∧ ∃ b, M q a b)
    (back : ∀ p b, ∃ q, p ≤ q ∧ ∃ a, M q a b) :
    ∃ e : A ≃ B, (∀ a b, M start a b → e a = b) ∧
      ∀ s : Finset A, ∃ p ≥ start, ∀ a ∈ s, M p a (e a) := by
  classical
  cases nonempty_encodable A
  cases nonempty_encodable B
  let D : A ⊕ B → Cofinal P
    | .inl a => ⟨{p | ∃ b, M p a b}, fun p ↦ by
        obtain ⟨q, h, e⟩ := forth p a
        exact ⟨q, e, h⟩⟩
    | .inr b => ⟨{p | ∃ a, M p a b}, fun p ↦ by
        obtain ⟨q, h, e⟩ := back p b
        exact ⟨q, e, h⟩⟩
  let I := idealOfCofinals start D
  have total (a : A) : ∃ b, ∃ p ∈ I, M p a b := by
    obtain ⟨p, ⟨b, h⟩, hp⟩ := cofinal_meets_idealOfCofinals start D (.inl a)
    exact ⟨b, p, hp, h⟩
  choose f hf using total
  have agree (a x : A) (y : B) (q : P) (hq : q ∈ I) (h : M q x y) :
      a = x ↔ f a = y := by
    obtain ⟨p, hp, ha⟩ := hf a
    obtain ⟨r, _, hpr, hqr⟩ := I.directed _ hp _ hq
    exact pair r _ _ _ _ (grow hpr ha) (grow hqr h)
  have bij : Function.Bijective f := by
    constructor
    · intro a x h
      obtain ⟨q, hq, hx⟩ := hf x
      exact (agree a x _ q hq hx).mpr h
    · intro b
      obtain ⟨q, ⟨x, hx⟩, hq⟩ := cofinal_meets_idealOfCofinals start D (.inr b)
      exact ⟨x, (agree x x b q hq hx).mp rfl⟩
  have init : start ∈ I := mem_idealOfCofinals start D
  refine ⟨Equiv.ofBijective f bij, fun a b h ↦ (agree a a b start init h).mp rfl, ?_⟩
  intro s
  suffices ∃ p ∈ I, start ≤ p ∧ ∀ a ∈ s, M p a (f a) by
    obtain ⟨p, _, h⟩ := this
    exact ⟨p, h⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨start, init, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp, h, hs⟩ := ih
    obtain ⟨q, hq, ha⟩ := hf a
    obtain ⟨r, hr, hpr, hqr⟩ := I.directed _ hp _ hq
    refine ⟨r, hr, h.trans hpr, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact grow hqr ha
    · exact grow hpr (hs x hx)

end PeanoPunctures
