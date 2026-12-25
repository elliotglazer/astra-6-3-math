import Cutoffs
import Intervals

/-! Finite interface to a witness game. No assumption of unbounded periods. -/

open Laver Laver.Dynamics.Atoms
namespace Witness

def First (k t : Nat) : Prop :=
  2^k ≤ period t ∧ ∀ i, i < t → period i < 2^k

theorem first_of_hit {k e : Nat} (h : 2^k ≤ period e) :
    ∃ t ≤ e, First k t := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases earlier : ∃ i < e, 2^k ≤ period i
    · obtain ⟨i,lo,hi⟩ := earlier
      obtain ⟨t,le,f⟩ := ih i lo hi
      exact ⟨t,by omega,f⟩
    exact ⟨e,Nat.le_refl _,h,fun i lt ↦ by
      by_cases hit : 2^k ≤ period i
      · exact False.elim (earlier ⟨i,lt,hit⟩)
      omega⟩

theorem atom_certificate {H k m : Nat} (hp : 0 < H) (dvd : 2^k ∣ H)
    (atom : Atom m (H+1)) : ∃ t < m, First k t := by
  obtain ⟨e,lt,h⟩ := certify hp dvd atom
  obtain ⟨t,le,first⟩ := first_of_hit h
  exact ⟨t,by omega,first⟩

/-- Every fixed request comes with an arbitrary supply of responses. The
external implication supplies a play with all bounds between b and t-2.
The sorted list of possible terminal bounds can be sparse. -/
theorem transfer {Q A : Type} [Nonempty Q] {H k m b n : Nat}
    {cost : Q → A → Nat} {test : Q → A → Nat → Prop}
    (hp : 0 < H) (dvd : 2^k ∣ H) (atom : Atom m (H+1))
    (down : ∀ q a i j, i ≤ j → test q a j → test q a i)
    (game : ∀ t, First k t →
      ∃ N cut, (∀ i j, i < j → cut i < cut j) ∧
        (∀ i, i < N → b ≤ cut i ∧ cut i+1 < t) ∧
        Play cost test cut n b (fun i ↦ i < N)) :
    ∃ t < m, First k t ∧ ∃ N cut, (∀ i j, i < j → cut i < cut j) ∧
      (∀ i, i < N → b ≤ cut i ∧ cut i+2 < m) ∧
      Play cost test cut n b (fun i ↦ i < N) ∧
      ((∃ i < N, Common (accepts cost test cut) i) ∨ 2^n ≤ N) := by
  obtain ⟨t,le,hit⟩ := atom_certificate hp dvd atom
  obtain ⟨N,cut,inc,fit,play⟩ := game t hit
  have mono : ∀ i j, i ≤ j → cut i ≤ cut j := by
    intro i j h
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt (inc i j lt)
  refine ⟨t,le,hit,N,cut,inc,?_,play,dichotomy mono down play⟩
  intro i hi
  have := fit i hi
  omega

/-- Strictly increasing possible outcomes leave at least this much room
between the initial bound and the certifying table level. -/
theorem level_bound {cut : Nat → Nat} {b m N n : Nat}
    (inc : ∀ i j, i < j → cut i < cut j)
    (range : ∀ i, i < N → b ≤ cut i ∧ cut i+2 < m)
    (many : 2^n ≤ N) : b+2^n+2 ≤ m := by
  have pos := Nat.two_pow_pos n
  have low (i : Nat) : b+i ≤ cut i := by
    induction i with
    | zero => exact (range 0 (by omega)).1
    | succ i ih =>
      have := inc i (i+1) (by omega)
      omega
  have := low (N-1)
  have := range (N-1) (by omega)
  omega

end Witness
