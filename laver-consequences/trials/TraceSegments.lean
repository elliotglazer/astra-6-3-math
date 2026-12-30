import TraceGraph

/-! The Tarski–Vaught test on each of the three marked segments. -/
namespace LTF.GROWTH.LocalTrial.Trace
open LTF.A.Model LTF.DESCENT.Trial
open LTF.H6.Diagonal (Lookup unique)
open LTF.TOPJOIN (SegmentAt witness)
open LTF.B.HeadCheck (numCons)
variable {M : Type} [Ops M] [IsPA M] {k : M} {V : M → Prop}

structure Submodel {X : Type} (r : X → X → Prop) (z : X) : Prop where
  inhabited : ∃ x, r x z
  transitive : ∀ x y, r x y → r y z → r x z
  test : ∀ (σ : Nat → X), (∀ i, r (σ i) z) → ∀ i f,
    ¬ B.Fm.Holds r σ (.all i f) → ∃ x, r x z ∧ ¬ B.Fm.Holds r (B.Fm.setAt σ i x) f

theorem Submodel.elementary {X : Type} {r : X → X → Prop} {z : X} (s : Submodel r z)
    (f : B.Fm) (σ : Nat → {x // r x z}) :
    B.Fm.Holds (fun a b ↦ r a.val b.val) σ f ↔ B.Fm.Holds r (fun i ↦ (σ i).val) f := by
  induction f generalizing σ with
  | eq i j => exact ⟨fun h ↦ congrArg Subtype.val h,Subtype.ext⟩
  | mem => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _)
  | imp _ _ g h => exact imp_congr (g _) (h _)
  | all i f ih =>
    have atVal (x : {x // r x z}) :
        (fun j ↦ (B.Fm.setAt σ i x j).val) = B.Fm.setAt (fun j ↦ (σ j).val) i x.val := by
      funext j
      unfold B.Fm.setAt
      split <;> rfl
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      obtain ⟨x,hx,bad⟩ := s.test _ (fun j ↦ (σ j).property) i f no
      have yes := (ih _).mp (h ⟨x,hx⟩)
      rw [atVal] at yes
      exact bad yes
    intro h x
    apply (ih _).mpr
    rw [atVal]
    exact h x.val

theorem inList {z : M} (one : R V (num 1) z) (σ : Nat → Nat)
    (inside : ∀ i, R V (num (σ i)) z) (n : Nat) (j x : M)
    (h : Lookup (num (code (takeNames σ n))) j x) : R V x z := by
  induction n generalizing σ j with
  | zero =>
    rw [unique h (H6.Assignment.nilValue _)]
    exact one
  | succ n ih =>
    rw [takeNames,code,numCons] at h
    rcases zero_or_succ j with rfl|⟨j,rfl⟩
    · rw [unique h (H6.Assignment.first _ _)]
      exact inside _
    rw [H6.Assignment.tail] at h
    exact ih _ (fun i ↦ inside (i+1)) j h

namespace Scored
variable (d : Scored k V) {z : Nat}

theorem submodel (a : SegmentAt k V (num z)) : Submodel d.mem (d.cls z) := by
  have one := a.1 (addr d.high _ _ _)
  refine ⟨⟨d.cls 1,one⟩,?_,?_⟩
  · intro x y
    obtain ⟨i,rfl⟩ := d.rep x
    obtain ⟨j,rfl⟩ := d.rep y
    exact a.2.1 _ _ (addr d.high 1 i j) (addr d.high 1 j z) (addr d.high 1 i z)
  intro σ ins i f no
  let ρ := fun j ↦ (d.rep (σ j)).choose
  have eq (j : Nat) : d.cls (ρ j) = σ j := (d.rep _).choose_spec
  let e := takeNames ρ (f.bound id)
  have same (j : Nat) (h : f.free j = true) : d.env e j = σ j := by
    unfold env e
    rw [take_get ρ _ j (B.Fm.lt_bound id h)]
    exact eq j
  have miss : ¬ sees V (.all i f) e := by
    intro yes
    apply no
    apply (B.Fm.holds_congr (.all i f) (s := d.env e) (t := σ) ?_).mp ((d.truth _ _).mp yes)
    intro j h
    simp only [B.Fm.free,Bool.and_eq_true] at h
    exact same j h.2
  let p := B.cons (B.Fm.all i f).code (code e)
  let x := B.cons 5 (B.cons z (B.cons p (B.cons (B.cons 1 (B.cons 0 (B.cons 1 0)))
    (B.cons (code e + 1) (B.cons z 0)))))
  have wx : (num x : M) = witness (num z) (num p) (num (code e)) := by
    unfold x witness address H6.Diagonal.atom
    simp only [numCons,numeral (code e)]
  have ep : (num p : M) = pair (LA2.Checker.quant (num i) (num f.code)) (num (code e)) := by
    unfold p
    rw [numCons,B.Fm.code,pairCode]
    rfl
  have yes : ∀ j y : M, Lookup (num (code e)) j y → R V y (num z) :=
    inList one ρ (fun j ↦ (d.mem_cls ..).mp (by rw [eq]; exact ins j)) _
  have m : ¬ V (num p) := by
    unfold p
    rw [numCons]
    exact miss
  obtain ⟨here,fail⟩ := a.2.2 _ _ _ _ _ _ ep wx (d.high x) yes m (update e i x)
  refine ⟨d.cls x,here (addr d.high ..),?_⟩
  have bad := mt (d.truth f _).mpr (fail (small d.high _ _))
  rw [d.env_write] at bad
  refine mt (B.Fm.holds_congr f ?_).mp bad
  intro j h
  simp only [B.Fm.setAt,same j h]

#print axioms submodel
#print axioms Submodel.elementary
end Scored
end LTF.GROWTH.LocalTrial.Trace
