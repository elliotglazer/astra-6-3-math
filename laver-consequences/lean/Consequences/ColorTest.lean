import Consequences.FiniteTests

/-! Finite palettes, strictly decreasing candidates and the same color
for every nonempty subset sum and product. -/
namespace Consequences.Hindman
open FiniteTests

private def down : Nat → List Nat
  | 0 => []
  | m+1 => (m+1) :: down m

private theorem in_down {l : List Nat} {m : Nat} (ord : l.Pairwise (· > ·))
    (bounds : ∀ x ∈ l, 1 ≤ x ∧ x ≤ m) : l.Sublist (down m) := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => exact .slnil
    | cons x xs => have := bounds x List.mem_cons_self; omega
  | succ m ih =>
    rw [down]
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hx := bounds x List.mem_cons_self
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
      have smaller (y) (hy : y ∈ xs) : 1 ≤ y ∧ y ≤ m := by
        have := first y hy
        have := bounds y (List.mem_cons_of_mem x hy)
        omega
      by_cases e : x = m+1
      · subst x
        exact .cons_cons _ (ih tail smaller)
      refine .cons _ (ih ord ?_)
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · omega
      exact smaller _ h

variable {r : Nat}

private def checks (c : Nat → Fin r) (m : Nat) (l : List Nat) (a : Fin r) :=
  (subsets l).all fun s ↦ decide (s ≠ [] →
    (c s.sum = a ∧ c s.prod = a) ∧
    (1 ≤ s.sum ∧ s.sum ≤ m ∧ 1 ≤ s.prod ∧ s.prod ≤ m))

private theorem checks_spec (c : Nat → Fin r) (m : Nat) (l : List Nat) (a : Fin r) :
    checks c m l a = true ↔ Mono c l a ∧
      ∀ s : List Nat, s.Sublist l → s ≠ [] →
        1 ≤ s.sum ∧ s.sum ≤ m ∧ 1 ≤ s.prod ∧ s.prod ≤ m := by
  simp only [checks,List.all_eq_true,mem_subsets,decide_eq_true_eq]
  exact ⟨fun h ↦ ⟨fun s b e ↦ (h s b e).1,fun s b e ↦ (h s b e).2⟩,
    fun ⟨h,k⟩ s b e ↦ ⟨h s b e,k s b e⟩⟩

def intervalTest : Nat → Nat → Nat → Bool
  | 0, _, m => decide (1 ≤ m)
  | r+1, d, m =>
    let palette := List.finRange (r+1)
    decide (1 ≤ m) && (maps 0 (fun _ ↦ palette) (List.range (m+1))).all fun c ↦
      (subsets (down m)).any fun l ↦
        decide (l.length = d ∧ (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· > ·)) &&
          palette.any (checks c m l)

theorem intervalTest_spec (r d m : Nat) : intervalTest r d m = true ↔ BareWorks r d m := by
  cases r with
  | zero =>
    simp only [intervalTest,decide_eq_true_eq]
    exact ⟨fun pos ↦ ⟨pos,fun c ↦ Fin.elim0 (c 0)⟩,fun w ↦ w.1⟩
  | succ r =>
    simp only [intervalTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.any_eq_true,mem_subsets,List.mem_finRange,true_and,checks_spec]
    constructor
    · rintro ⟨pos,h⟩
      refine ⟨pos,fun c ↦ ?_⟩
      obtain ⟨g,mem,eq⟩ := covers 0 (choices := fun _ ↦ List.finRange (r+1))
        (List.range (m+1)) c (fun _ _ ↦ List.mem_finRange _)
      obtain ⟨l,_,⟨len,p,ord⟩,a,mono,bounds⟩ := h g mem
      refine ⟨l,len,p,ord,⟨a,fun s sub ne ↦ ?_⟩,bounds⟩
      obtain ⟨_,u,_,v⟩ := bounds s sub ne
      rw [← eq s.sum (List.mem_range.mpr (by omega)),
          ← eq s.prod (List.mem_range.mpr (by omega))]
      exact mono s sub ne
    rintro ⟨pos,w⟩
    refine ⟨pos,fun c _ ↦ ?_⟩
    obtain ⟨l,len,p,ord,⟨a,mono⟩,bounds⟩ := w c
    refine ⟨l,in_down ord ?_,⟨len,p,ord⟩,a,mono,bounds⟩
    intro x hx
    have b := bounds [x] (List.singleton_sublist.mpr hx) (by simp)
    exact ⟨p x hx,by simpa using b.2.1⟩

end Consequences.Hindman
