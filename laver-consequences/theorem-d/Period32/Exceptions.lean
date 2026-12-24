import Period32.Intermediate
import Period32.Guided

/-! Classify all residual pairs using one common cut, eight special
comparisons and automatically guided marked expansions. -/
namespace Period32.Power.Fifteen
open Q5Bounds LDTerm Fourteen
open private same same_iff from Period32.Seven

private def under := [r, num 5 ◇ (num 2 ◇ num 2), num 6 ◇ comb 2,
  num 5 ◇ num 2 ◇ comb 2, num 5 ◇ comb 3, s ◇ comb 2]

private def special :=
  [(comb 2, w ◇ gen ◇ gen ◇ gen ◇ (comb 2 ◇ gen)),
   (comb 3, num 7 ◇ (gen ◇ num 3)),
   (comb 4, num 6 ◇ comb 3),
   (comb 4, num 6 ◇ (num 2 ◇ num 2)),
   (comb 4, s ◇ gen ◇ comb 2),
   (comb 4, w ◇ gen ◇ gen ◇ comb 2),
   (comb 4, num 7 ◇ comb 2),
   (gen ◇ (num 3 ◇ comb 2), num 4 ◇ comb 3)]

private def resolves (t : LDTerm × LDTerm) :=
  let (a,b) := t
  (special.any fun p ↦ same a p.1 && same b p.2) ||
  ((under.any (same b)) && (same a cut || Marked.guided 12 48 cut a)) ||
  Marked.guided 12 48 a b || Marked.guided 12 48 b a

variable {d : Nat} {a b : LDTerm}

private theorem under_lt (live : Live 12 d) (h : b ∈ under) : val d b < val d cut := by
  obtain ⟨u,v,w,x,y,z⟩ := belowCut live
  simp only [under,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem special_ok (live : Live 12 d) (h : (a,b) ∈ special)
    (eq : val d a = val d b) : Valid a b := by
  simp only [special,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  · exact ((shiftedColumn live).ne eq).elim
  · exact ((sevenColumn live).ne eq).elim
  · exact ((sixThree live).ne' eq).elim
  · exact ((sixSquare live).ne' eq).elim
  · exact ((nextSquare live).ne' eq).elim
  · exact ((nextShift live).ne' eq).elim
  · exact ((sevenTwo live).ne' eq).elim
  · exact bothFourth

private theorem resolves_ok (live : Live 12 d) (ok : resolves (a,b) = true)
    (eq : val d a = val d b) : Valid a b := by
  simp only [resolves,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,same_iff] at ok
  rcases ok with ((⟨⟨u,v⟩,h,rfl,rfl⟩|⟨⟨w,h,rfl⟩,above⟩)|lt)|gt
  · exact special_ok live h eq
  · have below := under_lt live h
    rcases above with rfl|lt
    · exact (below.ne' eq).elim
    · exact ((below.trans (Marked.guided_lt live lt)).ne' eq).elim
  · exact ((Marked.guided_lt live lt).ne eq).elim
  · exact ((Marked.guided_lt live gt).ne' eq).elim

private theorem resolved : (List.range 7).all (fun i ↦ (extra i).all resolves) = true := by
  decide +kernel

theorem residual (live : Live 12 d) {i : Nat} (le : i ≤ 6) (h : (a,b) ∈ extra i)
    (eq : val d a = val d b) : Valid a b :=
  resolves_ok live (List.all_eq_true.mp
    (List.all_eq_true.mp resolved i (List.mem_range.mpr (by omega))) _ h) eq

end Period32.Power.Fifteen
