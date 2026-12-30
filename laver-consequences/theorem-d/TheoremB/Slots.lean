import TheoremB.Recurrence

/-! Tracking available leading coefficients by degree, most significant first. -/

namespace TheoremB.Polys

def slots : List ℕ → ℕ → ℕ
  | [], _ => 0
  | h :: v, j => if j = v.length + 1 then h else slots v j

theorem slots_zero (i j : ℕ) : slots (List.replicate i 0) j = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ,slots,ih]

theorem slots_full (i t j : ℕ) (hj : 1 ≤ j) (hi : j ≤ i) :
    slots (List.replicate i t) j = t := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [List.replicate_succ,slots,List.length_replicate]
    split
    · rfl
    · exact ih (by omega)

theorem reset_spec (v : List ℕ) (s : ℕ) (nz : v ≠ List.replicate v.length 0) :
    (down v s).length = v.length ∧ ∃ k, 0 < k ∧ k ≤ v.length ∧
      0 < slots v k ∧ slots (down v s) k = slots v k - 1 ∧
      (∀ j, 0 < j → j < k → slots v j = 0 ∧ slots (down v s) j = s) ∧
      ∀ j, k < j → slots (down v s) j = slots v j := by
  induction v with
  | nil => exact (nz rfl).elim
  | cons h v ih =>
    rw [down]
    split
    next he =>
      have hp : h ≠ 0 := by
        intro e
        apply nz
        rw [List.length_cons,List.replicate_succ,← he,e]
      rw [if_neg hp,List.length_cons,List.length_cons,List.length_replicate]
      refine ⟨rfl,v.length+1,by omega,le_rfl,?_,?_,?_,?_⟩
      · simpa [slots] using Nat.pos_of_ne_zero hp
      · simp [slots]
      · intro j hj jk
        have h0 : slots v j = 0 := by
          exact (congrArg (fun w ↦ slots w j) he).trans (slots_zero _ _)
        simp [slots,show j ≠ v.length+1 by omega,h0,slots_full _ _ j hj (by omega : j ≤ v.length)]
      · intro j jk
        have ext (t n : ℕ) (h : n < j) : slots (List.replicate n t) j = 0 := by
          induction n with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ,slots,show j ≠ n+1 by omega,ih (by omega)]
        have h0 : slots v j = 0 :=
          (congrArg (fun w ↦ slots w j) he).trans (slots_zero _ _)
        simp [slots,show j ≠ v.length+1 by omega,h0,ext s v.length (by omega)]
    next hn =>
      obtain ⟨len,k,hk,ku,pos,eq,lo,hi⟩ := ih hn
      refine ⟨by simp [len],k,hk,by simp; omega,?_,?_,?_,?_⟩
      · simpa [slots,show k ≠ v.length+1 by omega] using pos
      · simpa [slots,len,show k ≠ v.length+1 by omega] using eq
      · intro j hj jk
        simpa [slots,len,show j ≠ v.length+1 by omega] using lo j hj jk
      · intro j hj
        simp [slots,len,hi j hj]

end TheoremB.Polys
