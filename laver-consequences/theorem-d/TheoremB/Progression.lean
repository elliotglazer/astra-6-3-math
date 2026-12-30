import TheoremB.Recurrence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Finite progression bounds from a family of legal polynomial reductions. -/
namespace TheoremB.Progression
set_option exponentiation.threshold 1000

abbrev Family := (ℕ → ℤ) → Prop
variable {n m r i K : ℕ} {v : List ℕ} {F : Family}

theorem P_min (v : List ℕ) (i n : ℕ) : n ≤ P v i n := by
  generalize e : P v i n = h
  induction h using Nat.strong_induction_on generalizing v i n with
  | h h ih =>
    by_cases z : v = List.replicate v.length 0
    · rw [z,P_zero] at e; exact e.le
    cases i with
    | zero => exact e.le
    | succ i =>
      rw [P_step z] at e
      subst h
      have a := E_gt (P (down v (E (P v i n))) (E (P v i n)) (E (P v i n)))
      have b := ih _ a _ _ _ rfl
      have c := ((E_gt _).trans_le b).trans a
      exact (ih _ c _ _ _ rfl).trans c.le

theorem colors (hr : r ≤ m) : r^(2*m+1) ≤ E m := by
  have h : (2*m+1) ≤ (m+1)^2 := by nlinarith
  have u : m*(2*m+1) ≤ (m+1)^1000 := by
    have a := Nat.mul_le_mul (Nat.le_succ m) h
    rw [← Nat.pow_succ'] at a
    exact a.trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 1000))
  exact (Nat.pow_le_pow_left (hr.trans Nat.lt_two_pow_self.le) _).trans
    ((Nat.pow_mul ..).symm.le.trans (Nat.pow_le_pow_right (by decide) u))

theorem room (m : ℕ) : m+m ≤ E m := by
  have a : m+m ≤ (m+1)^2 := by nlinarith
  exact (a.trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 1000))).trans
    Nat.lt_two_pow_self.le

def Inside (n : ℕ) (x : ℤ) := -(n : ℤ) ≤ x ∧ x ≤ n

def Hit (F : Family) (χ : ℤ → Fin r) (n : ℕ) :=
  ∃ u d, Inside n u ∧ 0 < d ∧ d ≤ n ∧
    ∀ p, F p → Inside n (u+p d) ∧ χ (u+p d) = χ u

def Chain (F : Family) (χ : ℤ → Fin r) (n i : ℕ) :=
  ∃ x : ℕ → ℤ, (∀ j, j ≤ i → Inside n (x j)) ∧
    ∀ j l, j ≤ l → l ≤ i → ∃ s, s ≤ n ∧ (j < l → 0 < s) ∧
      ∀ p, F p → Inside n (x l+p s) ∧ χ (x l+p s) = χ (x j)

theorem pigeonhole {χ : ℤ → Fin r} (h : Chain F χ n r) : Hit F χ n := by
  obtain ⟨x,bound,rel⟩ := h
  obtain ⟨j,l,ne,col⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (r+1) ↦ χ (x j.val)) (by simp)
  have go (a b : Fin (r+1)) (ab : a.val < b.val) (eq : χ (x a.val) = χ (x b.val)) :
      Hit F χ n := by
    obtain ⟨d,hd,pos,shift⟩ := rel _ _ ab.le (by omega)
    exact ⟨_,d,bound b.val (by omega),pos ab,hd,
      fun p hp ↦ ⟨(shift p hp).1,(shift p hp).2.trans eq⟩⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact go j l h col
  · exact go l j h col.symm

/-- The algebraic part of the induction. A reduction must give the indicated
differences, allowing zero shifts to drop out. -/
structure Descent (legal : List ℕ → ℕ → Family → Prop) : Prop where
  zero : ∀ {v n F}, legal v n F → ∀ p, F p → p 0 = 0
  reduce : ∀ {v n F}, legal v n F → (∃ p, F p) → 2 ≤ n →
    v ≠ List.replicate v.length 0 ∧
    ∀ m, n ≤ m → ∃ (p₀ : ℕ → ℤ) (Q : Family),
      legal (down v (E m)) (E m) Q ∧
      (∀ K d, E m ≤ K → 0 < d → d ≤ K → (p₀ d).natAbs + K + m ≤ E K) ∧
      ∀ p, F p → ∀ s, s ≤ m →
        let q := fun d ↦ p (d+s) - p s - p₀ d
        Q q ∨ q = fun _ ↦ 0

private theorem profile (χ : ℤ → Fin r) (hr : r ≤ m) :
    ∃ ψ : ℤ → Fin (E m), ∀ x y, ψ x = ψ y →
      ∀ a, Inside m a → χ (x+a) = χ (y+a) := by
  obtain ⟨f⟩ : Nonempty ((Fin (2*m+1) → Fin r) ↪ Fin (E m)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using colors hr)
  refine ⟨fun x ↦ f (fun j ↦ χ (x+(j.val-m : ℤ))), ?_⟩
  intro x y h a ha
  unfold Inside at ha
  let j : Fin (2*m+1) := ⟨(a+m).toNat,by omega⟩
  have e : (j.val-m : ℤ) = a := by dsimp [j]; omega
  have eq := congrFun (f.injective h) j
  simpa only [e] using eq

private theorem extend (χ : ℤ → Fin r) (rm : r ≤ m) (_mk : E m ≤ K)
    (z : ∀ p, F p → p 0 = 0)
    (old : ∀ χ : ℤ → Fin r, Chain F χ m i)
    {p₀ : ℕ → ℤ} {Q : Family}
    (size : ∀ d, 0 < d → d ≤ K → (p₀ d).natAbs + K + m ≤ E K)
    (diff : ∀ p, F p → ∀ s, s ≤ m →
        let q := fun d ↦ p (d+s) - p s - p₀ d
        Q q ∨ q = fun _ ↦ 0)
    (smaller : ∀ ψ : ℤ → Fin (E m), Hit Q ψ K) : Chain F χ (E K) (i+1) := by
  obtain ⟨ψ,same⟩ := profile χ rm
  obtain ⟨u,d,hu,hd,dk,prog⟩ := smaller ψ
  obtain ⟨x,hx,steps⟩ := old (fun a ↦ χ (u+a))
  have cap := size d hd dk
  have add {b a : ℤ} (hb : Inside K b) (ha : Inside m a) : Inside (E K) (b+a) := by
    unfold Inside at *
    omega
  let X (j : ℕ) := if j ≤ i then u+x j else u+x i-p₀ d
  have cent (j) (hj : j ≤ i+1) : Inside (E K) (X j) := by
    unfold X
    split
    · exact add hu (hx _ ‹_›)
    · have h := hx i le_rfl
      unfold Inside at *
      omega
  refine ⟨X,cent,?_⟩
  intro j l jl li
  by_cases eq : j = l
  · subst l
    refine ⟨0,Nat.zero_le _,by omega,fun p hp ↦ ?_⟩
    rw [z _ hp,add_zero]
    exact ⟨cent _ li,rfl⟩
  by_cases le : l ≤ i
  · obtain ⟨s,sm,sp,sh⟩ := steps j l jl le
    refine ⟨s,by omega,sp,fun p hp ↦ ?_⟩
    obtain ⟨inside,col⟩ := sh p hp
    simp only [X,if_pos le,if_pos (jl.trans le),add_assoc]
    exact ⟨add hu inside,col⟩
  have ji : j ≤ i := by omega
  obtain ⟨s,sm,_,sh⟩ := steps j i ji le_rfl
  refine ⟨d+s,by omega,by omega,fun p hp ↦ ?_⟩
  obtain ⟨inside,col⟩ := sh p hp
  let q := fun d ↦ p (d+s) - p s - p₀ d
  have hq : Inside K (u+q d) ∧ ψ (u+q d) = ψ u := by
    rcases diff p hp _ sm with h|h
    · exact prog _ h
    · change q = _ at h
      rw [h,add_zero]
      exact ⟨hu,rfl⟩
  have e : X l + p (d+s) = u+q d+(x i+p s) := by
    simp only [X,if_neg le,q]
    omega
  rw [e,show X j = u+x j by simp [X,ji]]
  exact ⟨add hq.1 inside,(same _ _ hq.2 _ inside).trans col⟩

variable {legal : List ℕ → ℕ → Family → Prop}

theorem chain (des : Descent legal) (ok : legal v n F) (lo : 2 ≤ r) (hi : r ≤ n)
    (i : ℕ) (χ : ℤ → Fin r) : Chain F χ (P v i n) i := by
  generalize e : P v i n = h
  induction h using Nat.strong_induction_on generalizing v n F r i with
  | h h ih =>
    have nh := (P_min v i n).trans e.le
    have center : Inside h 0 := by unfold Inside; omega
    by_cases ex : ∃ p, F p
    · cases i with
      | zero =>
        refine ⟨fun _ ↦ 0,fun _ _ ↦ center,fun j l jl li ↦
          ⟨0,Nat.zero_le _,by omega,fun p hp ↦ ?_⟩⟩
        rw [des.zero ok _ hp,add_zero]
        exact ⟨center,rfl⟩
      | succ i =>
        obtain ⟨nz,red⟩ := des.reduce ok ex (lo.trans hi)
        rw [P_step nz] at e
        subst h
        let m := P v i n
        let K := P (down v (E m)) (E m) (E m)
        have nm : n ≤ m := P_min _ _ _
        have mk : E m ≤ K := P_min _ _ _
        obtain ⟨p₀,Q,small,size,diff⟩ := red m nm
        have me : m < E K := ((E_gt m).trans_le mk).trans (E_gt K)
        refine extend χ (hi.trans nm) mk (des.zero ok) ?_ (fun d ↦ size K d mk) diff ?_
        · exact fun c ↦ ih m me ok lo hi i c rfl
        · have large := (lo.trans (hi.trans nm)).trans (E_gt m).le
          exact fun c ↦ pigeonhole (ih K (E_gt K) small large le_rfl _ c rfl)
    · exact ⟨fun _ ↦ 0,fun _ _ ↦ center,fun _ _ _ _ ↦
        ⟨1,by omega,by omega,fun p hp ↦ (ex ⟨p,hp⟩).elim⟩⟩

theorem progression (des : Descent legal) (ok : legal v n F) (lo : 2 ≤ r) (hi : r ≤ n)
    (χ : ℤ → Fin r) : Hit F χ (P v r n) :=
  pigeonhole (chain des ok lo hi r χ)

end TheoremB.Progression
