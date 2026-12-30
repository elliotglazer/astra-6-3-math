import Period32.Level

/-! Ordering at the last level, with zero placed at the end of the cycle. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable
open private keyGap keyPos from Period32.SpineOrder
open private rightValue from Period32.Boundary

/-- Position in the cycle numbered from 1 through 2^d. -/
def position (d : Nat) (u : List Bool) :=
  if val d (word u) = 0 then 2^d else val d (word u)

variable {n d e B : Nat} {u v : List Bool}

private theorem interior (live : Live n d) (h : u.length < n) :
    position d u = val d (word u) :=
  if_neg (live.protect ((shape _).1.le.trans h))

theorem position_eq : position d u = position d v ↔ val d (word u) = val d (word v) := by
  have hu : val d (word u) < 2^d := tableEval_lt ..
  have hv : val d (word v) < 2^d := tableEval_lt ..
  unfold position
  split_ifs <;> omega

private theorem shift (live : Live n d) (h : u.length < n) :
    position d (false::u) = position d u + 1 := by
  rw [interior live h]
  unfold position
  rw [rightValue live h,if_neg (Nat.succ_ne_zero _)]

private theorem left_lt (live : Live n d) (le : e ≤ d)
    (hp : (tables d).FirstZero 1 (2^e)) (lt : position e u < position e v) :
    position d (true::u) < position d (true::v) := by
  have hu : val e (word u) < 2^e := tableEval_lt ..
  have hv : val e (word v) < 2^e := tableEval_lt ..
  have zu : val e (word u) ≠ 0 := by unfold position at lt; split_ifs at lt <;> omega
  have nz := hp.2.2 _ (Nat.pos_of_ne_zero zu) hu
  unfold position
  rw [leftProject live le hp,leftProject live le hp,if_neg nz]
  by_cases z : val e (word v) = 0
  · rw [z,mul_zero,if_pos rfl]
    exact (tables d).mul_lt ..
  · rw [if_neg (hp.2.2 _ (Nat.pos_of_ne_zero z) hv)]
    unfold position at lt
    rw [if_neg zu,if_neg z] at lt
    exact (tables d).firstZero_strict hp (Nat.pos_of_ne_zero zu) lt hv

private theorem left_eq (live : Live n d) (le : e ≤ d)
    (hp : (tables d).FirstZero 1 (2^e)) (eq : position e u = position e v) :
    position d (true::u) = position d (true::v) := by
  rw [position_eq,leftProject live le hp,leftProject live le hp,position_eq.mp eq]

/-- A tie is only possible between a boundary word and an interior word,
in that order. -/
def Ahead (n d : Nat) (u v : List Bool) :=
  position d u < position d v ∨
    position d u = position d v ∧ u.length = n ∧ v.length < n

private def Sorted (n d B : Nat) (u v : List Bool) :=
  (key B u < key B v ∧ Ahead n d u v) ∨ u = v ∨ (key B v < key B u ∧ Ahead n d v u)

private theorem flipSorted (h : Sorted n d B u v) : Sorted n d B v u := by
  rcases h with h|h|h
  · exact .inr (.inr h)
  · exact .inr (.inl h.symm)
  · exact .inl h

private theorem smallest (live : Live n d) (base : n+1 < B) (side : Bool)
    (fit : v.length+1 ≤ n) : Sorted n d B [] (side::v) := by
  have gt : 1 < key B (side::v) := by
    have p := keyPos (B:=B) (by omega) v
    cases side with
    | false => exact Nat.succ_lt_succ p
    | true =>
      have h := Nat.mul_le_mul_left B p
      rw [Nat.mul_one] at h
      change 1 < B * key B v
      omega
  refine .inl ⟨gt,.inl ?_⟩
  have two : val d (word []) = 2 := Initial.value live (i:=1) (by omega)
  rw [interior live (by simp; omega : [].length < n),two]
  let t := word (side::v)
  have dep : t.depth ≤ n+1 := (shape _).1.le.trans (by simp; omega)
  have ne (i : Nat) (h : i ≤ 1) : val d t ≠ i+1 := by
    intro eq
    have le : i ≤ n := by omega
    have e := Initial.recognize live dep le (eq.trans (Initial.value live le).symm)
    have depthEq : t.depth = v.length+1+1 := (shape _).1
    rw [e,numeral_depth] at depthEq
    omega
  change 2 < if val d t = 0 then 2^d else val d t
  have := Initial.space live
  have := ne 0 (by decide)
  have := ne 1 le_rfl
  split <;> omega

private theorem moveLeft (live : Live (n+1) d) (le : e ≤ d)
    (hp : (tables d).FirstZero 1 (2^e)) (h : Ahead n e u v) :
    Ahead (n+1) d (true::u) (true::v) := by
  rcases h with lt|⟨eq,l,r⟩
  · exact .inl (left_lt live le hp lt)
  · exact .inr ⟨left_eq live le hp eq,by simp [l],by simp [r]⟩

private theorem moveRight (live : Live n d) (fit : u.length < n) (fit' : v.length < n)
    (h : Ahead n d u v) : Ahead n d (false::u) (false::v) := by
  rcases h with lt|⟨_,e,_⟩
  · exact .inl (by rw [shift live fit,shift live fit']; omega)
  · omega

private theorem crossAhead (live : Live n d) (fit : u.length < n)
    (fit' : v.length+1 ≤ n) (h : Ahead n d u (true::v)) :
    Ahead n d (false::u) (true::v) := by
  have lt : position d u < position d (true::v) := h.resolve_right (by rintro ⟨_,e,_⟩; omega)
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt lt) with e|l
  · have eq : position d (false::u) = position d (true::v) := (shift live fit).trans e
    have same := position_eq.mp eq
    have len : u.length+1 = n := by
      by_contra ne
      rw [rightValue live fit,leftRow live] at same
      have g := (spacing live (by omega : u.length+2 ≤ n)
        (j:=val d (word v)) (by omega)).1
      omega
    have short : v.length+1 < n := by
      by_contra high
      have clash := levelInjective live (u:=false::u) (v:=true::v) len
        (by simp; omega) same
      cases clash
    exact .inr ⟨eq,len,short⟩
  · exact .inl (by rw [shift live fit]; exact l)

private theorem mixed (live : Live n d) (base : n+1 < B) (fit : u.length < n)
    (fit' : v.length+1 ≤ n) (h : Sorted n d B u (true::v)) :
    Sorted n d B (false::u) (true::v) := by
  rcases h with ⟨k,a⟩|eq|⟨k,a⟩
  · exact .inl ⟨keyGap (by omega) k,crossAhead live fit fit' a⟩
  · subst u
    exact .inr (.inr ⟨Nat.lt_succ_self _,.inl (by rw [shift live fit]; omega)⟩)
  · have l : position d (true::v) ≤ position d u := a.elim Nat.le_of_lt (fun e ↦ e.1.le)
    exact .inr (.inr ⟨Nat.lt_succ_of_lt k,.inl (by rw [shift live fit]; omega)⟩)

private theorem sorted (budget : Nat) (live : Live n d) (base : n+1 < B)
    (fit : u.length ≤ n) (fit' : v.length ≤ n)
    (cost : u.length + v.length ≤ budget) : Sorted n d B u v := by
  induction budget generalizing d n u v with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),
        List.eq_nil_of_length_eq_zero (show v.length = 0 by omega)]
    exact .inr (.inl rfl)
  | succ budget ih =>
    match u,v with
    | [],[] => exact .inr (.inl rfl)
    | [],b::v => exact smallest live base b fit'
    | a::u,[] => exact flipSorted (smallest live base a fit)
    | false::u,true::v =>
      simp only [List.length_cons] at fit cost
      exact mixed live base fit fit' (ih live base (by omega) fit' (by simp; omega))
    | true::u,false::v =>
      simp only [List.length_cons] at fit' cost
      exact flipSorted (mixed live base fit' fit
        (flipSorted (ih live base fit (by omega) (by simp; omega))))
    | true::u,true::v =>
      simp only [List.length_cons] at fit fit' cost
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨e,le,small,hp⟩ := rowLevel live
        rcases ih (u:=u) (v:=v) small (by omega) (by omega) (by omega) (by omega)
          with ⟨k,a⟩|eq|⟨k,a⟩
        · exact .inl ⟨Nat.mul_lt_mul_of_pos_left k (by omega : 0 < B),moveLeft live le hp a⟩
        · exact .inr (.inl (congrArg (List.cons true) eq))
        · exact .inr (.inr ⟨Nat.mul_lt_mul_of_pos_left k (by omega : 0 < B),moveLeft live le hp a⟩)
    | false::u,false::v =>
      simp only [List.length_cons] at fit fit' cost
      rcases ih (u:=u) (v:=v) live base (by omega) (by omega) (by omega)
        with ⟨k,a⟩|eq|⟨k,a⟩
      · exact .inl ⟨Nat.succ_lt_succ k,moveRight live fit fit' a⟩
      · exact .inr (.inl (congrArg (List.cons false) eq))
      · exact .inr (.inr ⟨Nat.succ_lt_succ k,moveRight live fit' fit a⟩)

/-- Across levels the scores order the positions weakly. The only possible
ties put a word of length n before a strictly shorter word. -/
theorem score (live : Live n d) (base : n+1 < B) (fit : u.length ≤ n)
    (fit' : v.length ≤ n) : key B u < key B v ↔ Ahead n d u v := by
  rcases sorted _ live base fit fit' le_rfl with ⟨k,a⟩|eq|⟨k,a⟩
  · exact iff_of_true k a
  · subst u
    unfold Ahead
    omega
  · unfold Ahead at *
    omega

/-- At a fixed length the score alone determines the strict order, including
the final level. In position notation a zero residue is the last point. -/
theorem levelOrder (live : Live n d) (base : n+1 < B)
    (fit : u.length = n) (fit' : v.length = n) :
    position d u < position d v ↔ key B u < key B v := by
  rw [score live base fit.le fit'.le]
  unfold Ahead
  omega

end Period32.Power.Spine
