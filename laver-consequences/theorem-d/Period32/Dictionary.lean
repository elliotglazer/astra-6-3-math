import Period32.Score

/-! Read the letters in the order of construction. Group words by the number
of left attachments and use dictionary order within each group. -/
namespace Period32.Power.Spine

/-- Here the *first* attachment is at the head. Use L before R. -/
def Before (u v : List Bool) :=
  u.count true < v.count true ∨
    u.count true = v.count true ∧ List.Lex (fun a b ↦ a = true ∧ b = false) u v

private def run (B s : Nat) : List Bool → Nat
  | [] => s
  | true :: u => run B (B*s) u
  | false :: u => run B (s+1) u

variable {B n d : Nat} {u v : List Bool}

private theorem join (s : Nat) (u v : List Bool) :
    run B s (u ++ v) = run B (run B s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => cases a <;> simp only [List.cons_append,run,ih]

private theorem readKey (B : Nat) (u : List Bool) :
    key B u.reverse = run B 1 u := by
  suffices h : ∀ v, key B v = run B 1 v.reverse by simpa using h u.reverse
  intro v
  induction v with
  | nil => rfl
  | cons a v ih => cases a <;> simp only [List.reverse_cons,join,key,run,ih]

private theorem bounds (pos : 0 < B) (s : Nat) (u : List Bool) :
    s * B ^ u.count true ≤ run B s u ∧
    run B s u ≤ (s + u.length) * B ^ u.count true := by
  induction u generalizing s with
  | nil => simp [run]
  | cons a u ih =>
    cases a with
    | false =>
      simp [run]
      exact ⟨(Nat.mul_le_mul_right _ (Nat.le_succ s)).trans (ih (s+1)).1,
        (ih (s+1)).2.trans (Nat.mul_le_mul_right _ (by omega))⟩
    | true =>
      rw [run,List.count_cons_self,pow_succ',← Nat.mul_assoc,← Nat.mul_assoc,
        Nat.mul_comm s B,List.length_cons]
      refine ⟨(ih _).1,(ih _).2.trans (Nat.mul_le_mul_right _ ?_)⟩
      rw [Nat.add_mul,Nat.mul_comm s B]
      have := Nat.mul_le_mul_left (u.length+1) pos
      omega

private theorem sound (len : u.length = v.length) (base : u.length + 1 < B) (h : Before u v) :
    run B 1 u < run B 1 v := by
  have pos : 0 < B := by omega
  rcases h with lt|⟨eq,lex⟩
  · apply lt_of_le_of_lt (bounds pos 1 u).2
    apply lt_of_lt_of_le _ (bounds pos 1 v).1
    rw [one_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right pos lt)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
  · suffices step : ∀ s, run B s u < run B s v from step 1
    induction lex with
    | nil => simp at len
    | @rel a u b v h =>
      obtain ⟨rfl,rfl⟩ := h
      simp at eq
      intro s
      rw [run,run]
      apply lt_of_le_of_lt (bounds pos _ _).2
      apply lt_of_lt_of_le _ (bounds pos _ _).1
      rw [← eq,pow_succ',← Nat.mul_assoc,Nat.succ_mul,Nat.mul_comm s B]
      rw [List.length_cons] at base
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos pos)
    | @cons a u v _ ih =>
      simp only [List.count_cons] at eq
      simp only [List.length_cons] at len
      rw [List.length_cons] at base
      intro s
      cases a <;> simp only [run] <;> apply ih <;> omega

private theorem total (len : u.length = v.length) : Before u v ∨ u = v ∨ Before v u := by
  rcases Nat.lt_trichotomy (u.count true) (v.count true) with h|h|h
  · exact .inl (.inl h)
  · induction u generalizing v with
    | nil => exact .inr (.inl (List.eq_nil_of_length_eq_zero len.symm).symm)
    | cons a u ih =>
      cases v with
      | nil => simp at len
      | cons b v =>
        by_cases same : a = b
        · subst b
          have len' : u.length = v.length := Nat.succ.inj len
          have h' := h
          simp only [List.count_cons, Nat.add_right_cancel_iff] at h'
          rcases ih len' h' with (lt|⟨_,l⟩)|e|(lt|⟨_,l⟩)
          · omega
          · exact .inl (.inr ⟨h,.cons l⟩)
          · rw [e]; exact .inr (.inl rfl)
          · omega
          · exact .inr (.inr (.inr ⟨h.symm,.cons l⟩))
        · cases a <;> cases b
          · contradiction
          · exact .inr (.inr (.inr ⟨h.symm,.rel ⟨rfl,rfl⟩⟩))
          · exact .inl (.inr ⟨h,.rel ⟨rfl,rfl⟩⟩)
          · contradiction
  · exact .inr (.inr (.inl h))

/-- List the words in order of construction, sorting first by increasing
number of L's and then alphabetically. This is their order along the cycle. -/
theorem dictionary (live : Live n d) (fit : u.length = n) (fit' : v.length = n) :
    position d u.reverse < position d v.reverse ↔ Before u v := by
  rw [levelOrder live (B:=n+2) (by omega) (by simpa using fit) (by simpa using fit'),
    readKey,readKey]
  have len := fit.trans fit'.symm
  refine ⟨fun lt ↦ ?_,sound len (by omega)⟩
  rcases total len with h|e|h
  · exact h
  · rw [e] at lt; omega
  · exact absurd (sound len.symm (by omega) h) (Nat.not_lt_of_ge lt.le)

open Q5Bounds LDTerm
variable {X : Type} {op : X → X → X} {x : X} {c : Nat → X}

/-- Iteration starts at x at time zero. -/
def Earlier (op : X → X → X) (x a b : X) :=
  ∃ i : Nat, (fun y ↦ op y x)^[i] x = a ∧ ∀ j ≤ i, (fun y ↦ op y x)^[j] x ≠ b

private theorem visit (ld : LD op) (cyc : Orbit.Cycle op (2^d) c) (u : List Bool) :
    let f := fun y ↦ op y (c 1)
    let a := (word u).eval op (c 1)
    0 < position d u ∧ f^[position d u - 1] (c 1) = a ∧
      ∀ j, f^[j] (c 1) = a → position d u ≤ j+1 := by
  dsimp only
  have step (j : Nat) : (fun y ↦ op y (c 1))^[j] (c 1) = c (j+1) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,cyc.step]
  rw [cycleEval ld cyc,step]
  have pos : 0 < position d u := by
    unfold position
    have := cyc.pos
    split <;> omega
  refine ⟨pos,?_,?_⟩
  · rw [Nat.sub_add_cancel pos]
    change c (position d u) = c (val d (word u))
    unfold position
    split
    · rename_i z
      rw [z]
      simpa using (cyc.reduce (2^d)).symm
    · rfl
  · intro j h
    rw [step] at h
    have hi : val d (word u) < 2^d := tableEval_lt ..
    by_contra! low
    have lt : j+1 < 2^d := by unfold position at low; split at low <;> omega
    have e := cyc.inj _ _ lt hi h
    unfold position at low
    split at low <;> omega

/-- A single inequality determines the order of first visits along the
orbit, even in an infinite left-distributive algebra. -/
theorem orbitOrder {k : Nat} (ld : LD op)
    (ret : ∃ j : Nat, 0 < j ∧ (fun y ↦ op y x)^[j] x = x)
    (pair : (word (allLeft (k+2))).eval op x ≠ (word (twoRight k)).eval op x)
    (fit : u.length = k+2) (fit' : v.length = k+2) :
    Earlier op x ((word u.reverse).eval op x) ((word v.reverse).eval op x) ↔ Before u v := by
  have ok := (separate_iff ld ret k).mp ((singlePair ld ret k).mpr pair)
  rw [cyclicReturns ld ret] at ok
  obtain ⟨s,c,cyc,rfl,_⟩ := Orbit.make ret
  obtain ⟨a,_⟩ := Orbit.restrict ld cyc
  obtain ⟨d,_,rfl⟩ := Cyclic.binary a
  have live : Live (k+2) d := fun z ↦
    ok ((cycleEq ld cyc (app (comb (k+2)) gen) gen).mpr ((restore ..).mpr z))
  rw [← dictionary live fit fit']
  obtain ⟨_,hit,first⟩ := visit ld cyc u.reverse
  obtain ⟨_,hit',first'⟩ := visit ld cyc v.reverse
  constructor
  · rintro ⟨i,h,no⟩
    have := first i h
    have delay : i < position d v.reverse - 1 :=
      Nat.lt_of_not_ge fun le ↦ no _ le hit'
    omega
  · intro lt
    refine ⟨_,hit,fun j le e ↦ ?_⟩
    have := first' j e
    have := (visit ld cyc u.reverse).1
    omega

end Period32.Power.Spine
