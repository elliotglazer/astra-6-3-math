import Period32.Spines

/-! Compare all mixed combs by ordinary integers, without evaluating a Laver table. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm

/-- Starting at 1, multiply by B when attaching x on the left, and add 1
when attaching it on the right. The outermost step is at the head. -/
def key (B : Nat) : List Bool → Nat
  | [] => 1
  | true :: u => B * key B u
  | false :: u => key B u + 1

variable {B n d : Nat} {u v : List Bool}

private theorem keyPos (base : 1 < B) (u : List Bool) : 0 < key B u := by
  induction u with
  | nil => exact Nat.one_pos
  | cons side u ih =>
    cases side with
    | false => exact Nat.succ_pos _
    | true => exact Nat.mul_pos (by omega) ih

private theorem digit (base : 1 < B) (u : List Bool) : key B u % B ≤ u.length+1 := by
  induction u with
  | nil => simp [key,Nat.mod_eq_of_lt base]
  | cons side u ih =>
    cases side with
    | true => simp [key]
    | false =>
      rw [key,List.length_cons,← Nat.mod_add_mod]
      exact (Nat.mod_le ..).trans (by omega)

private theorem keyGap (fit : u.length + 2 < B) (h : key B u < key B (true::v)) :
    key B u + 1 < key B (true::v) := by
  apply Nat.lt_of_le_of_ne (Nat.succ_le_of_lt h)
  intro e
  have z := congrArg (· % B) e
  have r := digit (B:=B) (by omega) u
  change (key B u + 1) % B = _ at z
  rw [key,Nat.mul_mod_right,← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega :
    key B u % B + 1 < B)] at z
  omega

private def MatchOrder (d B : Nat) (u v : List Bool) :=
  (val d (word u) < val d (word v) ∧ key B u < key B v) ∨
  u = v ∨ (val d (word v) < val d (word u) ∧ key B v < key B u)

private theorem swap (h : MatchOrder d B u v) : MatchOrder d B v u := by
  rcases h with h|h|h
  · exact .inr (.inr h)
  · exact .inr (.inl h.symm)
  · exact .inl h

private theorem empty (live : Live n d) (base : n < B) (side : Bool)
    (fit : v.length + 2 ≤ n) : MatchOrder d B [] (side::v) := by
  have dep : Live (v.length + 2) d :=
    live.protect ((comb_depth _).le.trans fit)
  have low := (Initial.extrema dep (shape (side::v)).2).1
  have two : val d (word []) = 2 := Initial.value live (i:=1) (by omega)
  refine .inl ⟨by omega,?_⟩
  have h := keyPos (B:=B) (by omega) v
  cases side with
  | true =>
    have := Nat.mul_le_mul_left B h
    rw [Nat.mul_one] at this
    change 1 < B * key B v
    omega
  | false => exact Nat.succ_lt_succ h

private theorem cross (live : Live n d) (base : n < B) (fit : u.length + 2 ≤ n)
    (h : MatchOrder d B u (true::v)) : MatchOrder d B (false::u) (true::v) := by
  have r : val d (word (false::u)) = val d (word u)+1 :=
    succValue live (a:=word u) (by rw [depth,depth,(shape _).1]; omega)
  have k : key B (false::u) = key B u + 1 := rfl
  rcases h with ⟨less,lt⟩|eq|⟨less,lt⟩
  · have e : val d (word (true::v)) = (tables d).mul 1 (val d (word v)) :=
      congrArg (fun z ↦ (tables d).mul z (val d (word v))) live.gen
    rw [e] at less
    exact .inl ⟨by rw [r,e]; exact (spacing live fit less).1,keyGap (by omega) lt⟩
  · subst u
    exact .inr (.inr ⟨by omega,by omega⟩)
  · exact .inr (.inr ⟨by omega,by omega⟩)

private theorem left (live : Live (n+1) d) (base : n+1 < B)
    (fit : u.length + 1 ≤ n) (fit' : v.length + 1 ≤ n)
    (h : ∀ e, Live n e → MatchOrder e B u v) :
    MatchOrder d B (true::u) (true::v) := by
  obtain ⟨e,le,small,hp⟩ := Initial.scale live (a:=gen) (Nat.zero_le _)
  have lift {s t : List Bool} (f : s.length+1 ≤ n)
      (lt : val e (word s) < val e (word t)) :
      val d (word (true::s)) < val d (word (true::t)) := by
    have red (w : List Bool) : val d (word (true::w)) =
        (tables d).mul (val d gen) (val e (word w)) := by
      change (tables d).mul (val d gen) (val d (word w)) = _
      rw [(tables d).reduce_period hp.2.1 (val d (word w)),
        show val d (word w) % 2^e = val e (word w) from tableEval_project tables le _]
    rw [red,red]
    exact (tables d).firstZero_strict hp
      (Nat.pos_of_ne_zero (small.protect ((shape s).1.le.trans f))) lt (tableEval_lt ..)
  rcases h e small with ⟨l,k⟩|eq|⟨l,k⟩
  · exact .inl ⟨lift fit l,Nat.mul_lt_mul_of_pos_left k (by omega : 0 < B)⟩
  · exact .inr (.inl (congrArg (List.cons true) eq))
  · exact .inr (.inr ⟨lift fit' l,Nat.mul_lt_mul_of_pos_left k (by omega : 0 < B)⟩)

private theorem matchOrder (budget : Nat) (live : Live n d) (base : n < B)
    (fit : u.length+1 ≤ n) (fit' : v.length+1 ≤ n)
    (cost : u.length+v.length ≤ budget) : MatchOrder d B u v := by
  induction budget generalizing d n u v with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),
        List.eq_nil_of_length_eq_zero (show v.length = 0 by omega)]
    exact .inr (.inl rfl)
  | succ budget ih =>
    match u, v with
    | [], [] => exact .inr (.inl rfl)
    | [], b::v => exact empty live base b fit'
    | a::u, [] => exact swap (empty live base a fit)
    | false::u, true::v =>
      simp only [List.length_cons] at fit cost
      exact cross live base fit (ih live base (by omega) fit' (by simp; omega))
    | true::u, false::v =>
      simp only [List.length_cons] at fit' cost
      exact swap (cross live base fit' (swap (ih live base fit (by omega) (by simp; omega))))
    | true::u, true::v =>
      simp only [List.length_cons] at fit fit' cost
      cases n with
      | zero => omega
      | succ n =>
        exact left live base (by omega) (by omega) fun _ h ↦
          ih h (by omega) (by omega) (by omega) (by omega)
    | false::u, false::v =>
      simp only [List.length_cons] at fit fit' cost
      have shift (w : List Bool) (f : w.length+2 ≤ n) :
          val d (word (false::w)) = val d (word w)+1 :=
        succValue live (a:=word w) (by rw [depth,depth,(shape _).1]; omega)
      rcases ih (u:=u) (v:=v) live base (by omega) (by omega) (by omega) with ⟨l,k⟩|e|⟨l,k⟩
      · exact .inl ⟨by rw [shift u fit,shift v fit']; omega,Nat.succ_lt_succ k⟩
      · exact .inr (.inl (congrArg (List.cons false) e))
      · exact .inr (.inr ⟨by rw [shift u fit,shift v fit']; omega,Nat.succ_lt_succ k⟩)

theorem order (live : Live n d) (base : n < B)
    (fit : u.length+1 ≤ n) (fit' : v.length+1 ≤ n) :
    (val d (word u) < val d (word v) ↔ key B u < key B v) ∧
    (val d (word u) = val d (word v) ↔ u = v) := by
  rcases matchOrder _ live base fit fit' le_rfl with ⟨l,k⟩|e|⟨l,k⟩
  · exact ⟨iff_of_true l k,iff_of_false l.ne (fun e ↦ by rw [e] at l; omega)⟩
  · subst u; simp
  · exact ⟨iff_of_false l.not_gt k.not_gt,iff_of_false l.ne' (fun e ↦ by rw [e] at l; omega)⟩

end Period32.Power.Spine
