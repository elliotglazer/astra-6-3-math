import Period32.SpineOrder

/-! The last extra level. A mixed comb one level beyond the surviving
depth cannot hit the successor of a strictly shorter interior word. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable
open private evenRow room from Period32.Returns

variable {n d e i j : Nat} {u v : List Bool}

theorem leftRow (live : Live n d) (u : List Bool) :
    val d (word (true::u)) = (tables d).mul 1 (val d (word u)) :=
  congrArg (fun y ↦ (tables d).mul y (val d (word u))) live.gen

theorem leftProject (live : Live n d) (le : e ≤ d)
    (hp : (tables d).FirstZero 1 (2^e)) (u : List Bool) :
    val d (word (true::u)) = (tables d).mul 1 (val e (word u)) := by
  rw [leftRow live,(tables d).reduce_period hp.2.1]
  exact congrArg ((tables d).mul 1) (tableEval_project tables le _)

theorem rowLevel (live : Live (n+1) d) :
    ∃ e ≤ d, Live n e ∧ (tables d).FirstZero 1 (2^e) := by
  obtain ⟨e,le,nz,hp⟩ := Initial.scale live (a:=gen) (Nat.zero_le _)
  rw [live.gen] at hp
  exact ⟨e,le,nz,hp⟩

private theorem rightValue (live : Live n d) (fit : u.length+1 ≤ n) :
    val d (word (false::u)) = val d (word u) + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    have lt := room live ((shape u).2.le.trans fit)
    change (tables d).mul (val d (word u)) (val d gen) = _
    rw [live.gen,mul_one,Nat.mod_eq_of_lt lt]

/-- Even on the boundary, a word cannot be the successor of a word
whose depth is strictly below the surviving depth. -/
theorem notAfter (live : Live n d) (len : v.length = n) (fit : u.length + 2 ≤ n) :
    val d (word v) ≠ val d (word u)+1 := by
  intro eq
  cases v with
  | nil => simp at len; omega
  | cons side v =>
    rw [List.length_cons] at len
    cases side with
    | true =>
      rw [leftRow live] at eq
      have := (spacing live fit (j:=val d (word v)) (by omega)).1
      omega
    | false =>
      rw [rightValue live len.le] at eq
      have h := (order live (Nat.lt_succ_self n) len.le
        (show u.length+1 ≤ n by omega)).2.mp (Nat.succ.inj eq)
      subst v
      omega

/-- If the value lies between two consecutive positive first-row entries,
peel off final right attachments to identify the earlier column. -/
private theorem interval (live : Live (n+1) d) (small : Live n e) (le : e ≤ d)
    (hp : (tables d).FirstZero 1 (2^e)) (fit : u.length + 2 ≤ n+1)
    (pos : 0 < i) (upper : i+1 < 2^e)
    (lo : (tables d).mul 1 i ≤ val d (word u))
    (hi : val d (word u) < (tables d).mul 1 (i+1)) :
    i = 1 ∨ ∃ w, w.length+2 ≤ n ∧ i = val e (word w) := by
  have atStart (k : Nat) (nz : 0 < k) (lt : k < 2^e)
      (low : (tables d).mul 1 i ≤ (tables d).mul 1 k)
      (high : (tables d).mul 1 k < (tables d).mul 1 (i+1)) : i = k := by
    rcases Nat.lt_trichotomy i k with l|eq|g
    · have h : i+1 < k := Nat.lt_of_le_of_ne l (by intro same; rw [same] at high; omega)
      exact (high.not_ge ((tables d).firstZero_strict hp (by omega) h lt).le).elim
    · exact eq
    · exact (low.not_gt ((tables d).firstZero_strict hp nz g (by omega))).elim
  induction u with
  | nil =>
    left
    have h : val d (word []) = (tables d).mul 1 1 := by
      change (tables d).mul (val d gen) (val d gen) = _
      rw [live.gen]
    rw [h] at lo hi
    exact atStart _ (by decide) small.above lo hi
  | cons side u ih =>
    rw [List.length_cons] at fit
    cases side with
    | true =>
      rw [leftProject live le hp] at lo hi
      have nz := small.protect ((shape u).1.le.trans (by omega))
      exact .inr ⟨u,by omega,atStart _ (Nat.pos_of_ne_zero nz) (tableEval_lt ..) lo hi⟩
    | false =>
      rw [rightValue live (by omega)] at lo hi
      apply ih (by omega) _ (by omega)
      by_contra! h
      have := (spacing live (by omega : u.length + 2 ≤ n+1) h).1
      omega

open private skip from Period32.Spines

private theorem opposite (live : Live (n+1) d) (len : v.length = n) (fit : u.length = n) :
    val d (word (false::u)) ≠ val d (word (true::v)) := by
  intro eq
  rw [rightValue live (by omega)] at eq
  have pos : 0 < d := Nat.zero_lt_of_lt (depthBound live)
  have ev : val d (word (true::v)) % 2 = 0 := evenRow pos _
  cases u with
  | nil =>
    have even : val d (word []) % 2 = 0 := evenRow pos gen
    omega
  | cons side u =>
    rw [List.length_cons] at fit
    cases side with
    | true =>
      have even : val d (word (true::u)) % 2 = 0 := evenRow pos _
      omega
    | false =>
      obtain ⟨e,le,small,hp⟩ := rowLevel live
      rw [rightValue live (by omega),leftProject live le hp] at eq
      have upper : val e (word v) < 2^e := tableEval_lt ..
      have nz := live.protect (a:=word u) (by rw [(shape _).1]; omega)
      have jbig : 1 < val e (word v) := by
        by_contra! h
        rcases (show val e (word v) = 0 ∨ val e (word v) = 1 by omega) with h|h
        · rw [h,mul_zero] at eq; omega
        · rw [h,mul_one] at eq
          have := Nat.mod_le (1+1) (2^d)
          omega
      let i := val e (word v)-1
      have j : val e (word v) = i+1 := by unfold i; omega
      rw [j] at eq upper
      have lo : (tables d).mul 1 i ≤ val d (word u) := by
        have step : (tables d).mul 1 (i+1) =
            (tables d).mul ((tables d).mul 1 i) 2 := (tables d).row_recurrence 1 i
        rw [step] at eq
        have h := skip (v:=(tables d).mul 1 i) ((tables d).mul_lt ..) (by omega)
        omega
      rcases interval live small le hp (by omega : u.length + 2 ≤ n+1)
          (show 0 < i by omega) upper lo (by omega) with one|⟨w,bound,same⟩
      · have smallTree := Initial.recognize small (t:=word v)
          (by rw [(shape _).1]; omega) (show 1 ≤ n by omega)
          (by rw [Initial.value small (by omega)]; omega)
        have dep := (shape v).1
        rw [smallTree,numeral_depth] at dep
        omega
      · exact notAfter small len bound (by omega)

/-- At any one fixed level n there is room for one additional layer
beyond the simultaneous ordering theorem. -/
theorem levelInjective (live : Live n d) (hu : u.length = n) (hv : v.length = n)
    (eq : val d (word u) = val d (word v)) : u = v := by
  induction n generalizing d u v with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hu,List.eq_nil_of_length_eq_zero hv]
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.length_cons,Nat.succ.injEq] at hu hv
        cases a <;> cases b
        · rw [rightValue live (by omega),rightValue live (by omega)] at eq
          exact congrArg (List.cons false)
            ((order live (Nat.lt_succ_self _) (u:=u) (v:=v) (by omega) (by omega)).2.mp
              (Nat.succ.inj eq))
        · exact (opposite live hv hu eq).elim
        · exact (opposite live hu hv eq.symm).elim
        · obtain ⟨e,small,he⟩ := descend live (a:=gen) (b:=word u) (c:=word v)
            (Nat.zero_le _) eq
          exact congrArg (List.cons true) (ih small hu hv he)

end Period32.Power.Spine
