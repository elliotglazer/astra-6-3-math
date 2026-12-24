import Period32.Score

/-! Cross-level coincidences between mixed combs. Removing common final
left attachments leaves one of just two shapes. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm
open private keyGap keyPos from Period32.SpineOrder

/-- The next score ending in a left attachment. Lists store the last
attachment at the head. Strip the final run of right attachments, then
insert R immediately before the last L, or use L if none remains. -/
def nextLeft : List Bool → List Bool
  | [] => [true]
  | true :: u => true :: false :: u
  | false :: u => nextLeft u

variable {n B d : Nat} {u v : List Bool}

private theorem nextLength (u : List Bool) : (nextLeft u).length ≤ u.length+1 := by
  induction u with
  | nil => decide
  | cons b u ih => cases b <;> simp only [nextLeft,List.length_cons] <;> omega

private theorem leftHead (u : List Bool) : ∃ w, nextLeft u = true :: w := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons b u ih =>
    cases b
    · exact ih
    · exact ⟨_,rfl⟩

private theorem nextGreater (base : u.length+1 < B) :
    key B u < key B (nextLeft u) := by
  induction u with
  | nil => simpa [key,nextLeft] using base
  | cons b u ih =>
    rw [List.length_cons] at base
    cases b with
    | false =>
      obtain ⟨w,eq⟩ := leftHead u
      have lt := ih (by omega)
      rw [eq] at lt
      rw [nextLeft,eq]
      exact keyGap base lt
    | true =>
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (key B u)) (by omega : 0 < B)

private theorem nextLeast (base : 1 < B) (lt : key B u < key B (true :: v)) :
    key B (nextLeft u) ≤ key B (true :: v) := by
  induction u with
  | nil => exact Nat.mul_le_mul_left B (keyPos base v)
  | cons b u ih =>
    cases b with
    | false => exact ih ((Nat.lt_succ_self _).trans lt)
    | true =>
      rw [key,key] at lt
      exact Nat.mul_le_mul_left B (Nat.lt_of_mul_lt_mul_left lt)

private theorem mixedTie (live : Live n d) (len : u.length + 1 = n)
    (short : v.length + 1 < n)
    (eq : val d (word (false :: u)) = val d (word (true :: v))) :
    nextLeft u = true :: v := by
  let B := n+2
  have base : n+1 < B := Nat.lt_succ_self _
  have lu : (false::u).length = n := len
  have lv : (true::v).length < n := short
  have hit := position_eq.mpr eq
  have l := (score live base lu.le lv.le).mpr (.inr ⟨hit,lu,lv⟩)
  have hi : key B (nextLeft u) ≤ key B (true::v) := nextLeast (u:=false::u) (by omega) l
  have bound : (nextLeft u).length ≤ n := (nextLength _).trans len.le
  have low : key B (false::u) < key B (nextLeft u) :=
    nextGreater (by rw [lu]; exact base)
  have h := (score live base lu.le bound).mp low
  have same : position d (nextLeft u) = position d (true::v) := by
    have smaller : position d (nextLeft u) ≤ position d (true::v) := by
      by_contra! gt
      exact hi.not_gt ((score live base lv.le bound).mpr (.inl gt))
    unfold Ahead at h
    omega
  have inner : (nextLeft u).length < n := by unfold Ahead at h; omega
  exact (order live (Nat.lt_succ_self n) inner lv).2.mp (position_eq.mp same)

open private rightValue from Period32.Boundary
open private skip from Period32.Spines

/-- Along a mixed comb a successor strictly decreases column 2, as long
as both column entries fit. In the projected row the input is at least 3. -/
theorem strictStep (live : Live (n+1) d) (fit : u.length + 2 ≤ n) :
    (tables d).mul (val d (word (false::u))) 2 < (tables d).mul (val d (word u)) 2 := by
  have dep : (word (false::u)).depth ≤ n := (shape _).1.le.trans fit
  obtain ⟨e,le,small,hp⟩ := Initial.scale live dep
  have gt : 2 < val e (word (false::u)) := by
    rw [rightValue small (by omega)]
    have nz := small.protect (a:=word u) ((shape _).1.le.trans (by omega))
    have ne : val e (word u) ≠ 1 := by
      intro eq
      have h := Initial.recognize small (t:=word u) (i:=0)
        ((shape _).1.le.trans (by omega)) (Nat.zero_le _)
        (by rw [Initial.value small (Nat.zero_le _)]; exact eq)
      have := (shape u).1
      rw [h,numeral_depth] at this
      omega
    omega
  have mul : (tables d).mul (val d (word u)) 1 = val d (word (false::u)) := by
    change _ = (tables d).mul (val d (word u)) (val d gen)
    rw [live.gen]
  rw [(tables d).row_recurrence (val d (word u)) 1,mul,← rightValue live (u:=u) (by omega),
    (tables d).reduce_period hp.2.1 (val d (word (false::u))),
    show val d (word (false::u)) % 2^e = val e (word (false::u)) from
      tableEval_project tables le _]
  exact (tables d).firstZero_strict hp (by decide) gt (tableEval_lt ..)

/-- Three consecutive R's cannot land on any first-row entry. -/
theorem threeRight (live : Live n d) (fit : u.length + 3 ≤ n) :
    val d (word (false::false::false::u)) ≠ val d (word (true::v)) := by
  cases n with
  | zero => omega
  | succ n =>
    intro hit
    rw [leftRow live] at hit
    have step := strictStep live (u:=u) (by omega)
    have dep : (app (word (false::u)) (comb 1)).depth ≤ n+1 := by
      rw [depth,comb_depth,(shape _).1,List.length_cons]
      omega
    have nz := live.protect dep
    change (tables d).mul (val d (word (false::u))) (val d (comb 1)) ≠ 0 at nz
    have two : val d (comb 1) = 2 := Initial.value live (i:=1) (by omega)
    rw [two] at nz
    have gap := skip (v:=val d (word (false::u))) (tableEval_lt ..) nz
    rw [rightValue live (by simp; omega),rightValue live (by simp; omega)] at hit
    have h := rightValue live (u:=u) (by omega)
    have bound := (spacing live (by omega : u.length+2 ≤ n+1)
      (j:=val d (word v)) (by omega)).2
    omega

/-- Remove any common final L's. Only RR versus L and pLRR versus pRL
can remain, with p an arbitrary initial segment. -/
inductive TieShape : List Bool → List Bool → Prop
  | rights : TieShape [false,false] [true]
  | exchange (p : List Bool) : TieShape (false::false::true::p) (true::false::p)
  | left {a b : List Bool} : TieShape a b → TieShape (true::a) (true::b)

theorem TieShape.adjacent (h : TieShape u v) : u.length = v.length + 1 := by
  induction h with
  | rights => rfl
  | exchange => rfl
  | left _ ih => exact congrArg Nat.succ ih

private theorem forced (live : Live n d) (len : u.length + 1 = n)
    (short : v.length + 1 < n)
    (eq : val d (word (false :: u)) = val d (word (true :: v))) :
    TieShape (false :: u) (true :: v) := by
  have next := mixedTie live len short eq
  have lt : (nextLeft u).length < u.length+1 := by rw [next,len]; exact short
  cases u with
  | nil => simp [nextLeft] at lt
  | cons b u =>
    cases b with
    | true => simp [nextLeft] at lt
    | false =>
      rw [← next]
      cases u with
      | nil => exact .rights
      | cons b u =>
        cases b with
        | true => exact .exchange u
        | false => exact (threeRight live (by simpa using len.le) eq).elim

/-- All cross-level collisions have one of two forms. -/
theorem tieShape (live : Live n d) (len : u.length ≤ n) (short : v.length < u.length)
    (eq : val d (word u) = val d (word v)) :
    u.length = n ∧ TieShape u v := by
  have last : u.length = n := by
    by_contra h
    have := (order live (Nat.lt_succ_self n) (u:=u) (v:=v)
      (by omega) (by omega)).2.mp eq
    subst v
    omega
  refine ⟨last,?_⟩
  clear len
  induction n generalizing d u v with
  | zero => omega
  | succ n ih =>
    cases v with
    | nil =>
      have recg := Initial.recognize live (t:=word u) (i:=1)
        (by rw [(shape _).1,last]) (by omega) eq
      have dep := (shape u).1
      rw [recg,numeral_depth] at dep
      omega
    | cons b v =>
      rw [List.length_cons] at short
      cases b with
      | false =>
        have step : val d (word (false::v)) = val d (word v)+1 :=
          succValue live (a:=word v) (by rw [depth,(shape _).1,depth]; omega)
        exact (notAfter live last (by omega : v.length+2 ≤ n+1) (eq.trans step)).elim
      | true =>
        cases u with
        | nil => simp at last
        | cons b u =>
          rw [List.length_cons] at short last
          cases b with
          | false =>
            exact forced live last (by omega) eq
          | true =>
            obtain ⟨e,small,same⟩ := descend live (a:=gen) (b:=word u) (c:=word v)
              (Nat.zero_le _) eq
            exact .left (ih small (by omega) same (by omega))

end Period32.Power.Spine
