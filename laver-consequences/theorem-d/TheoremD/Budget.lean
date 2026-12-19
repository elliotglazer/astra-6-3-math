import TheoremD.Iteration

/-! The full interval of arguments in Theorem D. All grids are in the original table. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower Q5.Lower.Hierarchy

variable {A : BinaryFamily} {m a b c d i : Nat}

/-- The first three links give enough room even at the top of the argument range. -/
theorem bootstrap (hm : PeriodAtLeast32 (A m)) (large : 2048 ≤ d)
    (line : Lined A m 0 d 1 a) (endpt : a ≤ theta A m 5)
    (range : i ≤ 2^d - 2) : Seed A m (theta A m 6) (room i) := by
  obtain ⟨u, _, u0, u1, u5⟩ := entrance_actor A m hm
  have live : theta A m 6 < m := (fanSeed A m hm).points.below (i := 6) (by decide)
  have top := (act_mono A m u endpt).trans_eq u5
  have path := line.map u (top.trans_lt live)
  rw [u0, u1] at path
  generalize hz : act A m u a = z at path top
  generalize hd : d = len at path
  cases path with
  | nil => omega
  | cons e s1 r1 t1 lt1 rest =>
    have l1 : Link A m (theta A m 5) _ e :=
      ⟨s1,r1,t1,le_rfl,rest.endpoints.1.trans_lt rest.endpoints.2⟩
    have g := l1.carry hm line endpt
    cases rest with
    | nil => omega
    | cons f s2 r2 t2 lt2 rest =>
      have l2 : Link A m _ _ f := ⟨s2,r2,t2,lt1.le,rest.endpoints.1.trans_lt rest.endpoints.2⟩
      obtain ⟨n, hn, mid⟩ := l2.jump hm g (by omega)
      have bound : d + 4 ≤ n - 3 := by
        have h := stretch (by omega : 20 ≤ d-3)
        omega
      cases rest with
      | nil => omega
      | cons v s3 r3 t3 _ rest =>
        have l3 : Link A m _ _ v :=
          ⟨s3,r3,t3,(lt1.trans lt2).le,rest.endpoints.1.trans_lt rest.endpoints.2⟩
        obtain ⟨k, hk, seed⟩ := l3.jump hm mid (by omega)
        have enough := Nat.pow_le_pow_right (by decide : 0 < 2) bound
        rw [Nat.pow_add] at enough
        have growth := stretch (by omega : 20 ≤ d)
        exact (seed.raise (rest.endpoints.1.trans top)).trim (by unfold room; omega)

/-- Apply the two successors from any sufficiently long root-zero line. -/
theorem fund (hm : PeriodAtLeast32 (A m)) (large : 2048 ≤ d)
    (line : Lined A m 0 d 1 a) (endpt : a ≤ theta A m 5) (range : i ≤ 2^d - 2) :
    Seed A m (theta A m 7) (bill (max allowance (second i))) := by
  have seed := bootstrap hm large line endpt range
  obtain ⟨w, w0, w1, w5⟩ := outerRow hm
  let s := fanSeed A m hm
  have live : theta A m 7 < m := s.points.below (i := 7) (by decide)
  have top := (act_mono A m w endpt).trans w5.le
  have path := line.map w (top.trans_lt live)
  rw [w0, w1] at path
  obtain ⟨u, _, u0, u1, u5⟩ := entrance_actor A m hm
  have lt : theta A m 5 < theta A m 6 := (higherData A m hm).five_lt_six
  have start : Path A m 4 1 (theta A m 5) (theta A m 6) :=
    .cons u u0 u1 u5 lt (.nil (s.points.below (i := 6) (by decide)))
  have high : 4 < theta A m 5 := s.points.strict (i := 3) (j := 5) (by decide) (by decide)
  have steps := amplifyTail (k := 0) start
    (.nil (path.endpoints.1.trans_lt path.endpoints.2)) path high
  rw [Nat.one_mul] at steps
  have fit : i+1 ≤ 2^d-1 := by have := stretch (by omega : 20 ≤ d); omega
  exact (outer hm steps lt.le seed fit).2.raise top

/-- The paper's small starting line is already much longer than 2048. -/
def basicLength := grow^[4] 2

theorem grow_le (n : Nat) : n ≤ grow n :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem basic_large : 2048 ≤ basicLength := by
  have step (k x : Nat) : grow^[k] x ≤ grow^[k+1] x := by
    rw [Function.iterate_succ_apply']
    exact grow_le _
  exact (show 2048 ≤ grow^[2] 2 by decide).trans ((step 2 2).trans (step 3 2))

def eligible (length i : Nat) := i ≤ 2^length - 2

theorem plainSeed (hm : PeriodAtLeast32 (A m)) (range : eligible basicLength i) :
    Seed A m (theta A m 7) (bill (max allowance (second i))) :=
  fund (i := i) hm basic_large (initial hm) le_rfl range

end TheoremD
