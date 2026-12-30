import Period32.SixtyFive

/-! First crossings for simultaneous tests interleave strictly with
the crossings for single levels. No assumption of unboundedness. -/
namespace Period32.Power.Spine
open Q5Bounds LDTerm FiniteTable

variable {n h d m r s : Nat}

/-- The first table exponent separating all words through h choices. -/
def FirstThrough (h r : Nat) := ∀ d, Distinct h d ↔ r ≤ d

theorem Distinct.first (test : Distinct h d) : ∃ r ≤ d, FirstThrough h r := by
  classical
  have some : ∃ i, Distinct h i := ⟨_,test⟩
  exact ⟨Nat.find some,Nat.find_min' some test,
    fun _ ↦ ⟨Nat.find_min' some,fun le ↦ (Nat.find_spec some).up le⟩⟩

theorem FirstThrough.sizes (first : FirstThrough h r) : AllSize h m ↔ 2^r ≤ m := by
  constructor
  · intro test
    obtain ⟨d,ok,le⟩ := test.cycle
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ((first d).mp ok)).trans le
  · intro le
    exact ((first r).mpr le_rfl).realize.enlarge le

theorem FirstThrough.term (first : FirstThrough (n+2) r) (d : Nat) :
    val d (defect (comb (n+1))) ≠ 0 ↔ r ≤ d :=
  simultaneous.symm.trans (first d)

/-- The single row immediately following u_(n+1) must have period at
least the minimum table size in which u_(n+1) survives. -/
theorem onePeriod (prev : Chain (n+1) s) :
    Distinct (n+2) d ↔ 2^s ≤ period d (val d (app (comb (n+1)) gen)) := by
  let a := val d (app (comb (n+1)) gen)
  obtain ⟨e,le,hp⟩ := period_is_power_two tables d a _ (period_spec d a)
  rw [simultaneous]
  change (tables d).mul a (val d (comb (n+1))) ≠ 0 ↔ 2^s ≤ period d a
  rw [ne_eq,firstZero_iff_mod _ (period_spec d a),hp,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    show val d (comb (n+1)) % 2^e = val e (comb (n+1)) from tableEval_project tables le _]
  exact prev.live_iff e

theorem period31 : Distinct 4 d ↔ 32 ≤ period d (successorRow d) := by
  have start : Live 3 5 := (third 5).mpr le_rfl
  obtain ⟨s,le,p⟩ := start.chain
  have eq : s = 5 := le_antisymm le ((third s).mp ((p.live_iff s).mpr le_rfl))
  subst s
  exact onePeriod (n:=2) p

/-- Once the next single level separates, the simultaneous test already
passed one table exponent earlier. -/
theorem beforeNext (live : Live (n+3) d) : Distinct (n+2) (d-1) := by
  let w := comb (n+1)
  have low : cut d w < cut d (comb (n+2)) := nextCut live.down.down
  have top : act tables d (val d (app w gen)) (cut d (comb (n+2))) =
      cut d (comb (n+3)) := by
    exact cut_comb (a:=app w gen) (by simp [w,depth,comb_depth])
  have vis : cut d (comb (n+3)) < d := (cut_live le_rfl).mpr live
  have strict := act_strict_below_cap tables d (val d (app w gen)) _ _ low (top ▸ vis)
  rw [top] at strict
  apply simultaneous.mpr
  apply (cut_live (Nat.sub_le d 1)).mp
  rw [defect,cut_app]
  change act tables d (val d (app w gen)) (cut d w) < _
  omega

theorem interleave (next : Chain (n+3) s) :
    ∃ t r, Chain (n+2) t ∧ FirstThrough (n+2) r ∧ t < r ∧ r < s := by
  have live := (next.live_iff s).mpr le_rfl
  obtain ⟨r,le,p⟩ := (beforeNext live).first
  have here := (p r).mpr le_rfl
  obtain ⟨t,lt,c⟩ := here.earlier.chain
  have := depthBound live
  have := depthBound (defectLive (simultaneous.mp here))
  exact ⟨t,r,c,p,by omega,by omega⟩

private theorem readCut {t : LDTerm} (vis : val d t ≠ 0) :
    ∀ i, val i t ≠ 0 ↔ cut d t + 1 ≤ i := by
  intro i
  rcases le_total i d with le|le
  · exact (cut_live le).symm
  · exact iff_of_true (persists le vis) (((cut_live le_rfl).mpr vis).trans_le le)

/-- Each simultaneous crossing forces a crossing at the previous
simultaneous index, with at least the spacing of the two single levels
still to go. All the indicated indices are obtained from the example. -/
theorem forcedGap (test : Distinct (n+3) d) :
    ∃ a b r q, Chain (n+2) a ∧ Chain (n+3) b ∧ FirstThrough (n+2) r ∧
      (∀ i, q ≤ i ↔ 2^r ≤ period i 1) ∧ a < b ∧ q + (b-a) ≤ d := by
  have nz := simultaneous.mp test
  have live := defectLive nz
  have gap := defectGap nz
  have vis := (cut_live le_rfl).mpr nz
  obtain ⟨a,_,pa⟩ := live.down.chain
  obtain ⟨b,_,pb⟩ := live.chain
  have eq (h k : Nat) (hk : Chain h k) (ok : Live h d) : k = cut d (comb h)+1 :=
    le_antisymm ((hk.live_iff _).mp ((readCut ok _).mpr le_rfl))
      ((readCut ok _).mp ((hk.live_iff k).mpr le_rfl))
  have ha := eq _ _ pa live.down
  have hb := eq _ _ pb live
  change a = cut d (comb (n+2)) + 1 at ha
  change b = cut d (comb (n+3)) + 1 at hb
  have lt := nextCut live.down
  let t := defect (comb (n+1))
  have prev : val d t ≠ 0 := by
    obtain ⟨e,le,hp⟩ := period_is_power_two tables d 1 _ (period_spec d 1)
    exact persists le (simultaneous.mp (test.down hp))
  have first : FirstThrough (n+2) (cut d t + 1) :=
    fun i ↦ simultaneous.trans (readCut prev i)
  rw [cut_left] at gap
  change act tables d 1 (cut d t) + (cut d (comb (n+3)) - cut d (comb (n+2))) ≤
    cut d (defect (comb (n+2))) at gap
  change cut d (defect (comb (n+2))) < d at vis
  change cut d (comb (n+2)) < cut d (comb (n+3)) at lt
  have early : act tables d 1 (cut d t) < d := by omega
  refine ⟨a,b,_,_,pa,pb,first,firstAt early,?_,?_⟩ <;> omega

/-- If q(q(5)) exists, the 31-word problem has an exact minimum
strictly between the two named thresholds. -/
theorem thirtyOneWindow {p b : Nat}
    (five : ∀ i, p ≤ i ↔ 2^5 ≤ period i 1)
    (next : ∀ i, b ≤ i ↔ 2^p ≤ period i 1) :
    ∃ q r, (∀ i, q ≤ i ↔ 2^65 ≤ period i 1) ∧ FirstThrough 4 r ∧
      (∀ m, AllSize 4 m ↔ 2^r ≤ m) ∧ 9 < p ∧ q + (p-9) ≤ r ∧ r < b := by
  have base : Live 3 5 := (third 5).mpr le_rfl
  obtain ⟨t,le,c⟩ := base.chain
  have eq : t = 5 := le_antisymm le ((third t).mp ((c.live_iff t).mpr le_rfl))
  subst t
  have chain : Chain 5 b := .step (.step c five) next
  obtain ⟨_,r,_,first,_,lt⟩ := interleave (n:=2) chain
  obtain ⟨a,_,q,h,_,cross,big,_,gap⟩ := thirtyOneBound ((first r).mpr le_rfl)
  have same : p = a := le_antisymm ((five a).mpr ((h a).mp le_rfl))
    ((h p).mpr ((five p).mp le_rfl))
  subst a
  exact ⟨q,r,cross,first,fun _ ↦ first.sizes,big,gap,lt⟩

end Period32.Power.Spine
