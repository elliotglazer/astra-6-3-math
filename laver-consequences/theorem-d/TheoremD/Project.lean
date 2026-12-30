import TheoremD.Ceiling

/-! Project just before the last lift. The projected order needs only LiftRows and
LiftPrecision, which can both be read strictly below the original cap. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower

variable {A : BinaryFamily} {m c n s a i y : Nat}

theorem readAct (cm : c ≤ m) (h : act A m a i = y) (small : y < c) :
    act A c a i = y := by
  have same (j) (hj : j ≤ c) : j ≤ act A c a i ↔ j ≤ y := by
    rw [← h, le_act_iff A c a i j hj, le_act_iff A m a i j (hj.trans cm)]
  exact le_antisymm ((same _ (act_le ..)).mp le_rfl) ((same y small.le).mpr le_rfl)

theorem readSig (cm : c ≤ m) (h : signature m a = y) (small : y < c) :
    signature c a = y := by
  have same (j) (hj : j ≤ c) : j ≤ signature c a ↔ j ≤ y := by
    rw [← h, le_signature c a j hj, le_signature m a j (hj.trans cm)]
  exact le_antisymm ((same _ (signature_le ..)).mp le_rfl) ((same y small.le).mpr le_rfl)

theorem projectGrid {x : Nat → Nat} (g : Grid A m n x) (cm : c ≤ m) (cap : x n < c) :
    Grid A c n x := by
  have small (i) (hi : i ≤ n) := (g.mono hi le_rfl).trans_lt cap
  refine ⟨g.strict, cap, ?_⟩
  intro i j k l ij jk kl ln
  obtain ⟨e, sig, u, v, w⟩ := g.four ij jk kl ln
  exact ⟨e, readSig cm sig (small i (by omega)), readAct cm u (small j (by omega)),
    readAct cm v (small k (by omega)), readAct cm w (small l ln)⟩

theorem projectRows (hm : PeriodAtLeast32 (A m)) (cm : c ≤ m) (big : act A m 9 3 < c) :
    LiftRows A c := by
  have l := liftRows hm
  have h := higherData A m hm
  have five : act A m 11 4 < c := h.five_lt_six.trans
    (h.six_lt_seven.trans ((upperWindowData A m hm).c_nu.trans big))
  have nine := l.lower
  have mu := l.mu_lt.trans five
  have sm := readAct cm (rfl : act A m 7 2 = _) mu
  have five' := readAct cm (rfl : act A m 11 4 = _) five
  have gt : 5 < act A c 13 2 := (le_act_iff A c 13 2 6 (by omega)).mpr
    ((le_act_iff A m 13 2 6 (by omega)).mp l.a132)
  refine ⟨by omega, readAct cm l.j0 ?_, readAct cm l.j1 ?_, readAct cm l.j2 ?_,
    readAct cm l.a30 ?_, readAct cm l.a31 ?_, readAct cm l.a32 ?_, readAct cm l.a83 ?_,
    readAct cm l.k0 ?_, readAct cm l.k1 ?_, (readAct cm l.k2 mu).trans sm.symm,
    readAct cm l.a130 ?_, gt, (readAct cm l.a134 mu).trans sm.symm,
    readAct cm l.a151 ?_, by omega, ?_⟩ <;> have := l.mu_lt <;> omega

theorem projectPrecision (hm : PeriodAtLeast32 (A m)) (cm : c ≤ m)
    (big : act A m 9 3 < c) : LiftPrecision A c := by
  obtain ⟨X, l, square, Xmu, agree, high, low⟩ := liftPrecision hm
  have h := higherData A m hm
  have mu := h.mu_lt_five.trans (h.five_lt_six.trans
    (h.six_lt_seven.trans ((upperWindowData A m hm).c_nu.trans big)))
  have sm := readAct cm (rfl : act A m 7 2 = _) mu
  have v := readAct cm (rfl : act A m 9 3 = _) big
  refine ⟨X, l, ?_, ?_, ?_, ?_, low.trans_eq v.symm⟩
  · rw [v]
    unfold congruent at square ⊢
    rw [Nat.min_eq_left (big.le.trans cm),
      (A m).comp_projection (A (act A m 9 3)) (Nat.pow_dvd_pow 2 (big.le.trans cm))] at square
    rw [Nat.min_eq_left big.le, (A c).comp_projection (A (act A m 9 3)) (Nat.pow_dvd_pow 2 big.le)]
    exact square
  · rw [sm, v]
    exact readAct cm Xmu big
  · have lt := low.trans big.le
    unfold congruent at agree ⊢
    rw [Nat.min_eq_left (lt.trans cm), (A m).projection (A l) (Nat.pow_dvd_pow 2 (lt.trans cm))]
      at agree
    rw [Nat.min_eq_left lt, (A c).projection (A l) (Nat.pow_dvd_pow 2 lt)]
    exact agree
  · exact (readAct cm rfl ((high.trans_le low).trans big)).trans_lt high

/-- The only use of the period condition is at m. Project the front grid and
the precision hypotheses, then invoke Goucher's lift at the smaller order. -/
theorem diagram (hm : PeriodAtLeast32 (A m)) (seed : Seed A m (theta A m 7) n)
    (lo : 2 ≤ s) (hi : s < n) : LiftData A (ceiling A m) n s := by
  obtain ⟨x, g, top⟩ := seed
  let R := scale A m
  let C := ceiling A m
  have r := scaleData hm
  have low := liftRows hm
  have ν := (upperWindowData A m hm).c_nu
  have seven : 4 < theta A m 7 :=
    (fanSeed A m hm).points.strict (i := 3) (j := 7) (by decide) (by decide)
  have live : C < m := by have := r.below; unfold C; omega
  have below {i} (lt : i < theta A m 7) : act A m R i < C :=
    act_strict_below_cap A m R _ _ lt live
  have big : act A m 9 3 < C := r.two.trans (below (by omega))
  have gt : 4 < act A m R 2 := seven.trans (ν.trans r.two)
  have pre := g.prepend (by omega) R r.zero r.one gt ((below top).trans live)
    low.j0 low.j1 low.j2
  obtain ⟨I, i0, i1, i2⟩ := g.interp (j := s-1) (k := n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at i2
  let H := (A m).mul R I
  have h0 : act A m H 0 = 0 := pushed_fixes_zero r.zero I
  have hν : act A m H (act A m 9 3) < C := by
    apply (act_mono A m H r.two.le).trans_lt
    unfold H
    rw [act_application]
    exact below (i2.trans top)
  have cap : act A m R (x (n-1)) < C := below ((g.mono (by omega) le_rfl).trans_lt top)
  have small := projectGrid pre live.le (by simpa only [if_neg (by omega : n ≠ 0)] using cap)
  have l := projectRows hm live.le big
  refine l.liftGridOfRows (s := s) (H := H) (projectPrecision hm live.le big)
    (readAct live.le h0 (Nat.zero_lt_of_lt big)) ?_ small rfl ?_ ?_ hi.le
  · rw [readAct live.le (rfl : act A m 9 3 = _) big]
    exact (readAct live.le rfl hν).trans_lt hν
  · rw [if_neg (by omega : s ≠ 0)]
    exact (readAct live.le (application_at A m R I r.zero i0)
      (below ((g.mono (by omega) le_rfl).trans_lt top))).symm
  · rw [if_neg (by omega : n ≠ 0)]
    exact (readAct live.le (application_at A m R I r.one i1) cap).symm

end TheoremD
