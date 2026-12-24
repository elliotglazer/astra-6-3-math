import Consequences.InsertionData

/-! # Reading the transported congruences in the first half of Lemma 8 -/

namespace Consequences.Rows

variable {T : Rows} {C : Cutoff T} {j : T.Row}

theorem strictLeft (r : T.Row) {x y : Nat} (lt : x < y) (h : T.act r x < T.cap) :
    T.act r x < T.act r y := by
  by_cases e : T.act r y < T.cap
  · exact T.strict r _ _ lt e
  omega

theorem atImage (r s : T.Row) {x y : Nat} (e : T.act r x = y) :
    T.act (T.app r s) y = T.act r (T.act s x) := by
  rw [← e, T.transport]

structure Extra (L : Config C) where
  S : T.Row
  cs : T.crit S = 1
  s1 : T.act S 1 = L.a
  sa : T.act S L.a = L.u
  h_eq : L.h = T.app L.g L.g
  k_eq : L.K = T.app S L.g
  ga : T.act L.g L.a = L.b
  zlt : T.act L.z L.δ < T.act L.g L.δ
  kgg : C.eqv L.u L.K (T.comp L.g L.g)

variable {L : Config C}

/-- B here is the row called T in the paper. -/
theorem Extra.room (e : Extra L) : Room L := by
  rintro x y ux ⟨ax, xy, yc, R, cr, ra, rx⟩
  let B := T.app R e.S
  let G := T.app R L.g
  let A := T.app G L.g
  have one := L.one
  have bu := L.bu
  have r0 := T.fix R 0 (by omega)
  have r1 := T.fix R 1 (by omega)
  have ru : T.act R L.u ≤ y := by rw [← rx]; exact T.mono R _ _ ux
  have rb : T.act R L.b < y := by
    rw [← rx]; exact T.strict R _ _ (by omega) (by rwa [rx])
  have g0 : T.act G 0 = 1 := by rw [atImage R L.g r0, L.g0, r1]
  have g1 : T.act G 1 = x := by rw [atImage R L.g r1, L.g1, ra]
  have gx : T.act G x < T.cap := by
    rw [atImage R L.g ra, e.ga]; exact Nat.lt_trans rb yc
  have ga := T.strict G _ _ ax gx
  have a1 : T.act A 1 = x := by rw [atImage G L.g g0, L.g0, g1]
  have aX : T.act A x = T.act G L.a := by rw [atImage G L.g g1, L.g1]
  have aa := T.strict A _ _ ax (by rw [aX]; omega)
  rw [aX] at aa
  have agx : T.act (T.app A L.g) x = T.act A L.a := by rw [atImage A L.g a1, L.g1]
  have ag := T.strict (T.app A L.g) 1 x (by omega) (by rw [agx]; omega)
  rw [agx] at ag
  have eq : C.eqv L.a G L.g := by rw [← cr]; exact C.agree R L.g
  have ag1 := C.read (C.symm (C.lift A eq)) ag
  have ag2 := C.read (C.symm (C.right G (C.lift G eq))) (x := 1)
    (show T.act (T.app A G) 1 < T.act G L.a by omega)
  have rd : T.act R L.δ < T.act G L.a := by
    rw [← L.z1, ← T.transport, r1, L.z_eq, e.h_eq, C.ld R, C.ld R]
    change T.act (T.app (T.app G G) G) 1 < _
    rw [← ag2, ← ag1]; exact Nat.lt_trans ag aa
  have cb : T.crit B = 1 := by unfold B; rw [T.critical, e.cs, r1]
  have b1 : T.act B 1 = x := by rw [atImage R e.S r1, e.s1, ra]
  have bx : T.act B x = T.act R L.u := by rw [atImage R e.S ra, e.sa]
  have ba := T.strict B _ _ ax (by rw [bx]; omega)
  rw [bx] at ba
  have bgx : T.act (T.app B L.g) x = T.act B L.a := by rw [atImage B L.g b1, L.g1]
  have bg (i : Nat) (ix : i < x) : T.act (T.app B L.g) i < T.act B L.a := by
    rw [← bgx]; exact T.strict _ _ _ ix (by rw [bgx]; omega)
  have rk : T.app R L.K = T.app B G := by rw [e.k_eq, C.ld]
  have gg := C.lift R e.kgg
  rw [rk, C.app_comp] at gg
  have first := C.symm (C.lift B eq)
  have low := C.read first (bg L.a ax)
  have high := C.read gg (x := L.a) (Nat.lt_trans (low ▸ bg L.a ax) ba)
  rw [T.compose] at high
  have bound : T.act R (T.act L.z L.δ) < T.act B L.a := by
    have rz := T.strict R _ _ L.zd (by omega)
    have s := strictLeft R e.zlt (by omega)
    rw [← T.transport R L.g] at s
    exact Nat.lt_trans s (Nat.lt_of_le_of_lt (T.mono G _ _ (Nat.le_of_lt rd))
      (by rw [← high, ← low]; exact bg _ ax))
  have kz := C.lift R L.kz
  rw [rk] at kz
  refine ⟨⟨R, B, cr, ra, T.fix B 0 (by omega), b1, by rwa [bx], ?_, bound, ?_⟩⟩
  · rw [C.read first (bg 1 (by omega)), ← rk, atImage R L.K r1, L.k1]
  · exact C.trans (C.weaken (Nat.le_trans (T.mono R _ _ (C.inflation L.z L.δ)) (Nat.le_of_lt bound))
      first) kz

/-- Transport the remaining part of (5). The larger side of zlt may saturate. -/
theorem Supplement.transport {D : Low T j} (E : Supplement C D) (W : T.Row)
    (w0 : T.act W 0 = 0) (w1 : T.act W 1 = 1) (uc : T.act W D.u < T.cap) :
    ∃ F : Config C, F.a = T.act W D.a ∧ F.u = T.act W D.u ∧ Room F := by
  let g := D.g
  let h := T.app g g
  let z := T.app h g
  have g0 : T.act g 0 = 1 := D.second.1
  have g1 : T.act g 1 = D.a := D.second.2.1
  have ga : T.act g D.a = D.b := D.second.2.2
  have cg : T.crit g = 0 := by
    by_cases t : 0 < T.crit g
    · have := T.fix g _ t; omega
    omega
  have ch : T.crit h = 1 := by unfold h; rw [T.critical, cg, g0]
  have h0 := T.fix h 0 (by omega)
  have h1 : T.act h 1 = D.a := by rw [atImage g g g0, g0, g1]
  have z0 : T.act z 0 = D.a := by rw [atImage h g h0, g0, h1]
  have za : T.act z D.a = D.b := by
    rw [atImage h g h1, g1, atImage g g g1, g1, ga]
  have bu := Nat.lt_trans D.bc D.cu
  have bc := below W (Nat.le_of_lt bu) uc
  have dc := below W (Nat.le_of_lt E.db) bc
  have ac := below W (Nat.le_of_lt E.ad) dc
  have lo := T.strict W 1 D.a (by
    have a := C.inflation D.j13 4
    rw [D.first.2.2] at a
    omega) ac
  rw [w1] at lo
  let F : Config C := {
    a := T.act W D.a, b := T.act W D.b, u := T.act W D.u, δ := T.act W E.δ
    K := T.app W D.k, z := T.app W z, g := T.app W g, h := T.app W h
    one := lo, ad := T.strict W _ _ E.ad dc, db := T.strict W _ _ E.db bc
    bu := T.strict W _ _ bu uc
    g0 := by rw [atImage W g w0, g0, w1]
    g1 := by rw [atImage W g w1, g1]
    ch := by rw [T.critical, ch, w1]
    h1 := by rw [atImage W h w1, h1]
    z_eq := C.ld W h g
    z0 := by rw [atImage W z w0, z0]
    z1 := by rw [atImage W z w1]; exact congrArg _ E.z1
    za := by rw [T.transport, za]
    zd := by rw [T.transport]; exact T.strict W _ _ E.zd uc
    k0 := by rw [atImage W D.k w0, D.last.1]
    k1 := by rw [atImage W D.k w1, E.k1]
    ka := by rw [T.transport, D.last.2.1]
    kz := C.lift W E.kz }
  refine ⟨F, rfl, rfl, Extra.room ⟨T.app W E.S, ?_, ?_, ?_, C.ld W g g, ?_, ?_, ?_, ?_⟩⟩
  · rw [T.critical, E.cs, w1]
  · rw [atImage W E.S w1, E.s1]
  · exact (T.transport W E.S D.a).trans (congrArg _ E.sa)
  · exact (congrArg (T.app W) E.k_eq).trans (C.ld W E.S g)
  · exact (T.transport W g D.a).trans (congrArg _ ga)
  · change T.act (T.app W z) (T.act W E.δ) < T.act (T.app W g) (T.act W E.δ)
    rw [T.transport, T.transport]
    exact strictLeft W E.zlt (below W (Nat.le_of_lt E.zd) uc)
  · have eq := C.lift W E.kgg
    rw [C.app_comp] at eq
    exact eq

end Consequences.Rows
