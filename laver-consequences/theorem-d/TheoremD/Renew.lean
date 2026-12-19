import TheoremD.Paths
import Q5Bounds.Q5.Lower.Epsilon

/-! One link rooted at four rebuilds a grid. A separate last link buys the compiler cost. -/

namespace TheoremD
open Q5Bounds FiniteTable Q5.Lower Q5.Lower.Hierarchy

variable {A : BinaryFamily} {m b c n p t : Nat}

/-- The exact successor convention in Goucher's hierarchy. -/
def next (f : Nat → Nat) (x : Nat) := f^[x+1] x
def first := next fastEpsilon
def second := next first

/-- The seed ends strictly below b. Trimming lets us use exact lengths. -/
def Seed (A : BinaryFamily) (m b n : Nat) : Prop :=
  ∃ x, GridSeed A m n x ∧ x n < b

def room (p : Nat) := 4 * p + 8192
def slot (p : Nat) := 130 + 3 * (p+2000)

theorem Seed.trim (h : Seed A m b n) (le : t ≤ n) : Seed A m b t := by
  obtain ⟨x, g, cap⟩ := h
  exact ⟨x, g.trim le, (g.mono le le_rfl).trans_lt cap⟩

theorem Seed.raise (h : Seed A m b n) (le : b ≤ c) : Seed A m c n := by
  obtain ⟨x, g, cap⟩ := h
  exact ⟨x, g, cap.trans_le le⟩

private def skip (p i : Nat) := if i < 2 then i else i + (p+2000)

private theorem skip_strict (p : Nat) {i j} (ij : i < j) : skip p i < skip p j := by
  unfold skip
  split <;> split <;> omega

/-- Leave indices zero and one in place, but make the input coordinate exceed p. -/
theorem Seed.select (h : Seed A m b (room p)) :
    ∃ y, GridSeed A m (slot p + 17) y ∧ y (slot p + 17) < b ∧
      fastEpsilon p < y (slot p) ∧ p ≤ y (slot p) := by
  obtain ⟨x, g, cap⟩ := h
  have endpt : skip p (slot p + 17) ≤ room p := by
    unfold skip slot room
    split <;> omega
  let y := fun i ↦ x (skip p i)
  have seed : GridSeed A m (slot p + 17) y := by
    refine ⟨g.toGrid.select (skip p) (fun ij _ ↦ skip_strict p ij) endpt,
      g.zero, fun _ ↦ g.one (by unfold room; omega), ?_⟩
    intro i j ij hj
    have fit := (skip_strict p hj).trans_le endpt
    obtain ⟨u, a, b, d⟩ := g.interp (skip_strict p ij) fit
    have nxt : skip p (j+1) ≤ room p := by
      rcases (show j+1 ≤ slot p + 17 by omega).eq_or_lt with eq | lt
      · exact eq ▸ endpt
      · exact (skip_strict p lt).le.trans endpt
    exact ⟨u, a, b, d.trans_le (g.mono (skip_strict p (Nat.lt_succ_self j)) nxt)⟩
  have low : p < coords y 0 := by
    change p < x (124 + (p+2000))
    exact Nat.lt_of_lt_of_le (by omega : p < 124 + (p+2000))
      (g.index_le (by unfold room; omega))
  have fit : idx (p+2) ≤ slot p := by unfold idx slot; omega
  have bound := level_lt (seed.trim (Nat.le_add_right (slot p) 17)) fit low
  rw [level_eq] at bound
  exact ⟨y, seed, (g.mono endpt le_rfl).trans_lt cap, bound,
    (show p ≤ slot p by unfold slot; omega).trans (seed.index_le (by omega))⟩

structure Link (A : BinaryFamily) (m b c : Nat) (e : Nat) : Prop where
  sig : signature m e = 4
  start : act A m e 4 = b
  stop : act A m e b = c
  base : theta A m 5 ≤ b
  live : c < m

namespace Link
variable {e : Nat}

theorem carry (q : Link A m b c e) (hm : PeriodAtLeast32 (A m)) {z}
    (line : Lined A m 0 t 1 z) (small : z ≤ b) : Seed A m c t := by
  let a := (A m).mul e 11
  have fix (i) (hi : i < 4) := fixes_below_signature A m e i (q.sig ▸ hi)
  have k := liftRows hm
  have a0 : act A m a 0 = 2 :=
    (application_at A m _ _ (fix 0 (by decide)) k.k0).trans (fix 2 (by decide))
  have a1 : act A m a 1 = b :=
    (application_at A m _ _ (fix 1 (by decide)) k.k1).trans q.start
  have ab : act A m a b ≤ c := by
    rw [show act A m a b = act A m e (theta A m 5) from
      application_at A m e 11 q.start rfl, ← q.stop]
    exact act_mono A m e q.base
  have endpt := (act_mono A m a small).trans ab
  have im := line.map a (endpt.trans_lt q.live)
  rw [a0, a1] at im
  obtain ⟨x, g, cap⟩ := gridOfLine hm im (k.mu_lt.trans_le q.base)
  exact ⟨x, g, cap.trans_le endpt⟩

theorem jump (q : Link A m b c e) (hm : PeriodAtLeast32 (A m))
    (h : Seed A m b n) (large : 7 ≤ n) : ∃ u, 2^(n-3) < u ∧ Seed A m c u := by
  obtain ⟨x, g, cap⟩ := h
  obtain ⟨u, z, line, size, top⟩ := g.lowLine (j := n-1) (by omega) (by omega)
  have pow := g.gap (i := n-4) (by omega) (by omega)
  rw [show n-4+1 = n-3 by omega, show n-4+3 = n-1 by omega] at pow
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (g.index_le (i := n-3) (by omega))
  exact ⟨u, le.trans_lt (pow.trans_lt size), q.carry hm line
    (top.trans ((g.mono (by omega) le_rfl).trans cap.le))⟩

theorem renew (q : Link A m b c e) (hm : PeriodAtLeast32 (A m))
    (h : Seed A m b (room p)) : Seed A m c (room (fastEpsilon p)) := by
  obtain ⟨y, g, cap, cost, _⟩ := h.select
  have big : 6130 ≤ y (slot p) :=
    (show 6130 ≤ slot p by unfold slot; omega).trans (g.index_le (by omega))
  have gap := g.gap (i := slot p - 1) (by unfold slot; omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ slot p by unfold slot; omega),
    show slot p - 1 + 3 = slot p + 2 by unfold slot; omega] at gap
  have enough := (stretch (by omega : 20 ≤ y (slot p))).trans gap
  obtain ⟨t, z, line, size, top⟩ := g.lowLine (j := slot p+2) (by unfold slot; omega) (by omega)
  exact (q.carry hm line (top.trans ((g.mono (by omega) le_rfl).trans cap.le))).trim
    (by unfold room; omega)

set_option exponentiation.threshold 512 in
theorem pay (q : Link A m b c e) (hm : PeriodAtLeast32 (A m))
    (h : Seed A m b (room p)) : Seed A m c (bill (max allowance p)) := by
  obtain ⟨y, g, cap, _, high⟩ := h.select
  have gap := g.gap (i := 256) (by decide) (by unfold slot; omega)
  have small : allowance ≤ y (slot p) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (g.index_le (i := 257)
      (by unfold slot; omega))).trans
      (gap.trans (g.mono (by unfold slot; omega) (by omega)))
  have paid : bill (max allowance p) ≤ y (slot p + 16) :=
    g.price16 (by unfold slot; omega) (by omega) (max_le small high) le_rfl le_rfl
  obtain ⟨t, z, line, size, top⟩ := g.lowLine (j := slot p+16) (by unfold slot; omega) le_rfl
  exact (q.carry hm line (top.trans cap.le)).trim (paid.trans size.le)

end Link
end TheoremD
