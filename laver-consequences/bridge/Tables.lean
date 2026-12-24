import LaverLowerBounds.DyadicBasics
import Consequences.InsertionData
import ProofLength.ShortAction
import Existence

/-! Instantiate the row calculus and low configuration in ordinary finite Laver tables. -/
namespace Consequences.Tables

open LaverLowerBounds.FiniteTable LaverLowerBounds.FiniteTable.ProofSize Rows

variable (F : BinaryFamily) (m : Nat)

/-- Rows are indexed by natural numbers. The table operations reduce indices internally. -/
abbrev rows : Rows where
  Row := Nat
  cap := m
  act a x := if x ≤ m then act F m a x else x
  crit := signature m
  app := (F m).mul
  unit := 0
  comp := (F m).comp
  identity x := by
    split
    · by_cases h : x < m
      · exact fixes_below_signature F m 0 x (by rwa [signature_zero])
      · exact Nat.le_antisymm (Nat.le_trans (act_le ..) (by omega)) (le_act F m 0 x (by omega))
    · rfl
  compose a b x := by
    by_cases h : x ≤ m
    · simp only [h, ↓reduceIte, act_le, act_composition]
    · simp only [h, ↓reduceIte]
  transport a b x := by
    by_cases h : x ≤ m
    · simp only [h, ↓reduceIte, act_le, act_application]
    · simp only [h, ↓reduceIte]
  critical a b := by rw [ite_eq_left (signature_le ..), signature_mul]
  fix a x h := by
    rw [ite_eq_left (Nat.le_trans (Nat.le_of_lt h) (signature_le ..)),
      fixes_below_signature F m a x h]
  mono a x y h := by
    by_cases hy : y ≤ m
    · rw [ite_eq_left hy, ite_eq_left (Nat.le_trans h hy)]
      exact act_mono F m a h
    rw [ite_eq_right hy]
    split
    · exact Nat.le_trans (act_le ..) (by omega)
    · exact h
  strict a x y h t := by
    by_cases hy : y ≤ m
    · rw [ite_eq_left hy] at t
      rw [ite_eq_left hy, ite_eq_left (Nat.le_trans (Nat.le_of_lt h) hy)]
      exact act_strict_below_cap F m a x y h t
    rw [ite_eq_right hy] at t
    omega

theorem read (a x : Nat) (hx : x ≤ m) :
    (rows F m).act a x = act F m a x := ite_eq_left hx

theorem active (a x : Nat) (h : act F m a x < m) : x < m := by
  by_cases hx : x < m
  · exact hx
  have hx := Nat.le_of_not_lt hx
  exfalso
  exact Nat.not_le_of_lt h (Nat.le_trans (le_act F m a m (Nat.le_refl _)) (act_mono F m a hx))

theorem threshold (h : act F m 1 4 < m) : PeriodAtLeast32 (F m) := by
  apply (periodAtLeast32_iff F m).mpr
  intro hz
  exact Nat.not_le_of_lt h ((le_act_iff F m 1 4 m (Nat.le_refl _)).mpr hz)

private theorem comp_zero_iff (r a b : Nat) :
    (F r).comp a b = 0 ↔ a % 2 ^ r = 0 ∧ b % 2 ^ r = 0 := by
  constructor
  · intro h
    have e := (F r).comp_one a b
    rw [h, (F r).zero_mul, ← (F r).mul_mod_left a] at e
    have ha := Nat.mod_lt a (F r).positive
    have az : a % 2 ^ r = 0 := by
      by_cases ht : 1 < 2 ^ r
      · rw [Nat.mod_eq_of_lt ht] at e
        rcases (F r).row_grows _ (b + 1) ha with hz | hg <;> omega
      · omega
    rw [← (F r).comp_mod_left a b, az, (F r).zero_comp] at h
    exact ⟨az, h⟩
  · rintro ⟨ha, hb⟩
    rw [← (F r).comp_mod_left a b, ha, (F r).zero_comp, hb]

theorem signature_comp (a b : Nat) :
    signature m ((F m).comp a b) = min (signature m a) (signature m b) := by
  have eq (r : Nat) (hr : r ≤ m) :
      r ≤ signature m ((F m).comp a b) ↔ r ≤ min (signature m a) (signature m b) := by
    rw [Nat.le_min, le_signature _ _ _ hr, le_signature _ _ _ hr, le_signature _ _ _ hr,
      (F m).comp_projection (F r) (Nat.pow_dvd_pow 2 hr), comp_zero_iff]
  exact Nat.le_antisymm ((eq _ (signature_le ..)).mp (Nat.le_refl _))
    ((eq _ (Nat.le_trans (Nat.min_le_left ..) (signature_le ..))).mpr (Nat.le_refl _))

def cutoff : Cutoff (rows F m) where
  eqv := congruent m
  refl := rfl
  symm h := h.symm
  trans h k := h.trans k
  weaken le h := congruent_lower h le
  lift R := by
    intro s P Q e
    by_cases h : s ≤ m
    · rw [read F m R s h]
      exact congruent_transport F m e R
    change congruent m (if s ≤ m then act F m R s else s) _ _
    rw [ite_eq_right h]
    exact congruent_mul F m (congruent_refl ..) e
  right R {_ _ _} e := congruent_mul F m e (congruent_refl ..)
  read := by
    intro s P Q x e h
    by_cases hx : x ≤ m
    · rw [read F m P x hx] at h
      rw [read F m P x hx, read F m Q x hx]
      exact congruent_read F m e h
    exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  agree := app_critical F m
  ld := (F m).mul_distrib
  comp_app := (F m).comp_mul
  app_comp := (F m).mul_comp
  inflation P x := by
    by_cases hx : x ≤ m
    · rw [read F m P x hx]
      exact le_act F m P x hx
    exact Nat.le_of_eq (ite_eq_right hx).symm
  crit_comp := signature_comp F m
  crit_unit := signature_zero m

theorem low (h : act F m 1 4 < m) :
    ∃ L : Low (rows F m) 1, Nonempty (Supplement (cutoff F m) L) := by
  have hp := threshold F m h
  have hm := (Nat.le_of_lt (threshold_gt_nine F m hp))
  have d := higherData F m hp
  have lt := Nat.lt_trans d.five_lt_six (Nat.lt_trans d.six_lt_seven
    (Nat.lt_trans d.seven_lt_eight d.eight_lt_upper))
  have x := xi_below_theta F m hm (Nat.lt_trans lt h)
  obtain ⟨rx, ⟨B⟩⟩ := makeBridge F m hm (.inr (Nat.lt_trans x (Nat.lt_trans lt h)))
  have base := getBase F m hm
  have cm := Nat.le_trans (Nat.le_of_lt B.cu) (Nat.le_trans (Nat.le_of_lt B.ur) (Nat.le_of_lt B.rm))
  have am := Nat.le_trans (Nat.le_of_lt B.ad) (Nat.le_trans (Nat.le_of_lt B.db)
    (Nat.le_trans (Nat.le_of_lt B.bc) cm))
  refine ⟨⟨B.a, B.b, B.c, B.u, rho F m, Nat.lt_trans B.ad B.db, B.bc, B.cu, B.ur,
    ?_, 13, B.g, B.H, B.K, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [read F m 1 4 (by omega)]
    exact Nat.lt_trans rx (Nat.lt_trans x lt)
  · rw [read F m 13 0 (by omega), read F m 13 1 (by omega), read F m 13 4 (by omega)]
    exact ⟨base.b0, base.b1, base.b4.trans B.ga.symm⟩
  · rw [read F m B.g 0 (by omega), read F m B.g 1 (by omega), read F m B.g B.a am]
    exact ⟨B.g0, B.g1, B.ga'⟩
  · rw [read F m B.H 0 (by omega), read F m B.H 1 (by omega), read F m B.H B.a am]
    exact ⟨B.h0', B.h1', B.ha'⟩
  · rw [read F m B.K 0 (by omega), read F m B.K B.a am, read F m B.K B.c cm]
    exact ⟨B.k0, B.ka, B.kc⟩

  · have dm := Nat.le_trans (Nat.le_of_lt B.db) (Nat.le_trans (Nat.le_of_lt B.bc) cm)
    have ez : (rows F m).app ((rows F m).app B.g B.g) B.g = B.z :=
      (congrArg (fun p ↦ (F m).mul p B.g) B.gg).trans B.hg
    refine ⟨⟨B.δ, B.S, B.ad, B.db, B.ss, ?_, ?_, B.Sg.symm, ?_, ?_, ?_, ?_, ?_, B.ksq⟩⟩
    · exact (read F m B.S 1 (by omega)).trans B.s1
    · exact (read F m B.S B.a am).trans B.sa
    · exact (congrArg (fun p ↦ (rows F m).act p 1) ez).trans
        ((read F m B.z 1 (by omega)).trans B.z1)
    · have e := (congrArg (fun p ↦ (rows F m).act p B.δ) ez).trans (read F m B.z B.δ dm)
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) B.zd
    · have e := (congrArg (fun p ↦ (rows F m).act p B.δ) ez).trans (read F m B.z B.δ dm)
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq e) (Nat.lt_of_lt_of_le B.zdg
        (Nat.le_of_eq (read F m B.g B.δ dm).symm))
    · exact (read F m B.K 1 (by omega)).trans B.k1
    · exact congruent_trans B.kz (congrArg (fun p ↦ p % 2 ^ min B.δ m) ez.symm)

theorem project (n a x : Nat) (hn : n ≤ m) :
    act F n a x = min n (act F m a x) := by
  have eq (r : Nat) (hr : r ≤ n) : r ≤ act F n a x ↔ r ≤ act F m a x := by
    rw [le_act_iff F n a x r hr, le_act_iff F m a x r (Nat.le_trans hr hn)]
  exact Nat.le_antisymm (Nat.le_min.mpr ⟨act_le .., (eq _ (act_le ..)).mp (Nat.le_refl _)⟩)
    ((eq _ (Nat.min_le_left ..)).mpr (Nat.min_le_right ..))

/-- In the table of order i+2 the rows strictly between D and 2D have
period dividing D. Bit i of the row is set, so i cannot be an image. -/
private theorem zeroBlock (i r : Nat) (hr : 0 < r) (ht : r < 2 ^ i) :
    (F (i+2)).mul (2^i + r) (2^i) = 0 := by
  let a := 2^i + r
  have sig : signature (i+2) a < i := by
    by_cases e : i ≤ signature (i+2) a
    · have hz := (le_signature _ _ _ (by omega : i ≤ i+2)).mp e
      unfold a at hz
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt ht] at hz
      omega
    omega
  have lo := act_gt_input F (i+2) a (i-1) (by omega) (by omega)
  have hi : i < act F (i+2) a (i-1) := by
    by_cases h : act F (i+2) a (i-1) = i
    · have e := act_residue_lt F (i+2) a (i-1) (by omega)
      rw [h, Nat.pow_succ, Nat.mod_eq_of_lt (show a < 2^i * 2 by unfold a; omega)] at e
      unfold a at e
      omega
    omega
  apply (le_act_iff F (i+2) a i (i+2) (Nat.le_refl _)).mp
  by_cases h : act F (i+2) a i < i+2
  · have := act_strict_below_cap F (i+2) a (i-1) i (by omega) h
    omega
  omega

theorem translation (i : Nat) (hi : i + 1 < m) :
    act F m (2^i - 1) 0 = i ∧ act F m (2^i - 1) 1 = i + 1 := by
  let D := 2^i
  have pos : 0 < D := Nat.two_pow_pos i
  have size : 2 ^ (i+2) = D * 4 := Nat.pow_add 2 i 2
  have block (r : Nat) (hr : 0 < r) (ht : r ≤ D) : (F (i+2)).mul D r = D + r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hz : r = 0
      · subst r
        rw [(F _).mul_one, Nat.mod_eq_of_lt (by omega)]
      rw [(F _).row_recurrence, ih (by omega) (by omega),
        (F _).periodic_of_zero (zeroBlock F i r (by omega) ht) 1, (F _).mul_one,
        Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have pred : 2^i - 1 + 1 = D := Nat.sub_add_cancel pos
  constructor
  · rw [act_zero, pred]
    exact signature_pow m i (by omega)
  · have hp := project F m (i+2) (2^i - 1) 1 hi
    have e : act F (i+2) (2^i - 1) 1 = i+1 := by
      unfold LaverLowerBounds.FiniteTable.act
      rw [Nat.pow_one, (F _).row_recurrence _ 1, (F _).mul_one, pred,
        Nat.mod_eq_of_lt (by omega), block D pos (Nat.le_refl _),
        show D+D = 2^(i+1) by rw [Nat.pow_succ, Nat.mul_two]]
      exact signature_pow _ _ (by omega)
    omega

/-- One nonzero product at the minimal order suffices for all E+1 images. -/
theorem square (E : Nat) (e : 2 ≤ E) (em : E * E < m)
    (nz : (F (E * E + 1)).mul (2^E - 2) (2^E) ≠ 0) :
    ∃ D, signature m D = 1 ∧ ∀ x, x ≤ E → act F m D x = E * x := by
  let D := 2^E - 2
  have le : E ≤ E * E := Nat.le_mul_of_pos_right E (by omega)
  have top : act F m D E ≤ E * E := by
    by_cases h : E * E + 1 ≤ act F m D E
    · exact False.elim (nz ((le_act_iff F m D E _ em).mp h))
    omega
  have sig : signature m D = 1 := by
    have dvd := Nat.pow_dvd_pow 2 e
    have rem : 2 ^ E % 4 = 0 := Nat.mod_eq_zero_of_dvd dvd
    have big : 4 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide : 0 < 2) e
    have d4 : D % 4 = 2 := by unfold D; omega
    exact (signature_agree_below (m := m) (r := 2) (a := 2) (b := D) (by omega)
      d4.symm (by rw [signature_pow m 1 (by omega)]; decide)).symm.trans
        (signature_pow m 1 (by omega))
  have z := fixes_below_signature F m D 0 (by omega)
  have one : E ≤ act F m D 1 := by
    by_cases h : act F m D 1 < E
    · have p := act_residue_lt F m D 1 (by omega)
      have b := act_gt_input F m D 1 (by omega) (by omega)
      have dv := Nat.pow_dvd_pow 2 (show act F m D 1 + 1 ≤ E by omega)
      obtain ⟨k, hk⟩ := dv
      let A := 2 ^ act F m D 1
      rw [Nat.pow_succ] at hk p
      have big : 2 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ act F m D 1)
      have pos := Nat.two_pow_pos E
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ k =>
        rw [Nat.mul_succ] at hk
        have d : D = A * 2 * k + (A * 2 - 2) := by unfold D A; omega
        change D % (A * 2) < A at p
        rw [d, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by unfold A; omega)] at p
        omega
    omega
  have gap (i : Nat) (hi : i < E) : act F m D i + E ≤ act F m D (i+1) := by
    obtain ⟨t0, t1⟩ := translation F m i (by omega)
    let Y := (F m).mul D (2^i - 1)
    have y0 : act F m Y 0 = act F m D i := by
      have eq := act_application F m D (2^i - 1) 0
      rwa [z, t0] at eq
    have y1 : act F m Y (act F m D 1) = act F m D (i+1) := by
      have eq := act_application F m D (2^i - 1) 1
      rwa [t1] at eq
    have bound := act_mono F m D (show i + 1 ≤ E from hi)
    have h := act_distance F m Y (Nat.zero_le (act F m D 1)) (by omega)
    rw [y0, y1, Nat.sub_zero] at h
    omega
  have dist (a b : Nat) (ab : a ≤ b) (be : b ≤ E) :
      act F m D a + E * b ≤ act F m D b + E * a := by
    induction b with
    | zero => have : a = 0 := by omega
              subst a
              omega
    | succ b ih =>
      by_cases eq : a = b+1
      · subst a; omega
      have := ih (by omega) (by omega)
      have := gap b be
      rw [Nat.mul_succ]
      omega
  refine ⟨D, sig, fun x hx ↦ ?_⟩
  have lo := dist 0 x (Nat.zero_le _) hx
  have up := dist x E hx (Nat.le_refl _)
  rw [Nat.mul_zero] at lo
  omega

/-- The sole remaining scale hypothesis, one entry per relevant exponent. -/
def Squares (r : Nat) : Prop :=
  ∀ i, let E := 4 ^ (2 ^ i)
       E ≤ 4 ^ r → E * E < m → (F (E * E + 1)).mul (2^E - 2) (2^E) ≠ 0

theorem inputs (r : Nat) (top : act F m 1 (4 ^ r * 4) < m) (s : Squares F m r) :
    ∃ O : Orbit (rows F m) r, O.j = 1 ∧
      ∃ L : Low (rows F m) O.j, Nonempty (Supplement (cutoff F m) L) := by
  have le : 4 ≤ 4 ^ r * 4 := by
    have := Nat.pow_pos (show 0 < 4 by decide) (n := r)
    omega
  have h := Nat.lt_of_le_of_lt (act_mono F m 1 le) top
  have hm := (Nat.le_of_lt (threshold_gt_nine F m (threshold F m h)))
  refine ⟨⟨1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, low F m h⟩
  · exact signature_from_nine m 1 0 hm (by decide) (by decide)
  · rw [read F m 1 0 (by omega)]
    exact act_from_low F m 1 0 2 1 hm (LowProducts.v1_1 (F 9)) (by decide) (by decide)
  · rw [read F m 1 1 (by omega)]
    exact act_from_low F m 1 1 12 2 hm (LowProducts.v1_2 (F 9)) (by decide) (by decide)
  · rw [read F m 1 2 (by omega)]
    exact act_from_low F m 1 2 240 4 hm (LowProducts.v1_4 (F 9)) (by decide) (by decide)
  · rw [read F m 1 _ (Nat.le_of_lt (active F m 1 _ top))]
    exact top
  · intro i hi
    let D := 2 ^ i - 1
    have d := translation F m i (Nat.lt_of_le_of_lt hi (active F m 1 _ top))
    refine ⟨D, ?_⟩
    rw [read F m D 0 (by omega), read F m D 1 (by omega)]
    exact d
  · intro i E fits he
    obtain ⟨D, d, e⟩ := square F m E (by
      have : 4 ≤ E := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.two_pow_pos i)
      omega) he (s i fits he)
    refine ⟨D, d, fun x hx ↦ ?_⟩
    have le : E ≤ E * E := Nat.le_mul_of_pos_right E (Nat.pow_pos (by decide))
    rw [read F m D x (Nat.le_trans hx (Nat.le_trans le (Nat.le_of_lt he)))]
    exact e x hx

/-- The first order attaining period at least 2^k. For k positive,
order zero fails automatically, so the starting order is immaterial. -/
def Reaches (k : Nat) : Prop :=
  ∀ p, (F m).FirstZero 1 p → 2 ^ k ≤ p

def QAt (k : Nat) : Prop :=
  Reaches F m k ∧ ∀ n, n < m → ¬ Reaches F n k

theorem reaches_iff (i : Nat) :
    Reaches F m (i+1) ↔ (F m).mul 1 (2^i) ≠ 0 := by
  constructor
  · intro h hz
    obtain ⟨p, hp⟩ := (F m).exists_firstZero 1
    exact hp.2.2 _ (Nat.two_pow_pos i)
      (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)) (h p hp)) hz
  · intro h p hp
    obtain ⟨k, _, eq⟩ := period_is_power_two F m 1 p hp
    by_cases e : i+1 ≤ k
    · rw [eq]
      exact Nat.pow_le_pow_right (by decide) e
    exact False.elim (h (((F m).firstZero_iff_mod hp _).mpr
      (Nat.mod_eq_zero_of_dvd (eq.symm ▸ Nat.pow_dvd_pow 2 (by omega : k ≤ i)))))

/-- At the first witnessing order the period reaches the threshold exactly. -/
theorem q_exact {k p : Nat} (q : QAt F m (k+1)) (hp : (F m).FirstZero 1 p) :
    p = 2 ^ (k+1) := by
  have lb := q.1 p hp
  cases m with
  | zero =>
    obtain ⟨j, hj, e⟩ := period_is_power_two F 0 1 p hp
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < k+1)
    omega
  | succ m =>
    obtain ⟨a, ha⟩ := (F m).exists_firstZero 1
    have z : (F m).mul 1 (2^k) = 0 := by
      by_cases hz : (F m).mul 1 (2^k) = 0
      · exact hz
      exact False.elim (q.2 m (Nat.lt_succ_self _) ((reaches_iff ..).mpr hz))
    have ub := (F m).firstZero_le_of_zero ha (Nat.two_pow_pos k) z
    have choice := period_stays_or_doubles (F (m+1)) (F m) hp ha
    rw [Nat.pow_succ] at lb ⊢
    omega

theorem q_index (i : Nat) (h : act F m 1 i < m) :
    QAt F (act F m 1 i + 1) (i+1) := by
  constructor
  · apply (reaches_iff ..).mpr
    intro hz
    exact Nat.not_succ_le_self _ ((le_act_iff F m 1 i _ h).mpr hz)
  · intro n hn q
    exact (reaches_iff ..).mp q ((le_act_iff F m 1 i n (by omega)).mp (by omega))

theorem orbit_top (k i : Nat) (q : Reaches F m k) (hi : i < k) : act F m 1 i < m := by
  have r : Reaches F m (i+1) := fun p hp ↦
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hi) (q p hp)
  exact Nat.lt_of_not_le (fun h ↦
    (reaches_iff ..).mp r ((le_act_iff F m 1 i _ (Nat.le_refl _)).mp h))

theorem q_inputs (k r : Nat) (q : QAt F m k) (hk : 4 ^ r * 4 < k) (s : Squares F m r) :
    ∃ O : Orbit (rows F m) r, O.j = 1 ∧
      ∃ L : Low (rows F m) O.j, Nonempty (Supplement (cutoff F m) L) :=
  inputs F m r (orbit_top F m k _ q.1 hk) s

#print axioms translation
#print axioms square
#print axioms project
#print axioms q_exact
#print axioms q_index
#print axioms q_inputs
#print axioms LaverConstruction.family

end Consequences.Tables
