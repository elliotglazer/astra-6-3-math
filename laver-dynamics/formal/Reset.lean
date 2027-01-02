import Words

/-! Deterministic part of the mixed-block argument. Positions count bits from the low end.
The two square bounds from Lemma 6 are explicit hypotheses. -/
namespace Laver.Dynamics.Words
open Gamma11

def Mixed (d y : Nat) : Prop := 0 < y ∧ y + 1 < 2^d

def Fails (d y : Nat) : Prop := T d y 0 ≠ T d y d

theorem reset {d y r : Nat} (fit : y < 2^d) (ok : ¬ Fails d y) (hr : r ≤ d) :
    T d y r = ell y := by
  have h : T d y 0 = T d y d := Classical.byContradiction ok
  have val := Nat.le_antisymm (Nat.le_trans (T_mono fit hr) (Nat.le_of_eq h.symm))
    (T_mono fit (Nat.zero_le r))
  simpa [T] using val

/-- Weak mixed-block estimate for words of length at most d². -/
def Square (d : Nat) : Prop :=
  ∀ s X, d ∣ s → 2^s ∣ X → X < 2^(d*d) →
    Mixed d (X / 2^s % 2^d) → ell X ≤ d

/-- Second estimate of Lemma 6 restricted to cuts s ≥ d, sufficient for the stopping step. -/
def DoubleSquare (d : Nat) : Prop :=
  ∀ s X, d ∣ s → d ≤ s → 2^s ∣ X → X < 2^(2*(d*d)) →
    Mixed d (X / 2^s % 2^d) → ell X ≤ 2*d

/-- A word in which no adjacent mixed block and lower reset occur. -/
def Avoid (d : Nat) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, y => (0 < n → Mixed d (y / 2^d % 2^d) → Fails d (y % 2^d)) ∧
      Avoid d n (y / 2^d)

variable {s d k X Y z w : Nat}

theorem reset_below (dy : IsDyadic d) (ds : d ∣ s)
    (div : 2^(s+d) ∣ X) (hx : ell X ≤ d)
    (fit : w < 2^d) (ok : ¬ Fails d w) (low : z < 2^s) :
    ell (X + 2^s*w + z) = ell (2^s*w + z) := by
  have zero := block dy ds (Nat.dvd_zero _) fit (by rw [ell_zero]; omega)
  rw [Nat.zero_add, ell_zero, reset fit ok (Nat.zero_le _)] at zero
  have e := (block dy ds div fit hx).trans (reset fit ok hx)
  have hdiv := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right s d)) div
  exact same_tail dy ds (Nat.dvd_add hdiv (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)
    (Nat.le_trans (Nat.le_of_eq e) (width fit)) (e.trans zero.symm) low

theorem low_digit {a X y : Nat} (dx : 2^(a+d) ∣ X) (hy : y < 2^d) :
    (X + 2^a*y) / 2^a % 2^d = y := by
  obtain ⟨v, rfl⟩ := dx
  rw [Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
    Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

theorem no_pair (dy : IsDyadic d) (sq : Square d) (ds : d ∣ s)
    (dx : 2^(s+d*k) ∣ X) (dy' : 2^(s+d*k) ∣ Y)
    (hw : w < 2^(d*k)) (hz : z < 2^s)
    (fx : X + 2^s*w + z < 2^(d*d)) (fy : Y + 2^s*w + z < 2^(d*d))
    (ne : ell (X + 2^s*w + z) ≠ ell (Y + 2^s*w + z)) : Avoid d k w := by
  induction k generalizing s w z with
  | zero => trivial
  | succ k ih =>
    let a := s+d
    let u := w / 2^d
    let v := w % 2^d
    let t := 2^s*v+z
    have align : d ∣ a := Nat.dvd_add ds (Nat.dvd_refl _)
    have hv : v < 2^d := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hu : u < 2^(d*k) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (by rwa [← Nat.pow_add, ← Nat.mul_succ])
    have ht : t < 2^a := by
      have e := Nat.mul_le_mul_left (2^s) hv
      rw [Nat.mul_succ] at e
      rw [show a = s+d from rfl, Nat.pow_add]
      unfold t
      omega
    have decomp (B : Nat) : B + 2^s*w + z = B + 2^a*u + t := by
      dsimp only [a, t, u, v]
      rw [Nat.pow_add, Nat.mul_assoc, Nat.add_assoc B (2^s * (2^d * _)),
        ← Nat.add_assoc (2^s * _), ← Nat.mul_add, Nat.div_add_mod, Nat.add_assoc]
    have cuts : s+d*(k+1) = a+d*k := by unfold a; rw [Nat.mul_succ]; omega
    rw [cuts] at dx dy'
    rw [decomp] at fx fy
    rw [decomp, decomp Y] at ne
    refine ⟨?_, ih align dx dy' hu ht fx fy ne⟩
    intro pos mixed ok
    have forget (B : Nat) (db : 2^(a+d*k) ∣ B)
        (fit : B+2^a*u+t < 2^(d*d)) : ell (B+2^a*u+t) = ell t := by
      have bd := Nat.dvd_trans (Nat.pow_dvd_pow 2
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right d pos) a)) db
      have hdiv := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_add_right a d)) bd
      have digit : (B + 2^a*u) / 2^a % 2^d = u % 2^d := by
        obtain ⟨l, e⟩ := bd
        rw [e, Nat.pow_add, Nat.mul_assoc, ← Nat.mul_add, Nat.mul_div_cancel_left _
          (Nat.two_pow_pos _), Nat.mul_add_mod]
      have lim := sq a (B+2^a*u) align (Nat.dvd_add hdiv (Nat.dvd_mul_right _ _))
        (by omega) (by rw [digit]; exact mixed)
      rw [show t = 2^s*v+z from rfl, ← Nat.add_assoc]
      exact reset_below dy ds (Nat.dvd_add hdiv (Nat.dvd_mul_right _ _)) lim hv (fun bad => bad ok) hz
    exact ne ((forget X dx fx).trans (forget Y dy' fy).symm)

end Laver.Dynamics.Words
