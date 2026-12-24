import LTF.GROWTH.Small.Complete
import LTF.GROWTH.GroundPeriod

/-! Localizing the scale argument of B. Hu, LTF/GROWTH/Room and Small/Complete,
at commit 90b46bfe40481994ea73a3d79de9dd3b9ff8423b.
See focus.py for the optional reduced build in a temporary copy. -/
namespace LTF.GROWTH.LocalTrial
open LTF.A.Model
variable {M : Type} [Ops M] [IsPA M]

variable {k t j l H b W : M}

/-- A single upper table supplies every smaller index, including in nonstandard models. -/
theorem lowerHit (h : Hit k t) (p : lt (num 0) k) (leq : le j k) : Hit j t := by
  obtain ⟨x,rfl⟩ := pos_is_succ p
  obtain ⟨c,y,tab,step⟩ := hit_succ.mp h
  exact (hit_iff ..).mpr ⟨c,TOP3.Trial.periodMatrix tab step leq⟩

theorem earlier (h : Hit k t) (ltjk : lt j k) : ∃ s, Least j s ∧ lt s t := by
  obtain ⟨u,q⟩ := E.Coded.PAQuery.least_hit (hit_def k) h
  obtain ⟨s,a⟩ := E.Coded.PAQuery.least_hit (hit_def j)
    (lowerHit h (lt_of_le_of_lt (zero_le j) ltjk) (.inl ltjk))
  exact ⟨s,a,lt_of_lt_of_le (Least.strict a q ltjk) (Least.minimal q h)⟩

open Scale

/-- Hu's Build.room with a hit in place of LT and leastness. -/
theorem room (g : Build l H b) (pos : lt (num 0) b) (big : le (num 32) W)
    (wb : le b W) (wd : le (cost H) W) (hk : le (cutoff W b) k) (ht : Hit k t) :
    ∃ η : Fin 33 → M, Trial.Realizes η l ∧ η 27 = H ∧
      (∀ x, le x k → Trial.Fits η x) ∧ lt (η 26) t := by
  obtain ⟨m,p⟩ := select pos big wb wd hk
  obtain ⟨s,q,below⟩ := earlier ht p.index
  obtain ⟨η,ok,height,fit,eq⟩ := g m k s p.large p.covers p.room q
  exact ⟨η,ok,height,fun _ hx ↦ Trial.earlier fit hx,eq.symm ▸ below⟩

open Small

/-- Only upper bounds on a standard finite orbit are needed. -/
def Seed (r : Nat) (u : Nat → Nat) :=
  u 0 = 0 ∧ ∀ i, i < r → 2^(u i + 1) ≤ Laver.period (u (i+1) + 1)

theorem start {r : Nat} {u : Nat → Nat} (a : Seed r u) :
    ∃ f : M → M, Ladder (num r) f ∧ le (f (num r)) (num (u r)) := by
  have path (i : Nat) (hi : i ≤ r) :
      ∃ y : M, Trail Next (num i) (num 0) y ∧ le y (num (u i)) := by
    induction i with
    | zero =>
      rw [a.1]
      exact ⟨_,Trail.nil _ _,le_refl _⟩
    | succ i ih =>
      obtain ⟨x,p,hx⟩ := ih (by omega)
      have h : Hit (num (u i+1) : M) (num (u (i+1)+1)) :=
        ground (by omega) (a.2 i hi)
      rw [numeral (u i),numeral (u (i+1))] at h
      have test := lowerHit h (zero_lt_succ _) (succ_le_of_lt (lt_succ.mpr hx))
      obtain ⟨z,q⟩ := E.Coded.PAQuery.least_hit (hit_def (S x)) test
      obtain ⟨y,rfl⟩ := pos_is_succ (lt_trans (zero_lt_succ _) (Hit.above q.1))
      rw [numeral i]
      exact ⟨y,p.snoc q,lt_succ.mp (lt_of_lt_of_le (lt_succ_self _) (Least.minimal q test))⟩
  obtain ⟨y,p,h⟩ := path r (Nat.le_refl _)
  obtain ⟨f,d,z,e,s⟩ := p.stream
  exact ⟨f,⟨d,z,s⟩,by rwa [e]⟩

def depth (n H : Nat) := H + (4 + n * 2) * (H * 2^H + 1) + 1 + 1 + 1
def budget (H u : Nat) := 32 + (u + (H * 2^H + 1) * (H+1))
def bound (H u : Nat) := budget H u * budget H u * u + 1 + 1

theorem depth_eq (n h : Nat) :
    (num (depth n h) : M) = tip (reserve (num h) (num n)) := by
  unfold depth tip reserve whereAt day delta
  simp only [numeral, num_add,num_mul,num_pow]

/-- A standard cutoff, uniform in the PA model. Neither LT nor minimality of t occurs. -/
theorem fixed {n h : Nat} {u : Nat → Nat} (pos : 0 < n) (big : 5 < h) (len : n ≤ h)
    (a : Seed (depth n h) u)
    (hk : le (num (bound h (u (depth n h)))) k) (ht : Hit k t) :
    ∃ η : Fin 33 → M, Trial.Realizes η (num n) ∧ η 27 = num h ∧
      (∀ x, le x k → Trial.Fits η x) ∧ lt (η 26) t := by
  obtain ⟨f,d,hf⟩ := start (M := M) a
  rw [depth_eq] at d hf
  let r := reserve (num h : M) (num n)
  let b := f (S (S r))
  let U : M := num (u (depth n h))
  let W := width U (cost (num h))
  have hb : le b U := le_trans (.inl (d.inc (lt_succ_self _) (le_refl _))) hf
  have w32 : le (num 32) W := le_add_right ..
  have wb : le b W := le_trans hb (le_trans (le_add_right _ _) (le_add_left _ _))
  have wd : le (cost (num h)) W := le_trans (le_add_left _ _) (le_add_left _ _)
  have hlen : le (num n : M) (num h) := by
    rcases Nat.lt_or_eq_of_le len with e|e
    · exact .inl (num_lt.mpr e)
    · exact .inr (congrArg num e)
  have eq : (num (bound h (u (depth n h))) : M) = cutoff W U := by
    unfold bound budget W U width cutoff cost delta
    simp only [numeral,num_add,num_mul,num_pow]
  rw [eq] at hk
  have smaller : le (cutoff W b) (cutoff W U) :=
    succ_le_of_lt (succ_lt_succ (lt_succ.mpr (mul_le_mul_left hb _)))
  exact room (Small.build (num_lt.mpr pos) (num_lt.mpr big) hlen d)
    (d.before.pos (zero_lt_succ _)) w32 wb wd (le_trans smaller hk) ht

/-- The fixed-length extraction hypothesis and the finite seed are separate inputs. -/
theorem payoff {n h : Nat} {u : Nat → Nat} {P : M → M → Prop}
    (pos : 0 < n) (big : 5 < h) (len : n ≤ h) (a : Seed (depth n h) u)
    (certificate : ∀ η : Fin 33 → M, Trial.Realizes η (num n) →
      ∀ x, Trial.Fits η x → ∃ y, lt y (η 26) ∧ P x y)
    (hk : le (num (bound h (u (depth n h)))) k) (ht : Hit k t) :
    ∀ x, le x k → ∃ y, lt (S y) t ∧ P x y := by
  obtain ⟨η,ok,_,fit,e⟩ := fixed pos big len a hk ht
  intro x hx
  obtain ⟨y,hy,p⟩ := certificate η ok x (fit x hx)
  exact ⟨y,lt_of_le_of_lt (succ_le_of_lt hy) e,p⟩

#print axioms ground
#print axioms earlier
#print axioms room
#print axioms start
#print axioms fixed
#print axioms payoff

end LTF.GROWTH.LocalTrial
