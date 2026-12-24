import TheoremB.Pair
import TheoremB.Progression
import TheoremB.Start

/-! Reducing B(1) to two purely arithmetic facts about polynomial families. -/

namespace TheoremB
open Pair Progression

/-- A shift available after dilation by b. The center itself is always present. -/
def Available (F : Family) (b d u : ℕ) :=
  u = 0 ∨ ∃ p, F p ∧ 0 ≤ p d ∧ b*(p d).toNat = u

def Offsets (F : Family) (b d y u : ℕ) :=
  ∃ w, y*w = u ∧ b ∣ w ∧ Available F b d u ∧ Available F b d w ∧ Available F b d (w+y)

def basePoint (R U : ℕ) := H+1+(2*R+1)*(U+1)

/-- Arithmetic required of the starting family. There is no coloring in this condition. -/
def Layout (F : Family) (b R U : ℕ) : Prop :=
  (b*(basePoint R U + H)+1)*(U+1)^3 ≤ Mstar ∧
  ∀ d, 0 < d → d ≤ H → ∃ e : ℕ,
    let c := 2*R+1
    ∀ y, y = e ∨ y = c*e ∨ y = (c+1)*e ∨ y = c*e^2 →
      Small b R U y ∧ ∃ t, Rows b R U (Offsets F b d y) t c

variable {b R U : ℕ} {F : Family}

theorem at_center (hb : 1 ≤ b) (hr : 2 ≤ R) (layout : Layout F b R U)
    (prog : ∀ ψ : ℤ → Fin 2, Hit F ψ H) (χ : ℕ → Bool) : Solution χ b R Mstar := by
  let L := basePoint R U
  let ψ : ℤ → Fin 2 := fun x ↦ if χ (b*(L+x : ℤ).toNat) then 1 else 0
  obtain ⟨x,d,hx,hd,dh,sh⟩ := prog ψ
  let A := b*(L+x : ℤ).toNat
  unfold Inside at hx
  have lo : (2*R+1)*(U+1) < (L+x : ℤ).toNat := by unfold L basePoint; omega
  have hi : (L+x : ℤ).toNat ≤ L+H := by omega
  have room : Pair.Room b R Mstar U A :=
    ⟨hr,dvd_mul_right _ _,lo.trans_le (Nat.le_mul_of_pos_left _ hb),
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left b hi))).trans layout.1⟩
  have color (u) (hu : Available F b d u) : χ (A+u) = χ A := by
    rcases hu with rfl|⟨p,hp,pos,rfl⟩
    · rfl
    have eq := (sh p hp).2
    have a : (L+(x+p d) : ℤ).toNat = (L+x : ℤ).toNat + (p d).toNat := by omega
    simp only [ψ,a,Nat.mul_add] at eq
    unfold A
    have inj : ∀ a b : Bool, (if a then (1 : Fin 2) else 0) = (if b then 1 else 0) → a = b := by decide
    exact inj _ _ eq
  obtain ⟨e,rows⟩ := layout.2 d hd dh
  apply from_shifts (e := e) room rfl
  intro y hy
  obtain ⟨small,t,table⟩ := rows y hy
  refine ⟨small,t,table.map ?_⟩
  rintro u ⟨w,hw,dw,hu,hv,hy⟩
  exact ⟨w,hw,dw,color _ hu,color _ hv,by rw [Nat.add_assoc]; exact color _ hy⟩

/-- In particular, no coloring theorem or Laver premise is required to use
the reduction. The files Descent and Layout discharge the arithmetic hypotheses. -/
theorem theoremB_one_of_descent {legal : List ℕ → ℕ → Family → Prop}
    (des : Descent legal) (initial : legal (List.replicate 200 T) T F)
    (layout : Layout F b R U) (hb : 1 ≤ b) (hr : 2 ≤ R) (χ : ℕ → Bool) :
    Solution χ b R Mstar := by
  apply at_center hb hr layout _ χ
  intro ψ
  have le : 2 ≤ T := (by decide : 2 ≤ 600).trans T_large
  have h := progression des initial le_rfl le ψ
  rw [P,run_full] at h
  exact h

end TheoremB
