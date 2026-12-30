import TheoremB.Pieces

/-! All three rows of the forcing argument. -/

namespace TheoremB.Polys
open Pair
set_option exponentiation.threshold 400

variable {b Y R L d r p v f z t c U w : ℕ}

abbrev Ready (b Y L d r : ℕ) := Piece b Y L d r 316 180

theorem Site.row (h : Site b R L d Y r)
    (small : ∀ x, Ready b Y L d r x → Small b R U x)
    (hp : Ready b Y L d r p) (hv : Ready b Y L d r v)
    (both : Ready b Y L d r (p*v)) (hw : Ready b Y L d r w) (vw : p*w = v) :
    Row b R U (Offsets (allPolys T) b d (Y*d^r)) p v := by
  have hy : Repr b d (L^316) (Y*d^r) :=
    repr_mono h.yd (h.yl.trans (Nat.pow_le_pow_right h.lp (by decide))) h.rp
      (h.ru.trans (by decide))
  have sz := h.size
  refine ⟨small _ hp,small _ hv,(small _ both).fits,w,vw,?_⟩
  intro x hx
  have simple {u} (s : Split b d (L^316) (Y*d^r) u) : Offsets (allPolys T) b d (Y*d^r) u :=
    s.offset hy (by omega)
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact simple split_zero
  · exact simple hp.split
  · exact simple hv.split
  · exact simple both.split
  · exact simple hw.split
  · exact (hw.split.add hp.split).offset hy (by omega)

private theorem Site.power (h : Site b R L d Y r) (hl : b ∣ L)
    (hz : z = L*(Y*d^r)^2 ∨ z = (L*(Y*d^r)^2)^5) :
    Piece b Y L d r 35 20 z := by
  have t := h.square h.lp le_rfl hl
  rcases hz with rfl|rfl
  · exact t.weaken h.lp (by decide) (by decide)
  · exact t.pow (by decide : 0 < 5)

private theorem Site.quotient (h : Site b R L d Y r) (hl : b ∣ L)
    (hz : z = L*(Y*d^r)^2 ∨ z = (L*(Y*d^r)^2)^5) (hf : b*f ∣ L) :
    ∃ w, f*w = z ∧ Ready b Y L d r w := by
  have lp := h.lp
  obtain ⟨g,hg⟩ := hf
  have eq : f*(b*g) = L := by rw [← Nat.mul_assoc,Nat.mul_comm f,hg]
  have pos : 0 < b*g := Nat.pos_of_ne_zero fun he ↦ by rw [he,Nat.mul_zero] at eq; omega
  have div := h.square pos (Nat.le_of_dvd lp ⟨f,by rw [Nat.mul_comm,eq]⟩) (dvd_mul_right ..)
  rcases hz with rfl|rfl
  · exact ⟨_,by rw [← Nat.mul_assoc,eq],div.weaken h.lp (by decide) (by decide)⟩
  · have t := h.square h.lp le_rfl hl
    refine ⟨_,?_,(div.mul (t.pow (by decide : 0 < 4))).weaken h.lp (by decide) (by decide)⟩
    rw [← Nat.mul_assoc,← Nat.mul_assoc,eq,← Nat.pow_succ']

theorem Site.rows (h : Site b R L d Y r) (hl : b ∣ L)
    (factors : ∀ f, f = c ∨ f = c+1 → 0 < f ∧ f ≤ L ∧ b*f ∣ L)
    (small : ∀ x, Ready b Y L d r x → Small b R U x) :
    Rows b R U (Offsets (allPolys T) b d (Y*d^r)) (L*(Y*d^r)^2) c := by
  have t := h.square h.lp le_rfl hl
  constructor
  · intro j lj uj
    have v := t.pow (show 0 < j by omega)
    have w := t.pow (show 0 < j-1 by omega)
    refine h.row small (t.weaken h.lp (by decide) (by decide))
      (v.weaken h.lp (by omega) (by omega))
      ((t.mul v).weaken h.lp (by omega) (by omega)) (w.weaken h.lp (by omega) (by omega)) ?_
    rw [← Nat.pow_succ',show (j-1).succ = j by omega]
  · intro z hz f hf a ha j lj uj
    obtain ⟨fp,fl,_⟩ := factors f hf
    have u := h.power hl hz
    have v := (u.pow (show 0 < j by omega)).scale fp fl
    have w := (u.pow (show 0 < j-1 by omega)).scale fp fl
    refine h.row small (u.weaken h.lp (by decide) (by decide))
      (v.weaken h.lp (by omega) (by omega)) ((u.mul v).weaken h.lp (by omega) (by omega))
      (w.weaken h.lp (by omega) (by omega)) ?_
    rw [Nat.mul_left_comm,← Nat.pow_succ',show (j-1).succ = j by omega]
  · intro z hz f hf a ha
    obtain ⟨fp,fl,dv⟩ := factors f hf
    obtain ⟨w,hw,hw'⟩ := h.quotient hl hz dv
    have u := h.power hl hz
    have p := (u.pow (show 0 < a by omega)).scale fp fl
    have v := u.pow (Nat.succ_pos a)
    refine h.row small (p.weaken h.lp (by omega) (by omega))
      (v.weaken h.lp (by omega) (by omega)) ((p.mul v).weaken h.lp (by omega) (by omega)) hw' ?_
    rw [Nat.mul_right_comm,hw,← Nat.pow_succ']

end TheoremB.Polys
