import LimitingLaw
import DynamicsCycle
import Moments

/-! The inverse limit as a shelf on the 2-adic integers. -/
namespace Laver.Dynamics.Words
open PadicInt Set Metric

noncomputable section
local instance : MeasurableSpace ℤ_[2] := borel _
local instance : BorelSpace ℤ_[2] := ⟨rfl⟩

theorem residue_ext {x y : ℤ_[2]} (h : ∀ n, residue n x = residue n y) : x = y :=
  ext_of_toZModPow.mp fun n ↦ ZMod.val_injective _ (h n)

private theorem close_iff (x y : ℤ_[2]) (n : ℕ) :
    dist x y ≤ ((2 : ℕ) : ℝ)^(-(n:ℤ)) ↔ residue n x = residue n y := by
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact (ZMod.val_injective _).eq_iff.symm

theorem residue_num (n i : ℕ) : residue n i = i % 2^n := by
  rw [residue, map_natCast, ZMod.val_natCast]

private theorem exists_output (a x : ℤ_[2]) : ∃ y, ∀ n, residue n y = rowOutput a x n := by
  let S := fun n ↦ {y | residue n y = rowOutput a x n}
  have point (n : ℕ) : residue n (rowOutput a x n) = rowOutput a x n := by
    rw [residue_num, rowOutput, Nat.mod_eq_of_lt (table_lt ..)]
  have closed (n : ℕ) : IsClosed (S n) := by
    have eq : S n = closedBall (rowOutput a x n : ℤ_[2]) (((2 : ℕ) : ℝ)^(-(n:ℤ))) := by
      ext y
      rw [mem_closedBall, close_iff, point]
      rfl
    rw [eq]
    exact isClosed_closedBall
  have sub (n : ℕ) : S (n+1) ⊆ S n := by
    intro y hy
    change residue (n+1) y = rowOutput a x (n+1) at hy
    change residue n y = rowOutput a x n
    rw [← haar_rows.reduce (Nat.le_succ n) y, hy, rowOutput_reduce (Nat.le_succ n)]
  obtain ⟨y,h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S sub
    (fun n ↦ ⟨_,point n⟩) (closed 0).isCompact closed
  exact ⟨y,mem_iInter.mp h⟩

def star (a x : ℤ_[2]) : ℤ_[2] := (exists_output a x).choose

theorem star_res (n : ℕ) (a x : ℤ_[2]) :
    residue n (star a x) = table n (residue n a) (residue n x) :=
  (exists_output a x).choose_spec n

theorem star_ld (a x y : ℤ_[2]) :
    star a (star x y) = star (star a x) (star a y) := by
  apply residue_ext
  intro n
  simp only [star_res]
  exact ld ..

theorem star_one (x : ℤ_[2]) : star x 1 = x+1 := by
  apply residue_ext
  intro n
  rw [star_res, ← Nat.cast_one (R := ℤ_[2]), residue_num, table_mod_right, table_one]
  unfold residue
  rw [map_add, map_natCast, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]

theorem continuous_star (a : ℤ_[2]) : Continuous (star a) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_neg_lt 2 hε
  refine ⟨((2 : ℕ) : ℝ)^(-(n:ℤ)), by positivity, fun y hy ↦ lt_of_le_of_lt ((close_iff _ _ n).mpr ?_) hn⟩
  rw [star_res, star_res, (close_iff _ _ n).mp hy.le]

theorem last_res {m n : ℕ} (le : n ≤ m) :
    residue m (-((2^n : ℕ) : ℤ_[2])) = 2^m - 2^n := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have eq : residue m (-((2^n : ℕ) : ℤ_[2])) = residue m ((2^m-2^n : ℕ) : ℤ_[2]) := by
    unfold residue
    rw [map_neg, map_natCast, map_natCast, Nat.cast_sub bound, ZMod.natCast_self, zero_sub]
  rw [eq, residue_num, Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))]

theorem star_cut {x y : ℤ_[2]} {n : ℕ} (h : residue n x = residue n y) :
    star (-((2^n : ℕ) : ℤ_[2])) x = star (-((2^n : ℕ) : ℤ_[2])) y := by
  apply residue_ext
  intro k
  let m := max k n
  have le : n ≤ m := le_max_right _ _
  have hi : k ≤ m := le_max_left _ _
  rw [← haar_rows.reduce hi, ← haar_rows.reduce hi (star _ y), star_res, star_res, last_res le]
  apply congrArg (· % 2^k)
  apply final_segment le
  rwa [haar_rows.reduce le, haar_rows.reduce le]

def EndRow (f : ℤ_[2] → ℤ_[2]) : Prop := ∀ x y, f (star x y) = star (f x) (f y)

variable {f : ℤ_[2] → ℤ_[2]}

theorem EndRow.zero (h : EndRow f) : f 0 = 0 := by
  have z : star 0 0 = 0 := by
    apply residue_ext
    intro n
    rw [star_res]
    simp [residue]
  apply residue_ext
  intro n
  have e := congrArg (residue n) (h 0 0)
  rw [z, star_res] at e
  have t := table_rise (haar_rows.lt n (f 0)) (residue n (f 0))
  rw [← e] at t
  simpa [residue] using t

theorem EndRow.succ (h : EndRow f) (x : ℤ_[2]) : f (x+1) = star (f x) (f 1) := by
  rw [← star_one, h x 1]

theorem EndRow.nat (h : EndRow f) (i : ℕ) : f i = star (f 1-1) i := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, h.zero]
    apply residue_ext
    intro n
    rw [star_res]
    simp [residue]
  | succ i ih =>
    rw [Nat.cast_succ, h.succ, ih, ← star_one (i : ℤ_[2]), star_ld,
      star_one (f 1-1), sub_add_cancel]

theorem EndRow.cut (h : EndRow f) (n : ℕ) : residue n (f (-((2^n : ℕ) : ℤ_[2]))) = 0 := by
  let e : ℤ_[2] := (2^n : ℕ)
  let g := fun i : ℕ ↦ residue n (f (-(e+e) + i))
  have u := periodic (residue n (f 1-1)) g (haar_rows.lt n _)
  have step (i : ℕ) : g (i+1) = table n (g i) (table n (residue n (f 1-1)) 1) := by
    have one : table n (residue n (f 1-1)) 1 = residue n (f 1) := by
      have a := star_res n (f 1-1) 1
      rw [star_one, sub_add_cancel, ← Nat.cast_one (R := ℤ_[2]), residue_num, table_mod_right] at a
      exact a.symm
    unfold g
    rw [Nat.cast_succ, ← add_assoc, h.succ, star_res, one]
  specialize u step
  unfold g at u
  rw [Nat.cast_add, show -(e+e)+((2^n:ℕ) : ℤ_[2]) = -e by dsimp [e]; abel,
    show -(e+e)+(((2^n:ℕ) : ℤ_[2])+((2^n:ℕ) : ℤ_[2])) = 0 from neg_add_cancel _, h.zero] at u
  simpa [residue,e] using u.symm

theorem EndRow.reduce (h : EndRow f) {x y : ℤ_[2]} {n : ℕ} (eq : residue n x = residue n y) :
    residue n (f x) = residue n (f y) := by
  have u := congrArg (fun z ↦ residue n (f z)) (star_cut eq)
  rw [h _ _, h _ _, star_res, star_res, h.cut, table_zero, table_zero,
    Nat.mod_eq_of_lt (haar_rows.lt ..), Nat.mod_eq_of_lt (haar_rows.lt ..)] at u
  exact u

theorem EndRow.translation (h : EndRow f) : f = star (f 1-1) := by
  funext x
  apply residue_ext
  intro n
  have hi := haar_rows.lt n x
  have eq : residue n x = residue n (residue n x) := by rw [residue_num, Nat.mod_eq_of_lt hi]
  rw [h.reduce eq, h.nat, star_res, star_res, ← eq]

theorem translations (f : ℤ_[2] → ℤ_[2]) :
    EndRow f ↔ ∃! a, f = star a := by
  constructor
  · intro h
    refine ⟨_, h.translation, fun a ha ↦ ?_⟩
    rw [ha, star_one, add_sub_cancel_right]
  · rintro ⟨a,rfl,_⟩
    exact star_ld a

theorem EndRow.continuous (h : EndRow f) : Continuous f :=
  by rw [h.translation]; exact continuous_star _

theorem EndRow.identity (h : EndRow f) (sur : Function.Surjective f) : f = id := by
  obtain ⟨x,hx⟩ := sur (f 1-1)
  have b : f 1-1 = 0 := by
    apply residue_ext
    intro n
    have eq := congrArg (residue n) ((congrFun h.translation x).symm.trans hx)
    rw [star_res] at eq
    have t := table_rise (haar_rows.lt n (f 1-1)) (residue n x)
    rw [eq] at t
    simpa [residue] using t
  rw [h.translation,b]
  funext y
  apply residue_ext
  intro n
  rw [star_res, show residue n 0 = 0 by simp [residue], table_zero,
    Nat.mod_eq_of_lt (haar_rows.lt ..)]
  rfl

private def coords (x : ℤ_[2]) := fun n ↦ residue n x

private theorem coords_inj : Function.Injective coords :=
  fun _ _ h ↦ residue_ext (congrFun h)

private theorem coords_star (a : ℤ_[2]) : coords ∘ star a = rowOutput a := by
  funext x n
  exact star_res n a x

theorem imageSize_star (a : ℤ_[2]) : imageSize a = (range (star a)).encard.toENNReal := by
  rw [imageSize, ← coords_star, Set.range_comp, coords_inj.encard_image]

open MeasureTheory MeasureTheory.Measure

theorem star_injective_dim : dimH {a | Function.Injective (star a)} ≤ 11/12 := by
  refine (dimH_mono ?_).trans injective_dim
  intro a ha
  change Function.Injective (rowOutput a)
  rw [← coords_star]
  exact coords_inj.comp ha

end
end Laver.Dynamics.Words
