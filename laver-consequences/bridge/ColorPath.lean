import ColorCompact

/-! Direct standard-model proof of the remaining bar statement from
the infinite sums and products theorem, without its finite version. -/
namespace Consequences.ColorBar
open ZOmega FiniteTypes.Lev
open TraceFormula SearchTrace ColorArithmetic Hindman

variable {p : Nat → Nat} {r k : Nat}

def Path (p : Nat → Nat) := p 0 = 1 ∧ ∀ k, ∃ b, b < 2 ∧ p (k+1) = 2*p k+b

theorem level (h : Path p) (k) : depth (p k) k := by
  induction k with
  | zero => rw [h.1]; unfold depth; decide
  | succ k ih =>
    obtain ⟨b,lt,e⟩ := h.2 k
    rw [e]
    exact deeper ih lt

theorem large (h : Path p) (k) : k < p k :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (level h k).1

theorem stable (h : Path p) {i} (hi : i < k) :
    digit (p k) 2 (k-(i+1)) = digit (p (i+1)) 2 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = i
    · subst k; rw [Nat.sub_self]
    obtain ⟨b,lt,eq⟩ := h.2 k
    rw [eq,show k+1-(i+1) = k-(i+1)+1 by omega,bit _ _ _ lt,ih (by omega)]

theorem read (h : Path p) (hr : 0 < r) {c : Nat → Fin r}
    (ok : agrees r (p k) (p k) (fun z ↦ (c z).val)) (z a : Nat)
    (ha : a < r) (le : (z+1)*r ≤ k) :
    digit (p (z*r+a+1)) 2 0 = 1 ↔ (c z).val = a := by
  obtain ⟨j,_,bounds,bits⟩ := ok
  have eq : j = k := by
    have u := level h k
    rcases Nat.lt_trichotomy j k with t|t|t
    · exact False.elim (Nat.not_le_of_lt bounds.2
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) u.1))
    · exact t
    exact False.elim (Nat.not_le_of_lt u.2
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) t) bounds.1))
  subst j
  rw [Nat.succ_mul] at le
  have lo : z*r+a < k := by omega
  have div : (z*r+a)/r = z := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hr,Nat.div_eq_of_lt ha,Nat.zero_add]
  have rem : (z*r+a)%r = a := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  have t := bits _ lo (by rw [div]; have := large h k
                          have := Nat.le_mul_of_pos_right z hr; omega)
  rwa [stable h lo,div,rem] at t

theorem sub_bounds {xs : List Nat} (pos : ∀ x ∈ xs, 0 < x)
    (s : List Nat) (sub : s.Sublist xs) :
    s.sum ≤ xs.sum ∧ s.prod ≤ xs.prod ∧ 1 ≤ s.prod ∧ (s ≠ [] → 1 ≤ s.sum) := by
  induction xs generalizing s with
  | nil => simp [List.sublist_nil.mp sub]
  | cons a xs ih =>
    have ha := pos a List.mem_cons_self
    have step := ih (fun x hx ↦ pos x (List.mem_cons_of_mem _ hx))
    rcases List.sublist_cons_iff.mp sub with l|⟨ys,rfl,l⟩
    · obtain ⟨u,v,w,t⟩ := step _ l
      have := Nat.le_mul_of_pos_left xs.prod ha
      simp only [List.sum_cons,List.prod_cons]
      exact ⟨by omega,by omega,w,t⟩
    obtain ⟨u,v,w,_⟩ := step _ l
    simp only [List.sum_cons,List.prod_cons]
    exact ⟨by omega,Nat.mul_le_mul_left a v,Nat.mul_pos ha w,by omega⟩

theorem meets (bare : Bare) (h : Path p) (r : Nat) : ∃ k, covered r (p k) (p k) := by
  by_cases hr : 0 < r
  · apply Classical.byContradiction
    intro no
    have bad (k) : ∃ c : Nat → Fin r,
        agrees r (p k) (p k) (fun z ↦ (c z).val) ∧ ¬found r (p k) c := by
      apply Classical.byContradiction
      intro hyp
      exact no ⟨k,(spec hr).mpr ⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) (large h k),
        fun c ok ↦ Classical.byContradiction fun f ↦ hyp ⟨c,ok,f⟩⟩⟩
    let c k := Classical.choose (bad k)
    have ok k := (Classical.choose_spec (bad k)).1
    let f z := c ((z+1)*r) z
    have agree (z k) (t : (z+1)*r ≤ k) : c k z = f z :=
      Fin.ext ((read h hr (ok k) z _ (f z).isLt t).mp
        ((read h hr (ok ((z+1)*r)) z _ (f z).isLt (Nat.le_refl _)).mpr rfl))
    obtain ⟨l,len,pos,ord,a,w⟩ := bare _ (List.finRange _) f (fun _ ↦ List.mem_finRange _) r
    let k := (l.sum+l.prod+1)*r
    have room := Nat.le_trans (Nat.le_mul_of_pos_right (l.sum+l.prod+1) hr)
      (Nat.le_of_lt (large h k))
    apply (Classical.choose_spec (bad k)).2
    refine ⟨l,len,pos,ord,⟨a,?_⟩,?_⟩
    · intro s sub ne
      obtain ⟨sum,prod,_⟩ := sub_bounds pos s sub
      exact ⟨(agree _ _ (Nat.mul_le_mul_right r (by omega))).trans (w s sub ne).1,
        (agree _ _ (Nat.mul_le_mul_right r (by omega))).trans (w s sub ne).2⟩
    intro s sub ne
    obtain ⟨u,v,w,t⟩ := sub_bounds pos s sub
    exact ⟨t ne,by omega,w,by omega⟩
  exact ⟨0,fun u ↦ False.elim (hr u)⟩

def barrier (r : Nat) (Y : Nat → Prop) :=
  (∃ z, z = 1 ∧ Y z) ∨ (∃ z, covered r z z ∧ ¬Y z) ∨
    ∃ z l u, (l = 2*z ∧ u = l+1) ∧ Y l ∧ Y u ∧ ¬Y z

theorem barrier_of_paths (r) (paths : ∀ p, Path p → ∃ k, covered r (p k) (p k))
    (Y : Nat → Prop) : barrier r Y := by
  classical
  by_cases start : Y 1
  · exact .inl ⟨1,rfl,start⟩
  by_cases step : ∃ z, Y (2*z) ∧ Y (2*z+1) ∧ ¬Y z
  · obtain ⟨z,a,b,c⟩ := step
    exact .inr (.inr ⟨z,_,_,⟨rfl,rfl⟩,a,b,c⟩)
  let bit (z : Nat) := if Y (2*z) then 1 else 0
  let p (k : Nat) := Nat.rec (motive := fun _ ↦ Nat) 1 (fun _ z ↦ 2*z+bit z) k
  have path : Path p := ⟨rfl,fun k ↦ ⟨bit (p k),by unfold bit; split <;> decide,rfl⟩⟩
  have out (k : Nat) : ¬Y (p k) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      change ¬Y (2*p k + bit (p k))
      unfold bit
      split
      · exact fun u ↦ step ⟨_,by assumption,u,ih⟩
      · assumption
  obtain ⟨k,b⟩ := paths p path
  exact .inr (.inl ⟨_,b,out k⟩)

theorem bar_true (bare : Bare) : S.sat (Bar.bar D) S.empty := by
  simp only [Bar.bar,Model.sat_all,Bar.conclusion,either_iff,Bar.atRoot,Bar.leaf,Bar.fork,
    Model.sat,readD]
  intro x Y
  exact barrier_of_paths x (fun _ h ↦ meets bare h x) Y

#print axioms meets
#print axioms barrier_of_paths
#print axioms bar_true

open Bar Transfer ColorFormula

def fee (A : Form []) (Γ : Hyps []) := weight Γ + nodes A + weight (A.neg::Γ)

theorem cut {A : Form []} {Γ : Hyps []} (h : Proves A) (u : Refute (A::Γ)) :
    Refute Γ :=
  .cut A u (.thin (Δ := [A.neg]) (fun a ha ↦ by simp at ha; simp [ha]) h)

/-- Removing the two universal premises costs the supplied proofs
and the two extra cuts, including their thinning branches. -/
theorem pure_cost :
    ∃ k, Frame (premises formula D) k ∧
      costOf formula D k + fee (first formula D) [Bar.join D,(simple formula).neg] +
        fee (Bar.join D) [(simple formula).neg] = 1534483 ∧
      (Proves (bar D) → Proves (first formula D) → Proves (Bar.join D) →
        Proves (simple formula)) := by
  obtain ⟨k,f,e⟩ := price
  refine ⟨k,f,?_,fun b a j ↦ cut j (cut a (Bar.assemble f b))⟩
  rw [e]
  rfl

open Budget TreeColor in
theorem five {a b x j : Nat} (ha : a ≤ tower 249) (hb : b ≤ tower 249)
    (low : max x (3*j) ≤ tower 250) :
    K (max (a+695584) (b+1828046)) x j = 5 := by
  have small : 4096 ≤ tower 249 :=
    Nat.le_trans (show 4096 ≤ tower 4 from by decide) (tower_mono (by decide))
  have large := Budget.square (n := tower 249) (by omega)
  have gap := Nat.mul_le_mul_left (tower 249) small
  rw [Nat.pow_two] at large
  rw [← tower_succ] at large
  change 3 * (tower 249 * tower 249) < tower 250 at large
  apply K_five
  exact Nat.max_le.mpr ⟨by omega,low⟩

#print axioms pure_cost
#print axioms five

end Consequences.ColorBar
