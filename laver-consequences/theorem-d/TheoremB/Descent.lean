import TheoremB.Coefficients
import TheoremB.Slots

/-! Polynomial descent with a monomial pivot. The slots may include unused labels. -/

namespace TheoremB.Polys
open Polynomial Finset Progression

variable {n m k s : ℕ} {v : List ℕ} {p : ℤ[X]} {a : ℤ}
abbrev Labels := ℕ → Finset ℤ

def box (b : ℕ) := (range (2*b+1)).image (fun j : ℕ ↦ (j : ℤ)-b)

theorem mem_box : a ∈ box n ↔ a.natAbs ≤ n := by
  simp only [box,mem_image,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · intro h; exact ⟨(a+n).toNat,by omega,by omega⟩

theorem box_size (b : ℕ) : (box b).card ≤ 2*b+1 :=
  card_image_le.trans_eq (card_range _)

structure Budget (v : List ℕ) (n : ℕ) (S : Labels) : Prop where
  len : v.length = 200
  count : ∀ j, 0 < j → j ≤ 200 → (S j).card ≤ slots v j
  bound : ∀ j, 0 < j → j ≤ 200 → ∀ a ∈ S j, a.natAbs ≤ n

structure Fits (n : ℕ) (p : ℤ[X]) : Prop where
  nz : p ≠ 0
  zero : p.coeff 0 = 0
  deg : p.natDegree ≤ 200
  bd : ∀ i, 2*(p.coeff i).natAbs+1 ≤ n

theorem Fits.pos (h : Fits n p) : 0 < p.natDegree := by
  by_contra! z
  exact h.nz ((eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero z)).trans (by rw [h.zero,C_0]))

def values (p : ℤ[X]) (d : ℕ) := p.eval (d : ℤ)

def allPolys (n : ℕ) : Family := fun f ↦ ∃ p, Fits n p ∧ f = values p

def covered (S : Labels) (n : ℕ) : Family := fun f ↦
  ∃ p, Fits n p ∧ p.leadingCoeff ∈ S p.natDegree ∧ f = values p

def legal (v : List ℕ) (n : ℕ) (F : Family) :=
  ∃ S, Budget v n S ∧ ∀ f, F f → covered S n f

theorem initial (hn : 1 ≤ n) : legal (List.replicate 200 n) n (allPolys n) := by
  refine ⟨fun _ ↦ box ((n-1)/2),⟨List.length_replicate,?_,?_⟩,?_⟩
  · intro j hj h
    rw [slots_full _ _ _ hj h]
    exact (box_size _).trans (by omega)
  · intro j _ _ a ha
    exact (mem_box.mp ha).trans (by omega)
  · rintro f ⟨p,hp,rfl⟩
    refine ⟨p,hp,mem_box.mpr ?_,rfl⟩
    unfold leadingCoeff
    have := hp.bd p.natDegree
    omega

variable {S : Labels}

private theorem pick (h : Budget v n S) (hk : 0 < k) (ku : k ≤ 200) :
    ∃ a : ℤ, a.natAbs ≤ n ∧ ((S k).erase a).card ≤ slots v k - 1 := by
  by_cases ex : (S k).Nonempty
  · obtain ⟨a,ha⟩ := ex
    exact ⟨a,h.bound k hk ku _ ha,(card_erase_of_mem ha).le.trans
      (Nat.sub_le_sub_right (h.count k hk ku) _)⟩
  · rw [not_nonempty_iff_eq_empty.mp ex]
    exact ⟨0,by simp,by simp⟩

def renew (S : Labels) (k m : ℕ) (a : ℤ) : Labels := fun j ↦
  if j < k then box (cap m) else if j = k then ((S k).erase a).image (fun z ↦ z-a) else S j

private theorem next_budget (h : Budget v n S) (nm : n ≤ m) (hm : 2 ≤ m)
    (eq : slots (down v (E m)) k = slots v k - 1)
    (len : (down v (E m)).length = v.length)
    (lo : ∀ j, 0 < j → j < k → slots v j = 0 ∧ slots (down v (E m)) j = E m)
    (hi : ∀ j, k < j → slots (down v (E m)) j = slots v j)
    (ha : a.natAbs ≤ n) (er : ((S k).erase a).card ≤ slots v k - 1) :
    Budget (down v (E m)) (E m) (renew S k m a) := by
  have fit := cap_fits hm
  refine ⟨len.trans h.len,?_,?_⟩
  · intro j hj ju
    unfold renew
    split
    next lt => rw [(lo j hj lt).2]; exact (box_size _).trans fit
    next ge =>
      split
      next e => rw [e,eq]; exact card_image_le.trans er
      next ne => rw [hi j (by omega)]; exact h.count j hj ju
  · intro j hj ju b hb
    unfold renew at hb
    split at hb
    · have := mem_box.mp hb; omega
    · split at hb
      next e =>
        subst j
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
        have := h.bound _ hj ju z (mem_of_mem_erase hz)
        unfold cap at fit
        omega
      · exact (h.bound _ hj ju _ hb).trans (nm.trans (E_gt m).le)

private theorem change_degree (hk : k ≤ p.natDegree) :
    (changePoly p s k a).natDegree ≤ p.natDegree := by
  unfold changePoly
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_sub_C,natDegree_taylor]
  exact max_le le_rfl ((natDegree_monomial_le a).trans hk)

private theorem new_label (hp : Fits n p) (mem : p.leadingCoeff ∈ S p.natDegree)
    (kp : k ≤ p.natDegree) (hq : Fits (E m) (changePoly p s k a))
    (hm : 2 ≤ m) (hs : s ≤ m) (nm : n ≤ m) (hk : 0 < k) (ha : a.natAbs ≤ n) :
    (changePoly p s k a).leadingCoeff ∈ renew S k m a (changePoly p s k a).natDegree := by
  let q := changePoly p s k a
  have eq : q.coeff p.natDegree = p.leadingCoeff - if k = p.natDegree then a else 0 := by
    simp only [q,changePoly,coeff_sub,coeff_monomial,coeff_C_of_ne_zero hp.pos.ne',
      sub_zero,coeff_taylor_natDegree]
  change q.leadingCoeff ∈ renew S k m a q.natDegree
  by_cases lt : q.natDegree < k
  · rw [renew,if_pos lt]
    exact mem_box.mpr (change_bound hp.deg
      (fun i ↦ by have := hp.bd i; omega) hs hm hk (ha.trans nm) _)
  have top : q.natDegree = p.natDegree := by
    have le : q.natDegree ≤ p.natDegree := change_degree kp
    by_contra ne
    have z := coeff_eq_zero_of_natDegree_lt (show q.natDegree < p.natDegree by omega)
    rw [eq, if_neg (by omega : k ≠ p.natDegree),sub_zero] at z
    exact hp.nz (leadingCoeff_eq_zero.mp z)
  have lc : q.leadingCoeff = p.leadingCoeff - if k = p.natDegree then a else 0 := by
    rw [leadingCoeff,top]; exact eq
  rw [renew,if_neg lt,lc]
  split
  next e =>
    have same := e.symm.trans top
    rw [if_pos same,same]
    apply mem_image.mpr
    refine ⟨_,mem_erase.mpr ⟨?_,mem⟩,rfl⟩
    intro h
    rw [if_pos same,h,sub_self] at lc
    exact hq.nz (leadingCoeff_eq_zero.mp lc)
  next ne =>
    rw [if_neg (by omega : k ≠ p.natDegree),sub_zero,top]
    exact mem

theorem descent : Descent legal where
  zero := by
    rintro v n F ⟨S,_,sub⟩ f hf
    obtain ⟨p,hp,_,rfl⟩ := sub _ hf
    simpa only [values,Nat.cast_zero,← coeff_zero_eq_eval_zero] using hp.zero
  reduce := by
    rintro v n F ⟨S,budget,sub⟩ ⟨g,hg⟩ hn
    have nz : v ≠ List.replicate v.length 0 := by
      intro eq
      obtain ⟨p,hp,h,_⟩ := sub _ hg
      have pos := (card_pos.mpr ⟨_,h⟩).trans_le (budget.count _ hp.pos hp.deg)
      rw [eq,slots_zero] at pos
      omega
    refine ⟨nz,?_⟩
    intro m nm
    obtain ⟨len,k,hk,ku,_,eq,lo,hi⟩ := reset_spec v (E m) nz
    have u := ku.trans_eq budget.len
    obtain ⟨a,ha,er⟩ := pick budget hk u
    have hm := hn.trans nm
    refine ⟨fun d ↦ a*(d : ℤ)^k,covered (renew S k m a) (E m),
      ⟨_,next_budget budget nm hm eq len lo hi ha er,fun _ h ↦ h⟩,
      fun _ _ hK _ hd ↦ pivot_size (ha.trans nm) u hm hK hd,?_⟩
    intro f hf s hs
    obtain ⟨p,hp,mem,rfl⟩ := sub _ hf
    have kp : k ≤ p.natDegree := by
      by_contra! lt
      have pos := (card_pos.mpr ⟨_,mem⟩).trans_le (budget.count _ hp.pos hp.deg)
      rw [(lo _ hp.pos lt).1] at pos
      omega
    let q := changePoly p s k a
    have ev : (fun d ↦ values p (d+s) - values p s - a*(d : ℤ)^k) = values q := by
      funext d
      simp [values,q,changePoly,taylor_eval,eval_monomial]
    dsimp only
    rw [ev]
    by_cases z : q = 0
    · right; rw [z]; funext d; simp [values]
    have hq : Fits (E m) q := by
      refine ⟨z,change_zero hk,(change_degree kp).trans hp.deg,?_⟩
      intro i
      have b : (q.coeff i).natAbs ≤ cap m := change_bound hp.deg
        (fun j ↦ by have := hp.bd j; omega) hs hm hk (ha.trans nm) _
      have := cap_fits hm
      omega
    exact Or.inl ⟨q,hq,new_label hp mem kp hq hm hs nm hk ha,rfl⟩

end TheoremB.Polys
