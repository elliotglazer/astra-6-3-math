import UpperBound

/-! **Without Power Set.** The natural numbers of every model of ZF without Power
Set satisfy both schemes without delay. Each unbounded class keeps two places,
which are filled after the size of the next sample is known. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence (T)

namespace Uni
variable {M : Type u} [Uni M]

theorem Unb.mono {X Y : M → Prop} (h : ∀ x, IsOrd x → X x → Y x) (k : Unb X) : Unb Y := fun β o =>
  let ⟨x, a, b, c⟩ := k β o; ⟨x, a, b, h x a c⟩

/-- The ordinary requests of `t` up to `c` are in `C`. -/
def Col (E : M → M → Prop) (R : ℕ) (D c t C : M) : Prop := ∀ z, Rq E R D t z → z ε c ∨ z = c → z ε C

/-- A size that leaves room for all requests of a sample of size `n`. -/
noncomputable def room (R : ℕ) (n : Om M) : Om M := n + n + ((Nat.card (Kind R) : Om M) * (1 * (n+n) * (n+n)) +
  (Nat.card (Set (T R)) : Om M) * (1 * 1 * (n+n)) + (Nat.card (Set (T R)) : Om M) * ((1 + 1) * 1 * (n+n)))

/-- One finite set of ordinals has the ordinary requests of unboundedly many
members of each unbounded class. -/
theorem colors {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) {E : M → M → Prop} (hE : C2 E) (R : ℕ) {D : M} (fD : FO D) (c : Od M) :
    ∃ C, FO C ∧ ∀ Θ : Set (T R), ∀ a, a ε D → Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ ∧ Col E R D c.1 x C := by
  have := Existence.T.finite R
  have ht : ∀ Θ : Set (T R), C2 fun x y => ty Uni.mem E IsOrd R x y ∈ Θ := cl_tyO hE R
  have hr := cl_rq (R := R) hE
  have hc : C2 fun x C => Col E R D c.1 x C := by show Cl _; unfold Col; cl
  obtain ⟨d, nd, hd⟩ := fD.1
  obtain ⟨c', sc⟩ := axm.exists_succ c.1
  obtain ⟨p, hp⟩ := ex_fpow hW c'
  refine requests_any (ι := Set (T R)) (P := fun Θ a C => Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ ∧ Col E R D c.1 x C) (fun Θ => by have := ht Θ; show Cl _; unfold Unb; cl)
    (fun Θ a _ _ l h k => (h k).mono fun x _ h => ⟨h.1, fun z hz lz => l z (h.2 z hz lz)⟩) fD fun Θ a ha => ?_
  by_cases q : Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ
  · have := ht Θ
    have hFO := cl_FO (M := M)
    obtain ⟨y, _, h⟩ := fiber (X := fun x => ty Uni.mem E IsOrd R x a ∈ Θ) (R := fun x y => FO y ∧ Col E R D c.1 x y)
      (by show Cl _; cl) (by show Cl _; cl) p (Unb.iff.1 q) fun x _ => by
        obtain ⟨X, sX, hX⟩ := sz_one x.1
        obtain ⟨Q, fQ, _, hQ⟩ := ordinary (R := R) hE (p := ⟨d, nd⟩) hd sX
        obtain ⟨y, hy⟩ := sep (P := fun z => z ε c.1 ∨ z = c.1) (by show Cl _; cl) Q
        have fy : FO y := fQ.sub fun z hz => ((hy z).1 hz).1
        exact ⟨y, hp y fy.1 fun z hz => (sc z).2 ((hy z).1 hz).2, fy, fun z hz lz => (hy z).2 ⟨(hQ z).2 ⟨x.1, (hX _).2 rfl, hz⟩, lz⟩⟩
    obtain ⟨_, _, _, fy, _⟩ := h c
    exact ⟨y, fy, fun _ => Unb.iff.2 fun β => let ⟨x, l, a, b⟩ := h β; ⟨x, l, a, b.2⟩⟩
  · exact ⟨D, fD, fun k => absurd k q⟩

/-- **Reservation.** After `P` and `D`, a finite set `C` can be fixed before the
next sample. For any finite `K` there is then a next sample in which two members of
each unbounded class agree on `K`. Its members up to the maximum of `D`, and the
ordinary requests of all its members there, are in `C`. -/
theorem St.plan {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) {E : M → M → Prop} (hE : C2 E) {R : ℕ}
    (late : ∀ (Θ : Set (T R)) (a c : Od M), (∀ x : Od M, tyO E R x a ∈ Θ → x ≤ c) →
      ∃ t : Od M, c < t ∧ ∀ x : Od M, E t.1 x.1 ↔ tyO E R x a ∈ Θ) {P : M} (s : St W) (hP : ∀ x, x ε P → x ε s.D) (ne : ∃ a, a ε P)
    {n : Om M} (ln : s.n < n) (lr : room R s.n ≤ n) (num : ∀ t, t ε s.D → ∀ k : Om M, Rq E R P t k.1 → k < n)
    {c : Od M} (top : ∀ x : Od M, In s.D x → x ≤ c) :
    ∃ C, FO C ∧ ∀ K, FO K → ∃ s' : St W, s'.n = n ∧ (∀ x, x ε s.D → x ε s'.D) ∧
      Base (fun x y : Od M => E x.1 y.1) R (In P) (In s.D) (In s'.D) ∧
      Twin (fun x y : Od M => E x.1 y.1) R (In s.D) (In s'.D) (In K) ∧
      (∀ x, x ε s'.D → x ε n.1 ∨ x ε s.D ∨ (∃ t, t ε s.D ∧ Rq E R P t x) ∨ c.1 ε x) ∧
      (∀ x : Od M, x.1 ε s'.D → x ≤ c → x.1 ε C) ∧ ∀ t, t ε s'.D → Col E R s.D c.1 t C := by
  have hr := cl_rq (R := R) hE
  have WD : W.1 ε s.D := (s.mem _).2 (.inr s.om)
  have Wc : W ≤ c := top W WD
  obtain ⟨Q1, f1, z1, h1⟩ := ordinary (R := R) hE (s.sz.sub hP) s.sz
  obtain ⟨Q2, f2, z2, l2, h2⟩ := rows hE late s.fo s.sz c
  obtain ⟨V, hV⟩ := ex_un2 Q1 Q2
  have fV := f1.un f2 hV
  -- the part of the sample that does not depend on `K`
  obtain ⟨Z', hZ'⟩ := ex_un2 n.1 s.D
  obtain ⟨Z, hZ⟩ := ex_un2 Z' V
  have fn : FO n.1 := ⟨fi_num _ n.2, fun x hx => num_ord x (num_mem _ n.2 x hx)⟩
  have fZ : FO Z := (fn.un s.fo hZ').un fV hZ
  obtain ⟨z, nz, sZ⟩ := fZ.1
  obtain ⟨C1, g1, _, k1⟩ := ordinary (R := R) hE (d := ⟨z, nz⟩) s.sz sZ
  obtain ⟨C2, g2, k2⟩ := colors hW hE R s.fo c
  obtain ⟨C', hC'⟩ := ex_un2 C1 C2
  obtain ⟨C, hC⟩ := ex_un2 C' Z
  have hY : Uni.C1 fun x => Col E R s.D c.1 x C := by show Cl _; unfold Col; cl
  have unb : ∀ Θ : Set (T R), ∀ a, a ε s.D → Unb (fun x => ty Uni.mem E IsOrd R x a ∈ Θ) →
      Unb fun x => ty Uni.mem E IsOrd R x a ∈ Θ ∧ Col E R s.D c.1 x C := fun Θ a ha h =>
    (k2 Θ a ha h).mono fun x _ h => ⟨h.1, fun z hz lz => (hC z).2 (.inl ((hC' z).2 (.inr (h.2 z hz lz))))⟩
  refine ⟨C, (g1.un g2 hC').un fZ hC, fun K fK => ?_⟩
  obtain ⟨p, hp⟩ := ex_fpow hW K
  obtain ⟨Q3, f3, z3, l3, h3⟩ := pairs (R := R) hE hY (K := K) (p := p) (fun t => by
      obtain ⟨y, hy⟩ := sep (P := fun k => E t.1 k) (by show Cl _; cl) K
      exact ⟨y, hp y (fK.1.sub y fun k hk => ((hy k).1 hk).1) fun k hk => ((hy k).1 hk).1, hy⟩) s.sz c unb
  obtain ⟨Q, hQ⟩ := ex_un2 V Q3
  have big : ∀ {x}, c.1 ε x → ¬Num Uni.mem x := fun {x} h k =>
    absurd (show c < W from (hW _).2 (num_mem x k _ h)) (not_lt.2 Wc)
  obtain ⟨s', rfl, sub, ans, cases⟩ := s.next hW (fV.un f3 hQ) (Sz.un (Sz.un z1 z2 hV) z3 hQ) hY (fun β => by
      obtain ⟨x, l, h⟩ := Unb.iff.1 (unb Set.univ W.1 WD fun β o => let ⟨x, l, _⟩ := exists_gt ⟨β, o⟩; ⟨x.1, x.2, l, trivial⟩) β
      exact ⟨x, l, h.2⟩) Wc ln lr fun k hk => by
    rcases (hQ _).1 hk with hk | hk
    · rcases (hV _).1 hk with hk | hk
      · obtain ⟨t, ht, r⟩ := (h1 _).1 hk; exact num t ht k r
      · exact absurd k.2 (big (l2 _ hk))
    · exact absurd k.2 (big (l3 _ hk).1)
  have a1 : ∀ x, x ε Q1 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inl ((hV x).2 (.inl hx))))
  have a2 : ∀ x, x ε Q2 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inl ((hV x).2 (.inr hx))))
  have a3 : ∀ x, x ε Q3 → x ε s'.D := fun x hx => ans x ((hQ x).2 (.inr hx))
  have cs : ∀ x, x ε s'.D → x ε Z ∨ (c.1 ε x ∧ Col E R s.D c.1 x C) := fun x hx => by
    rcases cases x hx with h | h | h | h
    · exact .inl ((hZ x).2 (.inl ((hZ' x).2 (.inl h))))
    · exact .inl ((hZ x).2 (.inl ((hZ' x).2 (.inr h))))
    · rcases (hQ x).1 h with h | h
      · exact .inl ((hZ x).2 (.inr h))
      · exact .inr (l3 x h)
    · exact .inr h
  refine ⟨s', rfl, sub, base_of hE ne top (fun t ht z hz => a1 z ((h1 z).2 ⟨t, ht, hz⟩)) (fun x hx => ⟨a2 x hx, l2 x hx, f2.2 x hx⟩) h2,
    twin_of top (fun x hx => ⟨a3 x hx, (l3 x hx).1, f3.2 x hx⟩) h3, fun x hx => ?_, fun x hx l => ?_, fun t ht => ?_⟩
  · refine (cases x hx).imp id (Or.imp id fun h => ?_)
    rcases h with h | h
    · rcases (hQ x).1 h with h | h
      · exact ((hV x).1 h).imp (h1 x).1 (l2 x)
      · exact .inr (l3 x h).1
    · exact .inr h.1
  · rcases cs x.1 hx with h | h
    · exact (hC _).2 (.inr h)
    · exact absurd (show c < x from h.1) (not_lt.2 l)
  · rcases cs t ht with h | h
    · exact fun z hz _ => (hC z).2 (.inl ((hC' z).2 (.inl ((k1 z).2 ⟨t, h, hz⟩))))
    · exact h.2

/-- Samples before `j` are chosen, and sample `j` can still be adapted to any
finite set. -/
def Pl {W : Od M} (E : M → M → Prop) (d j : ℕ) (n : ℕ → Om M) : Prop :=
  ∃ (s : ℕ → St W) (F : St W) (C : M) (c : Od M), FO C ∧ (In F.D c ∧ ∀ x : Od M, In F.D x → x ≤ c) ∧ ∀ K, FO K →
    ∃ s' : ℕ → St W, (∀ i < j, s' i = s i) ∧ (∀ i ≤ j, (s' i).n = n i) ∧ Ch E d j s' ∧ s' (j-1) = F ∧
      (∀ i, i + 2 ≤ j → Twin (fun x y : Od M => E x.1 y.1) d (In (s' i).D) (In (s' (i+1)).D) (In (s' (i+2)).D)) ∧
      (1 ≤ j → Twin (fun x y : Od M => E x.1 y.1) d (In F.D) (In (s' j).D) (In K)) ∧
      (∀ x : Od M, x.1 ε (s' j).D → x ≤ c → x.1 ε C) ∧ ∀ t, t ε (s' j).D → Col E d F.D c.1 t C

/-- The size of the next sample can be any large enough number. -/
theorem Pl.next {W : Od M} (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) {E : M → M → Prop} (hE : C2 E) {d : ℕ}
    (late : ∀ (Θ : Set (T d)) (a c : Od M), (∀ x : Od M, tyO E d x a ∈ Θ → x ≤ c) →
      ∃ t : Od M, c < t ∧ ∀ x : Od M, E t.1 x.1 ↔ tyO E d x a ∈ Θ) {j : ℕ} {n : ℕ → Om M} (h : Pl (W := W) E d j n) :
    ∃ b, ∀ y, b < y → ∀ n', (∀ i ≤ j, n' i = n i) → n' (j+1) = y → Pl (W := W) E d (j+1) n' := by
  obtain ⟨_, F, C, c, fC, ⟨hc, top⟩, h⟩ := h
  obtain ⟨b, hb⟩ := fC.1.bound
  refine ⟨max (n j) (max b (room d (n j))), fun y hy n' hn hy' => ?_⟩
  have l1 := (le_max_left _ _).trans_lt hy
  have hy := (le_max_right _ _).trans_lt hy
  have fy : FO y.1 := ⟨fi_num _ y.2, fun x hx => num_ord x (num_mem _ y.2 x hx)⟩
  obtain ⟨K, hK⟩ := ex_un2 y.1 C
  obtain ⟨s, _, sn, ch, rfl, tw, tw', col, col'⟩ := h K (fy.un fC hK)
  have FG : ∀ x, x ε (s (j-1)).D → x ε (s j).D := by
    rcases j with _ | j
    · exact fun _ h => h
    · exact ch.sub j (by omega)
  have WF : W.1 ε (s (j-1)).D := ((s (j-1)).mem _).2 (.inr (s (j-1)).om)
  obtain ⟨g, hg, topg⟩ := (s j).fo.max ⟨_, FG _ WF⟩
  have e : (s j).n = n j := sn j le_rfl
  obtain ⟨C', fC', k⟩ := (s j).plan hW hE late (P := (s (j-1)).D) FG ⟨_, WF⟩ (n := y) (e ▸ l1)
    (e ▸ (le_max_right _ _).trans hy.le) (fun t ht k r => (hb k (col' t ht k.1 r (.inl (num_lt k.2 c.2 fun nc => by
      have := top W WF
      exact absurd (show c < W from (hW _).2 nc) (not_lt.2 this))))).trans ((le_max_left _ _).trans_lt hy)) topg
  refine ⟨s, s j, C', g, fC', ⟨hg, topg⟩, fun K' fK' => ?_⟩
  obtain ⟨H, rfl, k1, k2, k3, k4, k5, k6⟩ := k K' fK'
  have old : ∀ i ≤ j, Function.update s (j+1) H i = s i := fun i hi => Function.update_of_ne (by omega) _ _
  have new : Function.update s (j+1) H (j+1) = H := Function.update_self _ _ _
  have cs : ∀ i < j+1, i < j ∨ i = j := fun i hi => by omega
  refine ⟨Function.update s (j+1) H, fun i hi => old i (by omega), fun i hi => ?_, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    old _ (by omega), fun i hi => ?_, fun _ => ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge i (j+1) with hi | hi
    · rw [old i (by omega), hn i (by omega)]; exact sn i (by omega)
    · obtain rfl : i = j+1 := by omega
      rw [new, hy']
  · rcases cs i hi with hi | rfl
    · rw [old i hi.le, old (i+1) hi]; exact ch.lt i hi
    · rw [old _ le_rfl, new, e]; exact l1
  · rcases cs i hi with hi | rfl
    · rw [old i hi.le, old (i+1) hi]; exact ch.sub i hi
    · rw [old _ le_rfl, new]; exact k1
  · rcases cs i hi with hi | rfl
    · rw [old i hi.le, old (i+1) hi, old (i-1) (by omega)]; exact ch.base i hi
    · rw [old _ le_rfl, new, old (i-1) (by omega)]; exact k2
  · rcases Nat.lt_or_ge (i+1) j with hi' | hi'
    · rw [old i (by omega), old (i+1) (by omega), old (i+2) (by omega)]; exact tw i (by omega)
    · obtain rfl : j = i+1 := by omega
      rw [old i (by omega), old (i+1) (by omega), new]
      intro a c' ha hc' Θ hu
      obtain ⟨u, v, i1, i2, i3, i4, i5⟩ := tw' (by omega) a c' ha hc' Θ hu
      refine ⟨u, v, i1, i2, i3, i4, fun k hk l => i5 k ((hK _).2 ?_) l⟩
      have lc : k ≤ c := l.trans (top _ hc')
      rcases k4 k.1 hk with r | r | ⟨t, ht, r⟩ | r
      · exact .inl r
      · exact .inr (col k r lc)
      · exact .inr (col' t ht k.1 r (le_def.1 lc))
      · exact absurd (show g < k from r) (not_lt.2 (lc.trans (topg _ (FG _ hc))))
  · rw [new]; exact k3
  · rw [new]; exact k5
  · rw [new]; exact k6

end Uni
open Uni
universe u

/-- Without Power Set the same is true for lists without delay. -/
theorem eventual_shadow_minus (M : Type u) [Uni M] : EventualOf (Om M) fun C => Nonempty (Shadow C 0 (Od M)) := by
  intro d x hx
  obtain ⟨W, hW⟩ := exists_om M
  obtain ⟨E, hE, low, late⟩ := exists_rows M d
  have key : ∀ k ≤ d, ∀ n : ℕ → Om M, 0 < n 0 → Pl (W := W) E d (d-k) n → Eventually (Om M) (fun C => Nonempty (Shadow C 0 (Od M))) d k n := by
    intro k
    induction k with
    | zero =>
      rintro _ n p ⟨_, F, _, _, fC, _, h⟩
      obtain ⟨s, _, sn, ch, _, tw, _⟩ := h F.D F.fo
      obtain ⟨C, c, k⟩ := exists_ilist hW hE low (by rw [sn 0 (Nat.zero_le _)]; exact p) ch (m := 0) fun i hi => by
        rw [Nat.add_zero, min_eq_left hi]; exact tw i hi
      exact ⟨C, c, fun i hi => (k i).trans (sn i hi)⟩
    | succ k ih =>
      intro hk n p h
      obtain ⟨b, hb⟩ := h.next hW hE late
      refine ⟨b, fun y hy => ih (by omega) _ (by rw [Function.update_of_ne (by omega)]; exact p) ?_⟩
      have j : d - k = d - (k+1) + 1 := by omega
      have := hb y hy (Function.update n (d-k) y) (fun i hi => Function.update_of_ne (by omega) _ _) (by rw [← j]; exact Function.update_self _ _ _)
      rwa [← j] at this
  obtain ⟨s, e⟩ := St.start hW x hx
  obtain ⟨c, hc, top⟩ := s.fo.max ⟨W.1, (s.mem _).2 (.inr s.om)⟩
  obtain ⟨Q, fQ, _, hQ⟩ := ordinary (R := d) hE s.sz s.sz
  obtain ⟨C, hC⟩ := ex_un2 s.D Q
  refine key d le_rfl _ hx ?_
  rw [Nat.sub_self]
  exact ⟨fun _ => s, s, C, c, s.fo.un fQ hC, ⟨hc, top⟩, fun K _ => ⟨fun _ => s, fun _ _ => rfl, fun _ _ => e,
    ⟨fun i hi => by omega, fun i hi => by omega, fun i hi => by omega⟩, rfl, fun i hi => by omega, fun h => by omega,
    fun x hx _ => (hC _).2 (.inl hx), fun t ht z hz _ => (hC z).2 (.inr ((hQ z).2 ⟨t, ht, hz⟩))⟩⟩

/-- **The eventual scheme without delay holds at the natural numbers of every
model of ZF without Power Set.** -/
theorem eventual_omega_minus (M : Type u) [Uni M] : Eventual (Om M) 0 :=
  (eventual_shadow_minus M).mono fun _ ⟨s⟩ => s.passes

theorem selection_omega_minus (M : Type u) [Uni M] : Selection (Om M) 0 := (eventual_omega_minus M).selection

theorem SelectionProves.zf_minus {σ : ArFml Empty 0} (h : SelectionProves.{u} 0 σ) : ZFminusProves.{u} σ := fun M mem ax =>
  letI : Uni M := ⟨mem, ax⟩
  (Om.omega_iff (M := M) σ).2 (h (Om M) (selection_omega_minus M))
theorem EventualProves.zf_minus {σ : ArFml Empty 0} (h : EventualProves.{u} 0 σ) : ZFminusProves.{u} σ := fun M mem ax =>
  letI : Uni M := ⟨mem, ax⟩
  (Om.omega_iff (M := M) σ).2 (h (Om M) (eventual_omega_minus M))

/-- **Without delay the scheme has the same arithmetic consequences as ZFC without
Power Set.** -/
theorem selection_iff_zfcMinus (σ : ArFml Empty 0) : SelectionProves.{u} 0 σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax => h.zf_minus M mem ax.toZFminus, fun h _ _ _ _ _ _ k => zfcMinus_arithmetic k h⟩
theorem eventual_iff_zfcMinus (σ : ArFml Empty 0) : EventualProves.{u} 0 σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax => h.zf_minus M mem ax.toZFminus, fun h _ _ _ _ _ _ k => zfcMinus_arithmetic_eventual k h⟩

/-- **Without Power Set too, choice proves no new arithmetic.** -/
theorem zfMinus_iff_zfcMinus (σ : ArFml Empty 0) : ZFminusProves.{u} σ ↔ ZFCminusProves.{u} σ :=
  ⟨fun h M mem ax => h M mem ax.toZFminus, fun h => SelectionProves.zf_minus ((selection_iff_zfcMinus σ).2 h)⟩

end Samples
