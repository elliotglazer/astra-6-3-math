import BoundedFormulas
import OmegaModel

/-! **An explicit sentence.** For every `d` there is a certificate for a list
with `d+1` samples. This holds in the natural numbers. With delay in the clause
on twins it is not a theorem of ZFC, and without delay it is not a theorem of
ZFC without Power Set. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Existence

/-- Finite relations on the natural numbers are definable. -/
theorem dfn_finite {n : ℕ} {P : (Fin n → ℕ) → Prop} (b : ℕ) (h : ∀ e, P e → ∀ i, e i < b) : Dfn P := by
  have all : ∀ {m} {Q : Fin m → (Fin n → ℕ) → Prop}, (∀ j, Dfn (Q j)) → Dfn fun e => ∀ j, Q j e := fun k =>
    (Dfn.fin fun j => (k j).not).not.iff fun _ => not_exists_not
  obtain ⟨m, ⟨g⟩⟩ := Finite.exists_equiv_fin (Fin n → Fin b)
  have : Dfn fun e : Fin n → ℕ => ∃ j : Fin m, (∀ i, e i = (g.symm j i).1) ∧ P fun i => (g.symm j i).1 :=
    .fin fun j => .and (all fun i => .eq (.var i) (.con _)) (.const _)
  refine this.iff fun e => ⟨fun ⟨j, a, p⟩ => (funext a : e = _) ▸ p, fun p => ⟨g fun i => ⟨e i, h e p i⟩, fun i => ?_, ?_⟩⟩
  · rw [g.symm_apply_apply]
  · rw [g.symm_apply_apply]; exact p

namespace Existence.Seq
variable {d : ℕ} (q : Seq d)

/-- The certificate given by a sequence of samples of ordinals. -/
noncomputable def rel (g : ∀ i, i ≤ d → Fin (q.choice.n i) ≃ {x | q.choice.Up i x}) : CRel ℕ where
  n i v := i ≤ d ∧ v = q.choice.n i
  D i x := i ≤ d ∧ q.choice.D i x
  E t x := q.choice.E t x
  G i k x := ∃ (h : i ≤ d) (hk : k < q.choice.n i), x = (g i h ⟨k, hk⟩).1
  Q i x y x' y' := i ≤ d ∧ ((q.choice.D i x ∧ q.choice.D i y) ∧ q.choice.D i x' ∧ q.choice.D i y') ∧
    typ (d-i) (q.φ x) (q.φ y) = typ (d-i) (q.φ x') (q.φ y')

theorem exists_cert (s : ℕ) (big : d < (q.S 0).n) : ∃ l K, d < l ∧ Cert s l d K ∧ K.Fin l := by
  have eq : ∀ i, i ≤ d → Nonempty (Fin (q.choice.n i) ≃ {x | q.choice.Up i x}) := fun i hi => by
    have fin : {x | q.choice.Up i x}.Finite := (Finset.finite_toSet (Finset.range (2 * q.choice.n d + 1))).subset fun x h =>
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (q.choice.up h).2))
    have := fin.to_subtype
    exact ⟨((Finite.equivFinOfCardEq (q.card hi))).symm⟩
  let g := fun i hi => (eq i hi).some
  let K := q.rel g
  let l := 2 * q.N + 1
  have N0 : (q.S 0).n ≤ q.N := q.n_mono (Nat.zero_le d)
  have nN : ∀ {i}, i ≤ d → q.choice.n i ≤ q.N := fun hi => q.n_mono hi
  have nd : q.choice.n d = q.N := rfl
  have Dl : ∀ {i x}, i ≤ d → q.choice.D i x → x < l := fun hi hx => Nat.lt_succ_of_le ((q.D_iff hi _).1 hx).1.2
  have D1 : ∀ {i x}, i ≤ d → q.choice.D i x → 1 ≤ x := fun hi hx => ((q.D_iff hi _).1 hx).1.1
  have mem : ∀ {i x}, i ≤ d → q.choice.D i x → q.φ x ∈ (q.S i).D := fun hi hx => ((q.D_iff hi _).1 hx).2
  have up : ∀ {i x}, q.choice.D i x → q.choice.D (i+1) x := q.choice.D_mono
  have upper : ∀ {i x}, i ≤ d → (q.choice.Up i x ↔ q.choice.D i x ∧ q.N < x) := fun {i x} hi => by
    have := nN hi
    unfold Choice.D
    rw [min_eq_left hi]
    constructor
    · intro h; exact ⟨.inr h, h.1⟩
    · rintro ⟨h | h, k⟩
      · omega
      · exact h
  have El : ∀ {t x}, q.choice.E t x → t < l ∧ x < l := fun h => ⟨Nat.lt_succ_of_le h.1.2.2, by have := h.1; omega⟩
  have rank : ∀ {i}, i + 2 ≤ d → d - (i+1) = d - (i+2) + 1 := fun h => by omega
  refine ⟨l, K, by omega, ?_, ?_⟩
  · refine
      { size := fun i _ hi => ⟨_, by have := nN hi; omega, hi, rfl⟩
        size_fun := fun i _ v _ w _ h h' => h.2.trans h'.2.symm
        start := fun v _ h => ⟨h.2 ▸ q.choice.pos, h.2 ▸ big.le⟩
        room := fun v _ h => by have := h.2; omega
        grow := fun i _ hi v _ w _ h h' => by rw [h.2, h'.2]; exact q.choice.grow hi
        low := fun i _ hi v _ h x _ h1 h2 => ⟨hi, .inl ⟨h1, by rw [min_eq_left hi]; exact h.2 ▸ h2⟩⟩
        mem := fun i _ hi v _ h w _ h' x _ hx => ?_
        mono := fun i _ hi x _ hx => ⟨hi, up hx.2⟩
        one := fun w _ h => ⟨Nat.zero_le d, .inr (by rw [Nat.zero_min, h.2]; exact q.choice.up_first)⟩
        row_lt := fun t _ x _ h => q.choice.E_lt h
        num := fun i _ hi v _ h w _ h' k _ hk => ?_
        num_onto := fun i _ hi v _ h w _ h' x _ hx l => ?_
        num_inj := ?_
        refl := fun i _ hi x _ y _ hx hy => ⟨hi, ⟨⟨hx.2, hy.2⟩, hx.2, hy.2⟩, rfl⟩
        symm := fun i _ hi x _ y _ x' _ y' _ h => ⟨hi, ⟨h.2.1.2, h.2.1.1⟩, h.2.2.symm⟩
        trans := fun i _ hi x _ y _ x' _ y' _ x'' _ y'' _ h h' => ⟨hi, ⟨h.2.1.1, h'.2.1.2⟩, h.2.2.trans h'.2.2⟩
        base := ?_
        wit := ?_
        first := ?_
        empty := ?_
        row := ?_
        twins := ?_ }
    · have a := (q.D_iff hi x).1 hx.2
      have hx := hx.2
      rw [h.2, h'.2]
      refine ⟨⟨a.1.1, by omega⟩, ?_⟩
      unfold Choice.D at hx
      rw [min_eq_left hi] at hx
      exact hx.imp (·.2) (·.1)
    · obtain rfl := h.2
      have := (g i hi ⟨k, hk⟩).2
      have u := (upper hi).1 this
      exact ⟨_, Dl hi u.1, ⟨hi, hk, rfl⟩, ⟨hi, u.1⟩, by rw [h'.2]; exact u.2⟩
    · obtain rfl := h.2
      have u := (upper hi).2 ⟨hx.2, by rw [h'.2] at l; exact l⟩
      let k := (g i hi).symm ⟨x, u⟩
      refine ⟨k.1, by have := k.2; have := nN hi; omega, k.2, hi, k.2, ?_⟩
      exact (congrArg Subtype.val ((g i hi).apply_symm_apply ⟨x, u⟩)).symm
    · rintro i _ hi k _ x _ k' _ x' _ ⟨_, hk, rfl⟩ ⟨_, hk', rfl⟩
      constructor
      · rintro rfl; rfl
      · intro e; exact congrArg (fun k : Fin _ => k.1) ((g i hi).injective (Subtype.ext e))
    · rintro i _ hi x _ y _ x' _ y' _ ⟨_, ⟨⟨hx, hy⟩, hx', hy'⟩, t⟩
      have t := typ_base t
      have b1 := iff_of_eq (Prod.ext_iff.1 t).1
      have b2 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).1
      have b3 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).1
      have b4 := iff_of_eq (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 t).2).2).2
      change q.φ x < q.φ y ↔ q.φ x' < q.φ y' at b1
      change q.φ y < q.φ x ↔ q.φ y' < q.φ x' at b2
      change Existence.E (q.φ y) (q.φ x) ↔ Existence.E (q.φ y') (q.φ x') at b3
      change Existence.E (q.φ x) (q.φ y) ↔ Existence.E (q.φ x') (q.φ y') at b4
      rw [q.lt_iff hi hi hx hy, q.lt_iff hi hi hx' hy'] at b1
      rw [q.lt_iff hi hi hy hx, q.lt_iff hi hi hy' hx'] at b2
      rw [← q.E_iff hi hi hy hx, ← q.E_iff hi hi hy' hx'] at b3
      rw [← q.E_iff hi hi hx hy, ← q.E_iff hi hi hx' hy'] at b4
      exact ⟨⟨b1, b2⟩, b4, b3⟩
    · rintro i _ hi x _ y _ x' _ y' _ ⟨⟨hx, hy⟩, hx', hy'⟩ _ ⟨_, _, t⟩ z' _ hz'
      rw [rank hi] at t
      have : (typ (d-(i+2)) (q.φ x') (q.φ z'), typ (d-(i+2)) (q.φ z') (q.φ y')) ∈
          (typ (d-(i+2)+1) (q.φ x) (q.φ y)).2 := by rw [t]; exact ⟨_, rfl⟩
      obtain ⟨w, ew⟩ := this
      obtain ⟨z, hz, z1, z2⟩ := (q.good (i+1)).wit _ (mem hx.1 hx.2) _ (mem hy.1 hy.2) w
      obtain ⟨z, dz, rfl⟩ := q.label hi hz
      exact ⟨z, Dl hi dz, ⟨hi, dz⟩, ⟨hi, ⟨⟨up hx.2, dz⟩, up hx'.2, hz'.2⟩, z1.trans (Prod.ext_iff.1 ew).1.symm⟩,
        ⟨hi, ⟨⟨dz, up hy.2⟩, hz'.2, up hy'.2⟩, z2.trans (Prod.ext_iff.1 ew).2.symm⟩⟩
    · rintro i _ hi a _ ha x _ hx
      obtain ⟨m, hm, mm, le⟩ := (q.good i).first _ (mem ha.1 ha.2) {typ (d-(i+2)) (q.φ x) (q.φ a)} ⟨q.φ x, rfl⟩
      obtain ⟨m, dm, rfl⟩ := q.label (by omega) hm
      exact ⟨m, Dl (by omega) dm, ⟨by omega, dm⟩, (q.le_iff (by omega) hi dm hx.2).1 (le _ rfl),
        hi, ⟨⟨up dm, up (up ha.2)⟩, hx.2, up (up ha.2)⟩, mm⟩
    · intro i _ hi
      obtain ⟨t, ht, lt, r⟩ := (q.tests q.vis_typ s).empty hi
      exact ⟨t, Dl (by omega) ht, ⟨⟨by omega, ht⟩, fun c _ hc => lt c hc.2⟩, fun x _ hx => r x hx.2⟩
    · rintro i _ hi a _ ha t _ ht y _ hy cl bd
      obtain ⟨c, hc, tc⟩ := q.choice.exists_top i
      let Θ : Set (T (d-(i+2))) := {τ | ∃ x, q.choice.D (i+2) x ∧ (q.choice.E t x ∨ x = y) ∧ τ = typ (d-(i+2)) (q.φ x) (q.φ a)}
      have Qi : ∀ {x x'}, q.choice.D (i+2) x → q.choice.D (i+2) x' → typ (d-(i+2)) (q.φ x) (q.φ a) = typ (d-(i+2)) (q.φ x') (q.φ a) →
          K.Q (i+2) x a x' a := fun hx hx' e => ⟨hi, ⟨⟨hx, up (up ha.2)⟩, hx', up (up ha.2)⟩, e⟩
      have key : ∀ x, q.choice.D (i+2) x → (q.φ x ∈ X Θ (q.φ a) ↔ (K.E t x ∨ K.Q (i+2) x a y a)) := fun x hx => by
        constructor
        · rintro ⟨x', hx', e' | rfl, e⟩
          · exact .inl (cl x' (Dl hi hx') ⟨hi, hx'⟩ x (Dl hi hx) ⟨hi, hx⟩ (Qi hx' hx e.symm) e')
          · exact .inr (Qi hx hx' e)
        · rintro (e | e)
          · exact ⟨x, hx, .inl e, rfl⟩
          · exact ⟨y, hy.2, .inr rfl, e.2.2⟩
      obtain ⟨t', ht', lt, r⟩ := (q.good i).row _ (mem ha.1 ha.2) _ (mem (by omega) hc) Θ fun x hx => by
        by_contra n
        obtain ⟨z, hz, mz, lz⟩ := (q.good i).far _ (mem ha.1 ha.2) _ (mem (by omega) hc) Θ ⟨x, hx, not_le.1 n⟩
        obtain ⟨z, dz, rfl⟩ := q.label (by omega) hz
        obtain ⟨c', _, hc', l'⟩ := bd z (Dl (by omega) dz) ⟨hi, up dz⟩ ((key z (up dz)).1 mz)
        have := (q.lt_iff (by omega) (by omega) hc dz).1 lz
        have := tc c' hc'.2
        omega
      obtain ⟨t', dt, rfl⟩ := q.label (by omega) ht'
      refine ⟨t', Dl (by omega) dt, ⟨⟨by omega, dt⟩, fun c' _ hc' => ?_⟩, fun x _ hx => ?_⟩
      · exact (tc c' hc'.2).trans_lt ((q.lt_iff (by omega) (by omega) hc dt).1 lt)
      · exact ((q.E_iff (by omega) hi dt hx.2).trans (r _)).trans (key x hx.2)
    · rintro i _ hi a _ ha x _ hx
      obtain ⟨c, hc, tc⟩ := q.choice.exists_top i
      have a2 := up (up ha.2)
      rcases (q.good i).twins _ (mem ha.1 ha.2) _ (mem (by omega) hc) {typ (d-(i+2)) (q.φ x) (q.φ a)} with
        ⟨g, hg, l⟩ | ⟨u, hu, v, hv, mu, mv, ne, e, _⟩
      · obtain ⟨g, dg, rfl⟩ := q.label (by omega) hg
        exact .inl ⟨g, Dl (by omega) dg, ⟨by omega, dg⟩, fun y _ hy h => (q.le_iff hi (by omega) hy.2 dg).1 (l _ h.2.2)⟩
      · obtain ⟨u, du, rfl⟩ := q.label (by omega) hu
        obtain ⟨v, dv, rfl⟩ := q.label (by omega) hv
        refine .inr ⟨u, Dl (by omega) du, v, Dl (by omega) dv, ⟨⟨by omega, du⟩, by omega, dv⟩,
          ⟨⟨hi, ⟨⟨up du, a2⟩, hx.2, a2⟩, mu⟩, hi, ⟨⟨up dv, a2⟩, hx.2, a2⟩, mv⟩, fun h => ne (congrArg _ h),
          fun j _ hj _ k _ hk ⟨c', _, hc', l'⟩ => ?_⟩
        have := tc c' hc'.2
        exact ((q.E_iff (by omega) hj du hk.2).trans (e _ ((q.le_iff hj (by omega) hk.2 hc).2 (by omega)))).trans
          (q.E_iff (by omega) hj dv hk.2).symm
  · have G : ∀ {i k x}, K.G i k x → i ≤ d ∧ k < q.N ∧ x < l := fun {i k x} ⟨hi, hk, e⟩ => by
      have := (upper hi).1 (g i hi ⟨k, hk⟩).2
      exact ⟨hi, hk.trans_le (nN hi), e ▸ Dl hi this.1⟩
    have Q : ∀ {i x y x' y'}, K.Q i x y x' y' → i ≤ d ∧ (x < l ∧ y < l) ∧ x' < l ∧ y' < l := fun h =>
      ⟨h.1, ⟨Dl h.1 h.2.1.1.1, Dl h.1 h.2.1.1.2⟩, Dl h.1 h.2.1.2.1, Dl h.1 h.2.1.2.2⟩
    have n : ∀ {i v}, K.n i v → i ≤ d ∧ v ≤ q.N := fun h => ⟨h.1, h.2 ▸ nN h.1⟩
    refine
      { n := fun h => by have := n h; omega
        D := fun h => ⟨by have := h.1; omega, (Dl h.1 h.2).le⟩
        E := fun h => ⟨(El h).1.le, (El h).2.le⟩
        G := fun h => by have := G h; omega
        Q := fun h => by have := Q h; omega
        dn := dfn_finite (l+1) fun e h => fun | 0 => by have := n h; omega | 1 => by have := n h; omega
        dD := dfn_finite (l+1) fun e h => fun | 0 => by have := h.1; omega | 1 => by have := Dl h.1 h.2; omega
        dE := dfn_finite (l+1) fun e h => fun | 0 => by have := El h; omega | 1 => by have := El h; omega
        dG := dfn_finite (l+1) fun e h => fun | 0 => by have := G h; omega | 1 => by have := G h; omega | 2 => by have := G h; omega
        dQ := dfn_finite (l+1) fun e h => fun
          | 0 => by have := Q h; omega | 1 => by have := Q h; omega | 2 => by have := Q h; omega
          | 3 => by have := Q h; omega | 4 => by have := Q h; omega }
end Existence.Seq

/-- In the natural numbers certificates exist for every `d` and every delay. -/
theorem exists_hasCert (s d : ℕ) : ∃ b, HasCert s b d := by
  obtain ⟨q, h⟩ := exists_seq (A := fun n => d < n) (fun m => ⟨max m (d+1), le_max_left _ _, (Nat.lt_succ_self d).trans_le (le_max_right _ _)⟩) d
  obtain ⟨l, K, hd, c, f⟩ := q.exists_cert s (h 0)
  exact c.has hd f

/-- A bound for a certificate bounds the sizes of a passing list. -/
theorem HasCert.exists_choice {s b d : ℕ} (h : HasCert s b d) :
    ∃ C : Choice d, C.Even ∧ C.Passes s ∧ d ≤ C.n 0 ∧ C.n d ≤ b :=
  let ⟨_, hl, hd, _, _, _, _, c⟩ := h
  let ⟨C, e, p, a, k⟩ := c.exists_choice hd
  ⟨C, e, p, a, k.trans hl.le⟩

/-- The formula for certificates with delay `s`. -/
noncomputable def certFml (s : ℕ) : ArFml Empty 2 := (exists_certFml s).choose
theorem certFml_bounded (s : ℕ) : (certFml s).Bounded := (exists_certFml s).choose_spec.1
theorem certFml_iff (s : ℕ) (N : Type) [CommSemiring N] [LinearOrder N] (d b : N) :
    (certFml s).Sat (fun c : Empty => (c.elim : N)) (push b (push d Fin.elim0)) ↔ HasCert s b d :=
  (exists_certFml s).choose_spec.2 N d b

/-- **The sentence**: for every `d` there is a certificate with delay `s`. -/
noncomputable def certSentence (s : ℕ) : ArFml Empty 0 := (certFml s).total

/-- Its meaning in a model of arithmetic. -/
theorem certSentence_iff (s : ℕ) (N : Type) [CommSemiring N] [LinearOrder N] :
    (certSentence s).True N ↔ ∀ d : N, ∃ b, HasCert s b d := by
  refine Iff.trans (not_exists_not (p := fun d : N => ∃ b, (certFml s).Sat (fun c : Empty => (c.elim : N)) (push b (push d Fin.elim0)))) ?_
  exact forall_congr' fun d => exists_congr fun b => certFml_iff s N d b

/-- **It is true.** -/
theorem certSentence_true (s : ℕ) : (certSentence s).True ℕ := (certSentence_iff s ℕ).2 (exists_hasCert s)

/-- **ZFC does not prove it**, if there is a delay. -/
theorem certSentence_not_zfc {s : ℕ} (hs : 1 ≤ s) : ¬ZFCProves.{0} (certSentence s) := fun h =>
  zfc_no_bound (certFml_bounded s) hs h fun d b t => ((certFml_iff s ℕ d b).1 t).exists_choice

/-- **ZFC without Power Set does not prove it**, for any delay. -/
theorem certSentence_not_zfcMinus (s : ℕ) : ¬ZFCminusProves.{0} (certSentence s) := fun h =>
  zfcMinus_no_bound (certFml_bounded s) h fun d b t => ((certFml_iff s ℕ d b).1 t).exists_choice

/-- So the threshold is strict if ZFC proves the sentence without delay. -/
theorem strict_of_zfc (h : ∀ (M : Type) [Uni M] (d : Om M), ZFC (Uni.mem (M := M)) → ∃ b, HasCert 0 b d) :
    ZFCProves.{0} (certSentence 0) ∧ ¬ZFCminusProves.{0} (certSentence 0) :=
  ⟨fun M mem ax =>
    letI : Uni M := ⟨mem, ax.toZF.toZFminus⟩
    (Om.omega_iff (M := M) _).2 ((certSentence_iff 0 (Om M)).2 fun d => h M d ax), certSentence_not_zfcMinus 0⟩

end Samples
