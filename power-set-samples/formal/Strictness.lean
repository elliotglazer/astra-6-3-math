import InnerChains
import Independence
import MotionThreshold

/-! **Strictness.** ZFC proves that there are certificates of every length for the
third sample. ZFC without Power Set does not. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples
open Peano

namespace Om
open Uni
variable {M : Type u} [Uni M]

/-- Bounded definable relations of three and five places are definable in arithmetic. -/
theorem d3_of_cl {P : M → M → M → Prop} (hP : C3 P) (b : Om M) (hb : ∀ x y z : Om M, P x.1 y.1 z.1 → (x ≤ b ∧ y ≤ b) ∧ z ≤ b) :
    Dfn fun v : Fin 3 → Om M => P (v 0).1 (v 1).1 (v 2).1 := by
  obtain ⟨J, hJ, e⟩ := cl_dfn3 (P := fun p x y : Om M => p = (x+y)*(x+y)+x) (by show Dfn _; ar)
  have d := d2_of_cl (P := fun p z => ∃ x y, (Num Uni.mem x ∧ Num Uni.mem y) ∧ J p x y ∧ P x y z) (by show Cl _; cl) (jj b b + b) fun p z ⟨x, y, ⟨hx, hy⟩, j, r⟩ => by
    have j := (e p ⟨x, hx⟩ ⟨y, hy⟩).1 j
    obtain ⟨⟨l1, l2⟩, l3⟩ := hb ⟨x, hx⟩ ⟨y, hy⟩ z r
    exact ⟨(j.trans_le (jj_mono l1 l2)).trans le_self_add, l3.trans le_add_self⟩
  refine (Dfn.of2 d (f := fun v : Fin 3 → Om M => (v 0 + v 1) * (v 0 + v 1) + v 0) (g := fun v => v 2)
    (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.var 0)) (.var 2)).iff fun v => ⟨?_, fun h => ⟨_, _, ⟨(v 0).2, (v 1).2⟩, (e _ _ _).2 rfl, h⟩⟩
  rintro ⟨x, y, ⟨hx, hy⟩, j, r⟩
  obtain ⟨h1, h2⟩ := jj_inj ((e _ ⟨x, hx⟩ ⟨y, hy⟩).1 j)
  rw [h1, h2]; exact r

theorem d5_of_cl {P : M → M → M → M → M → Prop} (hP : C5 P) (b : Om M)
    (hb : ∀ i x y x' y' : Om M, P i.1 x.1 y.1 x'.1 y'.1 → i ≤ b ∧ (x ≤ b ∧ y ≤ b) ∧ x' ≤ b ∧ y' ≤ b) :
    Dfn fun v : Fin 5 → Om M => P (v 0).1 (v 1).1 (v 2).1 (v 3).1 (v 4).1 := by
  obtain ⟨J, hJ, e⟩ := cl_dfn3 (P := fun p x y : Om M => p = (x+y)*(x+y)+x) (by show Dfn _; ar)
  have d := d3_of_cl (P := fun i p q => ∃ x y x' y', ((Num Uni.mem x ∧ Num Uni.mem y) ∧ Num Uni.mem x' ∧ Num Uni.mem y') ∧ (J p x y ∧ J q x' y') ∧ P i x y x' y')
    (by show Cl _; unfold C5 at hP
        refine .ex (.ex (.ex (.ex (.and (by cl) (.and (by cl) (.of5 hP (.var _) (.var _) (.var _) (.var _) (.var _)))))))) (jj b b + b) fun i p q ⟨x, y, x', y', ⟨⟨hx, hy⟩, hx', hy'⟩, ⟨j, j'⟩, r⟩ => by
    have j := (e p ⟨x, hx⟩ ⟨y, hy⟩).1 j
    have j' := (e q ⟨x', hx'⟩ ⟨y', hy'⟩).1 j'
    obtain ⟨l0, ⟨l1, l2⟩, l3, l4⟩ := hb i ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ r
    exact ⟨⟨l0.trans le_add_self, (j.trans_le (jj_mono l1 l2)).trans le_self_add⟩, (j'.trans_le (jj_mono l3 l4)).trans le_self_add⟩
  have j : ∀ i j : Fin 5, Tm fun v : Fin 5 → Om M => (v i + v j) * (v i + v j) + v i := fun i j =>
    .add (.mul (.add (.var i) (.var j)) (.add (.var i) (.var j))) (.var i)
  refine (Dfn.sub d (a := ![fun v : Fin 5 → Om M => v 0, fun v => (v 1 + v 2) * (v 1 + v 2) + v 1, fun v => (v 3 + v 4) * (v 3 + v 4) + v 3])
    fun | 0 => .var 0 | 1 => j 1 2 | 2 => j 3 4).iff fun v => ⟨?_, fun h => ⟨_, _, _, _, ⟨⟨(v 1).2, (v 2).2⟩, (v 3).2, (v 4).2⟩, ⟨(e _ _ _).2 rfl, (e _ _ _).2 rfl⟩, h⟩⟩
  rintro ⟨x, y, x', y', ⟨⟨hx, hy⟩, hx', hy'⟩, ⟨j, j'⟩, r⟩
  obtain ⟨h1, h2⟩ := jj_inj ((e _ ⟨x, hx⟩ ⟨y, hy⟩).1 j)
  obtain ⟨h3, h4⟩ := jj_inj ((e _ ⟨x', hx'⟩ ⟨y', hy'⟩).1 j')
  rw [h1, h2, h3, h4]; exact r
end Om

namespace Uni
variable {M : Type u} [Uni M]

/-- Increasing enumerations of a set are unique. -/
theorem En.uniq {κ : Od M} {U m m' g g' : M} (hm : Num Uni.mem m) (hm' : Num Uni.mem m') (h : En U κ.1 m g) (h' : En U κ.1 m' g') :
    ∀ k u u', OnPair Uni.mem g k u → OnPair Uni.mem g' k u' → u = u' := by
  refine mem_ind (by show Cl _; cl) fun k ih u u' r r' => ?_
  obtain ⟨km, hu, uκ⟩ := h.2.2.1 k u r
  obtain ⟨km', hu', uκ'⟩ := h'.2.2.1 k u' r'
  rcases tri (κ.2.mem uκ) (κ.2.mem uκ') with l | l | l
  · obtain ⟨k1, r1⟩ := h'.2.1 u hu uκ
    have lk := (h'.2.2.2 _ _ _ _ r1 r').2 l
    obtain ⟨u1, r2⟩ := h.1 k1 ((num_ord m hm).tr lk km)
    obtain rfl := ih k1 lk u1 u r2 r1
    exact absurd ((h.2.2.2 _ _ _ _ r2 r).1 lk) (irr _)
  · exact l
  · obtain ⟨k1, r1⟩ := h.2.1 u' hu' uκ'
    have lk := (h.2.2.2 _ _ _ _ r1 r).2 l
    obtain ⟨u1, r2⟩ := h'.1 k1 ((num_ord m' hm').tr lk km')
    obtain rfl := ih k1 lk u' u1 r1 r2
    exact absurd ((h'.2.2.2 _ _ _ _ r2 r').1 lk) (irr _)

/-! ### The relations of the certificate -/

section
variable {W : Od M} (t : St W) (κ d e f : M)
def Kn (i v : M) : Prop := (i ε d ∨ i = d) ∧ ∃ D, OnPair Uni.mem f i D ∧ Smp κ W.1 D v
def Kd (i x : M) : Prop := (i ε d ∨ i = d) ∧ ∃ D, OnPair Uni.mem f i D ∧ ∃ y, y ε D ∧ Rl t x y
def Ke (x y : M) : Prop := ∃ x' y', (Rl t x x' ∧ Rl t y y') ∧ OnPair Uni.mem e x' y'
def Kg (i k x : M) : Prop := (i ε d ∨ i = d) ∧ ∃ D m, (OnPair Uni.mem f i D ∧ Num Uni.mem m ∧ Smp κ W.1 D m) ∧
  ∃ U g, ((∀ y, y ε U ↔ y ε D ∧ ¬Num Uni.mem y) ∧ En U κ m g) ∧ ∃ u, OnPair Uni.mem g k u ∧ Rl t x u
def Kq (i x y x' y' : M) : Prop := (i ε d ∨ i = d) ∧ ∃ X Y X' Y', ((Rl t x X ∧ Rl t y Y) ∧ Rl t x' X' ∧ Rl t y' Y') ∧
  ∃ r, (Num Uni.mem r ∧ IsAdd Uni.mem i r d) ∧ Ty e κ r X Y X' Y'
theorem cl_kn : C2 (Kn (W := W) κ d f) := by show Cl _; unfold Kn; cl
theorem cl_kd : C2 (Kd t d f) := by have := cl_rl t; show Cl _; unfold Kd; cl
theorem cl_ke : C2 (Ke t e) := by have := cl_rl t; show Cl _; unfold Ke; cl
theorem cl_kg : C3 (Kg t κ d f) := by have := cl_rl t; show Cl _; unfold Kg; cl
theorem cl_kq : C5 (Kq t κ d e) := by have := cl_rl t; show Cl _; unfold Kq; cl
end

theorem Smp.st {κ W : Od M} {D : M} {n : Om M} (h : Smp κ.1 W.1 D n.1) (hW : ∀ x, x ε W.1 ↔ Num Uni.mem x) : ∃ s : St W, s.D = D ∧ s.n = n := by
  obtain ⟨⟨fD, WD, hD⟩, hn, U, g, hU, en⟩ := h
  exact ⟨{ D := D, n := n, U := U, e := g, α := κ, fo := ⟨fD, fun x hx => κ.2.mem (hD x hx)⟩
           mem := fun x => by
            rw [hU]
            constructor
            · intro hx
              by_cases k : Num Uni.mem x
              · exact .inl ((hn x k).1 hx)
              · exact .inr ⟨hx, k⟩
            · exact fun k => k.elim (fun k => (hn x (num_mem _ n.2 x k)).2 k) fun k => k.1
           non := fun x hx => ((hU x).1 hx).2
           om := (hU _).2 ⟨WD, fun k => irr _ ((hW _).2 k)⟩
           lt := fun x hx => hD x ((hU x).1 hx).1
           en := en }, rfl, rfl⟩

/-- **A sequence of samples gives a certificate.** -/
theorem Sys.cert {κ W : Od M} {d q b w : Om M} {e B S : M} (h : Sys κ W d q b w e B S) {f : M} (sq : Sq κ.1 W.1 d.1 e B f d.succ.1) :
    ∃ b, HasCert 0 b d := by
  have hd : ∀ {i : Om M}, i ≤ d ↔ i.1 ε d.1 ∨ i.1 = d.1 := fun {i} => or_congr_right (Subtype.ext_iff (a1 := i.o) (a2 := d.o))
  obtain ⟨_, a2, a3, a4, a5⟩ := sq
  have ex : ∀ i : Om M, ∃ D n, i ≤ d → (∀ X, OnPair Uni.mem f i.1 X ↔ X = D) ∧ Smp κ.1 W.1 D (n : Om M).1 ∧ d < n := fun i => by
    by_cases hi : i ≤ d
    · obtain ⟨D, k, u⟩ := a2 i.1 (.inl ((d.succ_spec i.1).2 (hd.1 hi)))
      obtain ⟨n, ⟨hn, l⟩, s⟩ := a3 _ _ k
      exact ⟨D, ⟨n, hn⟩, fun _ => ⟨fun X => ⟨u X, fun e => e ▸ k⟩, s, l⟩⟩
    · exact ⟨d.1, d, fun k => absurd k hi⟩
  choose D n hD using ex
  have F : ∀ {i}, i ≤ d → ∀ {X}, OnPair Uni.mem f i.1 X ↔ X = D i := fun {i} hi {X} => (hD i hi).1 X
  have F' : ∀ {i}, i ≤ d → OnPair Uni.mem f i.1 (D i) := fun hi => (F hi).2 rfl
  have sm : ∀ {i}, i ≤ d → Smp κ.1 W.1 (D i) (n i).1 := fun hi => (hD _ hi).2.1
  have pr : ∀ {i j : Om M}, i + j ≤ d → i ≤ d := fun h => le_self_add.trans h
  have ss : ∀ i : Om M, IsSucc Uni.mem i.1 (i+1).1 := fun i => by rw [← Om.s_eq]; exact i.succ_spec
  have two : ∀ i : Om M, i + 2 = i + 1 + 1 := fun i => by ring
  have pr2 : ∀ {i : Om M}, i + 2 ≤ d → i + 1 ≤ d := fun {i} h => by rw [two] at h; exact pr h
  have q2 : ∀ {i}, i + 1 ≤ d → Q2 κ.1 W.1 d.1 e B (D i) (D (i+1)) := fun {i} hi => a4 _ _ _ _ (ss i) (F' (pr hi)) (F' hi)
  have q3 : ∀ {i}, i + 2 ≤ d → Q3 κ.1 d.1 e B (D i) (D (i+1)) (D (i+2)) := fun {i} hi =>
    a5 _ _ _ _ _ _ (ss i) (by rw [two]; exact ss (i+1)) (F' (pr hi)) (F' (pr2 hi)) (F' hi)
  have step : ∀ {i}, i + 1 ≤ d → ∀ x, x ε D i → x ε D (i+1) := fun hi => let ⟨_, ⟨_, k⟩, _⟩ := q2 hi; k
  have up : ∀ {i j : Om M}, i ≤ j → j ≤ d → ∀ x, x ε D i → x ε D j := fun {i j} l hj => by
    obtain ⟨m, rfl⟩ := le_iff_exists_add.1 l
    refine Om.ind' (P := fun m : Om M => i + m ≤ d → ∀ x, x ε D i → x ε D (i+m))
      (Q := fun m => ∀ j, IsAdd Uni.mem i.1 m j → (j ε d.1 ∨ j = d.1) → ∀ x, x ε D i → ∃ X, OnPair Uni.mem f j X ∧ x ε X) (by show Cl _; cl)
      (fun m => ⟨fun k hm x hx => ?_, fun k j hj hm x hx => ?_⟩) (fun _ x hx => by rw [add_zero]; exact hx) (fun m ih hm x hx => ?_) m hj
    · obtain ⟨X, h1, h2⟩ := k _ (Om.add_spec.2 rfl) (hd.1 hm) x hx
      exact (F hm).1 h1 ▸ h2
    · obtain rfl := Om.add_spec.1 hj
      have hm := hd.2 hm
      exact ⟨_, F' hm, k hm x hx⟩
    · rw [Om.s_eq, ← add_assoc] at hm ⊢
      exact step hm x (ih (pr hm) x hx)
  have sub : ∀ {i}, i ≤ d → ∀ x, x ε D i → x ε D d := fun hi => up hi le_rfl
  have Dκ : ∀ {i}, i ≤ d → ∀ {x}, x ε D i → x ε κ.1 := fun {i} hi {x} hx => (sm hi).1.2.2 x hx
  have WD : ∀ {i}, i ≤ d → W.1 ε D i := fun hi => (sm hi).1.2.1
  have nl : ∀ {i}, i ≤ d → n i ≤ n d := fun {i} hi => not_lt.1 fun l =>
    lt_irrefl (n d) (((sm le_rfl).2.1 _ (n d).2).1 (sub hi _ (((sm hi).2.1 _ (n d).2).2 l)))
  obtain ⟨t, tD, tn⟩ := (sm le_rfl).st h.om
  -- labels
  have lab : ∀ {i}, i ≤ d → ∀ {y}, y ε D i → ∃ x : Om M, Rl t x.1 y := fun {i} hi {y} hy => rl_surj t (tD ▸ sub hi y hy)
  have rm : ∀ {x : Om M} {y}, Rl t x.1 y → 1 ≤ x ∧ x ≤ n d + n d := fun r => by
    have := (rl_mem t r).2; rw [tn, two_mul] at this; exact this
  have rD : ∀ {x : Om M} {y}, Rl t x.1 y → y ε D d := fun r => tD ▸ (rl_mem t r).1.1
  have rfn : ∀ {x : Om M} {y y'}, Rl t x.1 y → Rl t x.1 y' → y = y' := fun r r' => rl_fun t r r'
  have rlt : ∀ {x x' : Om M} {y y'}, Rl t x.1 y → Rl t x'.1 y' → (x < x' ↔ y ε y') := fun r r' => rl_mono t r r'
  have rij : ∀ {x x' : Om M} {y}, Rl t x.1 y → Rl t x'.1 y → x = x' := fun r r' =>
    le_antisymm (not_lt.1 fun l => irr _ ((rlt r' r).1 l)) (not_lt.1 fun l => irr _ ((rlt r r').1 l))
  have rle : ∀ {x x' : Om M} {y y'}, Rl t x.1 y → Rl t x'.1 y' → (x ≤ x' ↔ y ε y' ∨ y = y') := fun {x x' y y'} r r' => by
    rw [le_iff_lt_or_eq, rlt r r']
    exact or_congr_right ⟨fun e => rfn r (e ▸ r'), fun e => rij r (e ▸ r')⟩
  let l : Om M := n d + n d + d + 1
  have ll : ∀ {x}, x ≤ n d + n d → x < l := fun hx => Om.lt_s.2 (hx.trans le_self_add)
  have dl : d < l := Om.lt_s.2 le_add_self
  have rl : ∀ {x : Om M} {y}, Rl t x.1 y → x < l := fun r => ll (rm r).2
  let K : CRel (Om M) :=
    { n := fun i v => Kn (W := W) κ.1 d.1 f i.1 v.1
      D := fun i x => Kd t d.1 f i.1 x.1
      E := fun x y => Ke t e x.1 y.1
      G := fun i k x => Kg t κ.1 d.1 f i.1 k.1 x.1
      Q := fun i x y x' y' => Kq t κ.1 d.1 e i.1 x.1 y.1 x'.1 y'.1 }
  have Kn' : ∀ {i v : Om M}, i ≤ d → (K.n i v ↔ v = n i) := fun {i v} hi =>
    ⟨fun ⟨_, X, h1, h2⟩ => smp_num ((F hi).1 h1 ▸ h2) (sm hi), fun e => ⟨hd.1 hi, D i, F' hi, e ▸ sm hi⟩⟩
  have KD : ∀ {i x : Om M}, i ≤ d → (K.D i x ↔ ∃ y, y ε D i ∧ Rl t x.1 y) := fun {i x} hi =>
    ⟨fun ⟨_, X, h1, h2⟩ => (F hi).1 h1 ▸ h2, fun h => ⟨hd.1 hi, D i, F' hi, h⟩⟩
  have KE : ∀ {x y : Om M} {X Y}, Rl t x.1 X → Rl t y.1 Y → (K.E x y ↔ OnPair Uni.mem e X Y) := fun r r' =>
    ⟨fun ⟨_, _, ⟨h1, h2⟩, h3⟩ => rfn r h1 ▸ rfn r' h2 ▸ h3, fun k => ⟨_, _, ⟨r, r'⟩, k⟩⟩
  have KQ : ∀ {i r x y x' y' : Om M} {X Y X' Y'}, i + r = d → Rl t x.1 X → Rl t y.1 Y → Rl t x'.1 X' → Rl t y'.1 Y' →
      (K.Q i x y x' y' ↔ Ty e κ.1 r.1 X Y X' Y') := fun {i r x y x' y' X Y X' Y'} hr r1 r2 r3 r4 => by
    constructor
    · rintro ⟨_, X1, Y1, X1', Y1', ⟨⟨s1, s2⟩, s3, s4⟩, r', ⟨nr, ad⟩, k⟩
      obtain rfl := rfn r1 s1; obtain rfl := rfn r2 s2; obtain rfl := rfn r3 s3; obtain rfl := rfn r4 s4
      let r2 : Om M := ⟨r', nr⟩
      have e1 : i + r2 = d := Subtype.ext (Om.add_spec (y := r2).1 ad).symm
      have e2 : r2 = r := add_left_cancel (e1.trans hr.symm)
      exact (congrArg Subtype.val e2 : r' = r.1) ▸ k
    · exact fun k => ⟨hd.1 (le_self_add.trans hr.le), X, Y, X', Y', ⟨⟨r1, r2⟩, r3, r4⟩, r.1, ⟨r.2, Om.add_spec.2 (congrArg Subtype.val hr.symm)⟩, k⟩
  have KQr : ∀ {i x y x' y' : Om M}, K.Q i x y x' y' → ∃ X Y X' Y', (Rl t x.1 X ∧ Rl t y.1 Y) ∧ Rl t x'.1 X' ∧ Rl t y'.1 Y' := fun ⟨_, X, Y, X', Y', k, _⟩ => ⟨X, Y, X', Y', k⟩
  have rk : ∀ {i : Om M}, i ≤ d → ∃ r, i + r = d := fun hi => (le_iff_exists_add.1 hi).imp fun _ e => e.symm
  have rk2 : ∀ {i : Om M}, i + 2 ≤ d → ∃ r, i + 2 + r = d ∧ i + 1 + (r + 1) = d := fun {i} hi => (rk hi).imp fun r e => ⟨e, by rw [← e]; ring⟩
  have TT : ∀ {r : Om M} {x y x' y' x'' y''}, Ty e κ.1 r.1 x y x' y' → Ty e κ.1 r.1 x' y' x'' y'' → Ty e κ.1 r.1 x y x'' y'' := fun {r} => ty_trans r.1 r.2 _ _ _ _ _ _
  have TS : ∀ {r : Om M} {x y x' y'}, Ty e κ.1 r.1 x y x' y' → Ty e κ.1 r.1 x' y' x y := fun {r} => ty_symm r.1 r.2 _ _ _ _
  have rd : ∀ {i r : Om M}, i + r = d → r ≤ d := fun h => le_add_self.trans h.le
  have mxl : ∀ {i c}, i ≤ d → Mx (D i) c → ∀ {x : Om M} {y}, Rl t x.1 y → ((∃ c' : Om M, K.D i c' ∧ x ≤ c') ↔ y ε c ∨ y = c) := fun {i c} hi mx {x y} r => by
    have oc := κ.2.mem (Dκ hi mx.1)
    constructor
    · rintro ⟨c', hc', le⟩
      obtain ⟨z, hz, r'⟩ := (KD hi).1 hc'
      rcases (rle r r').1 le with k | rfl
      · exact .inl ((mx.2 z hz).elim (oc.tr k) fun e => e ▸ k)
      · exact mx.2 y hz
    · intro k
      obtain ⟨c', r'⟩ := lab hi mx.1
      exact ⟨c', (KD hi).2 ⟨c, mx.1, r'⟩, (rle r r').2 k⟩
  have abv : ∀ {i c}, i ≤ d → Mx (D i) c → ∀ {x : Om M} {y}, Rl t x.1 y → c ε y → ∀ c', c' < l → K.D i c' → c' < x := fun {i c} hi mx {x y} r k c' _ hc' => by
    obtain ⟨z, hz, r'⟩ := (KD hi).1 hc'
    exact (rlt r' r).2 ((mx.2 z hz).elim (fun a => (κ.2.mem (Dκ le_rfl (rD r))).tr a k) fun e => e ▸ k)
  have eD : ∀ {i j : Om M}, i ≤ j → j ≤ d → ∀ {x}, K.D i x → K.D j x := fun {i j} l hj {x} k =>
    let ⟨y, hy, r⟩ := (KD (l.trans hj)).1 k; (KD hj).2 ⟨y, up l hj y hy, r⟩
  have i1 : ∀ {i : Om M}, i ≤ i + 1 := le_self_add
  have i2 : ∀ {i : Om M}, i ≤ i + 2 := le_self_add
  have i12 : ∀ {i : Om M}, i + 1 ≤ i + 2 := fun {i} => by rw [two]; exact le_self_add
  have kpT : ∀ {r : Om M}, r ≤ d → ∀ {a p x y}, Kp e κ.1 d.1 a p x → Kp e κ.1 d.1 a p y → Ty e κ.1 r.1 x a y a := fun {r} hr {a p x y} k k' => ty_mono hr (Sys.kp_ty k k')
  have C : Cert 0 l d K :=
    { size := fun i _ hi => ⟨n i, ll ((nl hi).trans le_self_add), (Kn' hi).2 rfl⟩
      size_fun := fun i _ v _ w _ h1 h2 => by
        have hi := hd.2 h1.1
        rw [(Kn' hi).1 h1, (Kn' hi).1 h2]
      start := fun v _ h1 => by
        have h0 : (0 : Om M) ≤ d := zero_le
        rw [(Kn' h0).1 h1]
        have := (hD 0 h0).2.2
        exact ⟨lt_of_le_of_lt h0 this, this.le⟩
      room := fun v _ h1 => by rw [(Kn' le_rfl).1 h1]; exact ll le_rfl
      grow := fun i _ hi v _ w _ h1 h2 => by
        have hi := Peano.succ_le hi
        rw [(Kn' (pr hi)).1 h1, (Kn' hi).1 h2]
        obtain ⟨_, _, k, _⟩ := q2 hi
        exact k _ _ ⟨⟨(n i).2, (n (i+1)).2⟩, sm (pr hi), sm hi⟩
      low := fun i _ hi v _ h1 x _ x1 xv => by
        rw [(Kn' hi).1 h1] at xv
        obtain ⟨k, rfl⟩ := (Peano.zero_or_succ x).resolve_left (Peano.one_le.1 x1)
        have lk : k < n i := Peano.succ_le_iff.1 xv
        exact (KD hi).2 ⟨k.1, ((sm hi).2.1 _ k.2).2 lk, (rl_iff t _ _).2 (.inl ⟨k, tn ▸ lk.trans_le (nl hi), rfl, rfl⟩)⟩
      mem := fun i _ hi v _ h1 w _ h2 x _ h3 => by
        rw [(Kn' hi).1 h1, (Kn' le_rfl).1 h2]
        obtain ⟨y, hy, r⟩ := (KD hi).1 h3
        refine ⟨rm r, ?_⟩
        rcases (rl_iff t _ _).1 r with ⟨k, _, rfl, rfl⟩ | ⟨k, rfl, _⟩
        · exact .inl (Peano.succ_le (((sm hi).2.1 _ k.2).1 hy))
        · exact .inr (by rw [tn, add_assoc]; exact lt_add_of_pos_right _ (one_pos.trans_le le_self_add))
      mono := fun i _ hi x _ h1 => eD i1 (Peano.succ_le hi) h1
      one := fun w _ h1 => by
        have h0 : (0 : Om M) ≤ d := zero_le
        rw [(Kn' le_rfl).1 h1]
        exact (KD h0).2 ⟨W.1, WD h0, (rl_iff t _ _).2 (.inr ⟨0, by rw [tn, add_zero], rl_first h.om t⟩)⟩
      row_lt := fun x _ y _ ⟨X, Y, ⟨r, r'⟩, k⟩ => ⟨(rm r').1, (rlt r' r).2 (h.low X Y k).2⟩
      num := fun i _ hi v _ h1 w _ h2 k _ hk => by
        rw [(Kn' hi).1 h1] at hk
        rw [(Kn' le_rfl).1 h2]
        obtain ⟨_, _, U, g, hU, en⟩ := sm hi
        obtain ⟨u, hu⟩ := en.1 k.1 hk
        obtain ⟨uD, un⟩ := (hU u).1 (en.2.2.1 _ _ hu).2.1
        obtain ⟨x, r⟩ := lab hi uD
        refine ⟨x, rl r, ⟨hd.1 hi, D i, (n i).1, ⟨F' hi, (n i).2, sm hi⟩, U, g, ⟨hU, en⟩, u, hu, r⟩, (KD hi).2 ⟨u, uD, r⟩, ?_⟩
        rcases (rl_iff t _ _).1 r with ⟨k, _, _, rfl⟩ | ⟨k, rfl, _⟩
        · exact absurd k.2 un
        · rw [tn, add_assoc]; exact lt_add_of_pos_right _ (one_pos.trans_le le_self_add)
      num_onto := fun i _ hi v _ h1 w _ h2 x _ h3 lx => by
        rw [(Kn' le_rfl).1 h2] at lx
        rw [(Kn' hi).1 h1]
        obtain ⟨u, uD, r⟩ := (KD hi).1 h3
        obtain ⟨_, _, U, g, hU, en⟩ := sm hi
        have un : ¬Num Uni.mem u := by
          rcases (rl_iff t _ _).1 r with ⟨k, lk, rfl, _⟩ | ⟨k, _, p⟩
          · exact absurd (Peano.succ_le (tn ▸ lk)) (not_le.2 lx)
          · exact t.non _ (en_mem t p).2
        obtain ⟨k, hk⟩ := en.2.1 u ((hU u).2 ⟨uD, un⟩) (Dκ hi uD)
        have lk := (en.2.2.1 _ _ hk).1
        let k' : Om M := ⟨k, num_mem _ (n i).2 k lk⟩
        have lk' : k' < n i := lk
        exact ⟨k', ll ((lk'.le.trans (nl hi)).trans le_self_add), lk', hd.1 hi, D i, (n i).1, ⟨F' hi, (n i).2, sm hi⟩, U, g, ⟨hU, en⟩, u, hk, r⟩
      num_inj := fun i _ hi k _ x _ k' _ x' _ h1 h2 => by
        obtain ⟨_, X, m, ⟨p, nm, _⟩, U, g, ⟨hU, en⟩, u, hu, r⟩ := h1
        obtain ⟨_, X', m', ⟨p', nm', _⟩, U', g', ⟨hU', en'⟩, u', hu', r'⟩ := h2
        obtain rfl := (F hi).1 p
        obtain rfl := (F hi).1 p'
        obtain rfl : U = U' := ext fun y => (hU y).trans (hU' y).symm
        have same := En.uniq nm nm' en en'
        constructor
        · rintro rfl
          obtain rfl := same _ _ _ hu hu'
          exact rij r r'
        · rintro rfl
          obtain rfl := rfn r r'
          rcases lt_trichotomy k k' with a | a | a
          · obtain ⟨v, hv⟩ := en'.1 k.1 ((num_ord _ nm').tr a (en'.2.2.1 _ _ hu').1)
            obtain rfl := same _ _ _ hu hv
            exact absurd ((en'.2.2.2 _ _ _ _ hv hu').1 a) (irr _)
          · exact a
          · obtain ⟨v, hv⟩ := en.1 k'.1 ((num_ord _ nm).tr a (en.2.2.1 _ _ hu).1)
            obtain rfl := same _ _ _ hv hu'
            exact absurd ((en.2.2.2 _ _ _ _ hv hu).1 a) (irr _)
      refl := fun i _ hi x _ y _ h1 h2 => by
        obtain ⟨X, hX, r⟩ := (KD hi).1 h1
        obtain ⟨Y, hY, r'⟩ := (KD hi).1 h2
        obtain ⟨m, hm⟩ := rk hi
        exact (KQ hm r r' r r').2 (ty_refl _ m.2 _ _ (Dκ hi hX) (Dκ hi hY))
      symm := fun i _ hi x _ y _ x' _ y' _ h1 => by
        obtain ⟨X, Y, X', Y', ⟨r1, r2⟩, r3, r4⟩ := KQr h1
        obtain ⟨m, hm⟩ := rk hi
        exact (KQ hm r3 r4 r1 r2).2 (TS ((KQ hm r1 r2 r3 r4).1 h1))
      trans := fun i _ hi x _ y _ x' _ y' _ x'' _ y'' _ h1 h2 => by
        obtain ⟨X, Y, X', Y', ⟨r1, r2⟩, r3, r4⟩ := KQr h1
        obtain ⟨_, _, X'', Y'', _, r5, r6⟩ := KQr h2
        obtain ⟨m, hm⟩ := rk hi
        exact (KQ hm r1 r2 r5 r6).2 (TT ((KQ hm r1 r2 r3 r4).1 h1) ((KQ hm r3 r4 r5 r6).1 h2))
      base := fun i _ hi x _ y _ x' _ y' _ h1 => by
        obtain ⟨X, Y, X', Y', ⟨r1, r2⟩, r3, r4⟩ := KQr h1
        obtain ⟨m, hm⟩ := rk hi
        have a := Ty.at ((KQ hm r1 r2 r3 r4).1 h1)
        rw [rlt r1 r2, rlt r3 r4, rlt r2 r1, rlt r4 r3, KE r1 r2, KE r3 r4, KE r2 r1, KE r4 r3]
        exact a
      wit := fun i _ hi x _ y _ x' _ y' _ h1 h2 h3 z' _ h4 => by
        obtain ⟨r, hr, hr'⟩ := rk2 hi
        obtain ⟨X, hX, r1⟩ := (KD (pr2 hi)).1 h1.1.1
        obtain ⟨Y, hY, r2⟩ := (KD (pr2 hi)).1 h1.1.2
        obtain ⟨X', _, r3⟩ := (KD (pr2 hi)).1 h1.2.1
        obtain ⟨Y', _, r4⟩ := (KD (pr2 hi)).1 h1.2.2
        obtain ⟨Z', hZ', r5⟩ := (KD hi).1 h4
        have T := (KQ hr' r1 r2 r3 r4).1 h3
        obtain ⟨Z, hZ, t1, t2⟩ := ((ty_succ r.2 (ss r)).1 T).2.2.2 Z' (Dκ hi hZ')
        obtain ⟨m, lz, _, t3, t4⟩ := exists_lz (e := e) d (Dκ (pr2 hi) hX) (Dκ (pr2 hi) hY) hZ
        obtain ⟨_, _, rq, _⟩ := q3 hi
        have hm : m ε D (i+2) := by
          rcases h2 with h2 | h2
          · obtain ⟨X1, h5, h6⟩ := (KD (pr hi)).1 h2
            obtain rfl := rfn r1 h6
            exact rq Y hY m ⟨X, .inl h5, .inl lz⟩
          · obtain ⟨Y1, h5, h6⟩ := (KD (pr hi)).1 h2
            obtain rfl := rfn r2 h6
            exact rq X hX m ⟨Y, .inl h5, .inr lz⟩
        obtain ⟨z, r6⟩ := lab hi hm
        exact ⟨z, rl r6, (KD hi).2 ⟨m, hm, r6⟩, (KQ hr r1 r6 r3 r5).2 (TT (ty_mono (rd hr) (TS t3)) t1), (KQ hr r6 r2 r5 r4).2 (TT (ty_mono (rd hr) (TS t4)) t2)⟩
      first := fun i _ hi a _ h1 x _ h2 => by
        obtain ⟨r, hr, _⟩ := rk2 hi
        obtain ⟨A, hA, r1⟩ := (KD (pr hi)).1 h1
        obtain ⟨X, hX, r2⟩ := (KD hi).1 h2
        obtain ⟨m, lz, le, _, t2⟩ := exists_lz (e := e) d (Dκ (pr hi) hA) (Dκ (pr hi) hA) (Dκ hi hX)
        obtain ⟨_, _, _, _, k⟩ := q2 (pr2 hi)
        have hm := k A hA m lz
        obtain ⟨m', r3⟩ := lab (pr2 hi) hm
        exact ⟨m', rl r3, (KD (pr2 hi)).2 ⟨m, hm, r3⟩, (rle r3 r2).2 le, (KQ hr r3 r1 r2 r1).2 (ty_mono (rd hr) (TS t2))⟩
      empty := fun i _ hi => by
        obtain ⟨c, ⟨mx, _⟩, _, ⟨_, rows, _⟩, _⟩ := q2 (pr2 hi)
        obtain ⟨z, hz⟩ := ex_emp (M := M)
        obtain ⟨T, hT, lT, eT⟩ := rows W.1 (WD (pr hi)) z (fun p hp => absurd hp (hz p)) fun p hp => absurd hp (hz p)
        obtain ⟨t', r1⟩ := lab (pr2 hi) hT
        refine ⟨t', rl r1, ⟨(KD (pr2 hi)).2 ⟨T, hT, r1⟩, abv (pr hi) mx r1 lT⟩, fun x _ h1 h2 => ?_⟩
        obtain ⟨X, _, r2⟩ := (KD hi).1 h1
        obtain ⟨p, hp, _⟩ := (eT X).1 ((KE r1 r2).1 h2)
        exact hz p hp
      row := fun i _ hi a _ h1 t' _ h2 y _ h3 inv bd => by
        obtain ⟨r, hr, _⟩ := rk2 hi
        obtain ⟨A, hA, r1⟩ := (KD (pr hi)).1 h1
        obtain ⟨T, hT, r2⟩ := (KD (pr2 hi)).1 h2
        obtain ⟨Y, hY, r3⟩ := (KD hi).1 h3
        have Aκ := Dκ (pr hi) hA
        obtain ⟨c, ⟨mx, _⟩, _, ⟨late, rows, _⟩, _⟩ := q2 (pr2 hi)
        let R X := OnPair Uni.mem e T X ∨ Ty e κ.1 r.1 X A Y A
        have inv' : ∀ {X X'}, X ε D (i+2) → X' ε D (i+2) → Ty e κ.1 r.1 X A X' A → R X → R X' := fun {X X'} hX hX' ty k => by
          obtain ⟨x, s1⟩ := lab hi hX
          obtain ⟨x', s2⟩ := lab hi hX'
          exact k.imp (fun k => (KE r2 s2).1 (inv x (rl s1) ((KD hi).2 ⟨X, hX, s1⟩) x' (rl s2) ((KD hi).2 ⟨X', hX', s2⟩) ((KQ hr s1 r1 s2 r1).2 ty) ((KE r2 s1).2 k)))
            fun k => TT (TS ty) k
        have bd' : ∀ {X}, X ε D (i+2) → R X → X ε c ∨ X = c := fun {X} hX k => by
          obtain ⟨x, s1⟩ := lab hi hX
          obtain ⟨c', _, k'⟩ := bd x (rl s1) ((KD hi).2 ⟨X, hX, s1⟩) (k.imp (KE r2 s1).2 (KQ hr s1 r1 r3 r1).2)
          exact (mxl (pr hi) mx s1).1 ⟨c', k'⟩
        obtain ⟨S', hS'⟩ := sep (P := fun p => ∃ X, (X ε D (i+2) ∧ Kp e κ.1 d.1 A p X) ∧ (OnPair Uni.mem e T X ∨ Ty e κ.1 r.1 X A Y A)) (by show Cl _; cl) B
        obtain ⟨T', hT', lT', eT'⟩ := rows A hA S' (fun p hp => ((hS' p).1 hp).1) fun p hp x hx => by
          obtain ⟨_, X, ⟨hX, kX⟩, k⟩ := (hS' p).1 hp
          have xκ := (h.kp_dom hx).1
          have cκ := Dκ (pr hi) mx.1
          refine (tri (κ.2.mem xκ) (κ.2.mem cκ)).elim .inl fun q => q.elim .inr fun q => ?_
          -- a late member would be in the sample
          obtain ⟨x0, h4, h5, h6⟩ := late A hA x q xκ
          have h4 := step (by rw [← two]; exact hi) x0 h4
          rw [← two] at h4
          have := bd' h4 (inv' hX h4 (TT (kpT (rd hr) kX hx) (ty_mono (rd hr) (TS h6))) k)
          exact this.elim (fun a => absurd h5 (axm.asymm a)) fun a => absurd (a ▸ h5) (irr _)
        obtain ⟨u, r4⟩ := lab (pr2 hi) hT'
        refine ⟨u, rl r4, ⟨(KD (pr2 hi)).2 ⟨T', hT', r4⟩, abv (pr hi) mx r4 lT'⟩, fun x _ h4 => ?_⟩
        obtain ⟨X, hX, r5⟩ := (KD hi).1 h4
        rw [KE r4 r5, KE r2 r5, KQ hr r5 r1 r3 r1, eT']
        constructor
        · rintro ⟨p, hp, k⟩
          obtain ⟨_, X', ⟨hX', kX'⟩, k'⟩ := (hS' p).1 hp
          exact inv' hX' hX (kpT (rd hr) kX' k) k'
        · intro k
          obtain ⟨p, hp, k'⟩ := h.reps.2 X A (Dκ hi hX) Aκ
          exact ⟨p, (hS' p).2 ⟨hp, X, ⟨hX, k'⟩, k⟩, k'⟩
      twins := fun i _ hi a _ h1 x _ h2 => by
        obtain ⟨r, hr, _⟩ := rk2 hi
        obtain ⟨A, hA, r1⟩ := (KD (pr hi)).1 h1
        obtain ⟨X, hX, r2⟩ := (KD hi).1 h2
        have Aκ := Dκ (pr hi) hA
        by_cases q : ∃ p, p ε B ∧ Up e κ.1 d.1 A p ∧ ∃ z, Kp e κ.1 d.1 A p z ∧ Ty e κ.1 r.1 z A X A
        · obtain ⟨p, hp, up', z, kz, tz⟩ := q
          obtain ⟨c, mx, _, tw⟩ := q3 hi
          obtain ⟨U, V, ⟨hU, hV⟩, ⟨kU, kV⟩, ne, ag⟩ := tw A hA p hp up'
          obtain ⟨u, s1⟩ := lab (pr2 hi) hU
          obtain ⟨v, s2⟩ := lab (pr2 hi) hV
          refine .inr ⟨u, rl s1, v, rl s2, ⟨(KD (pr2 hi)).2 ⟨U, hU, s1⟩, (KD (pr2 hi)).2 ⟨V, hV, s2⟩⟩, ⟨(KQ hr s1 r1 r2 r1).2 (TT (kpT (rd hr) kU kz) tz),
            (KQ hr s2 r1 r2 r1).2 (TT (kpT (rd hr) kV kz) tz)⟩, fun e => ne (rfn s1 (e ▸ s2)), fun j _ _ lj k _ hk ⟨c', _, hc'⟩ => ?_⟩
          have lj : j ≤ i + 2 := by rw [Nat.cast_zero, add_zero] at lj; exact lj
          obtain ⟨Z, hZ, s3⟩ := (KD hi).1 (eD lj hi hk)
          rw [KE s1 s3, KE s2 s3]
          exact ag Z hZ ((mxl (pr hi) mx s3).1 ⟨c', hc'⟩)
        · obtain ⟨_, _, _, ⟨_, _, g, hg, kg⟩, _⟩ := q2 (pr2 hi)
          obtain ⟨g', s1⟩ := lab (pr2 hi) hg
          refine .inl ⟨g', rl s1, (KD (pr2 hi)).2 ⟨g, hg, s1⟩, fun y _ h3 h4 => ?_⟩
          obtain ⟨Y, hY, s2⟩ := (KD hi).1 h3
          obtain ⟨p, hp, k⟩ := h.reps.2 Y A (Dκ hi hY) Aκ
          exact (rle s2 s1).2 ((kg A hA p hp).resolve_left (fun u => q ⟨p, hp, u, Y, k, (KQ hr s2 r1 r2 r1).1 h4⟩) Y k) }
  have rlb : ∀ {x : Om M} {y}, Rl t x.1 y → x ≤ l := fun r => (rl r).le
  exact C.has dl
    { n := fun {i v} k => by
        have hi := hd.2 k.1
        rw [(Kn' hi).1 k]
        exact ⟨hi.trans dl.le, (ll ((nl hi).trans le_self_add)).le⟩
      D := fun {i x} ⟨hi, _, _, _, _, r⟩ => ⟨(hd.2 hi).trans dl.le, rlb r⟩
      E := fun ⟨_, _, ⟨r, r'⟩, _⟩ => ⟨rlb r, rlb r'⟩
      G := fun {i k x} ⟨hi, X, m, ⟨p, nm, sm'⟩, U, g, ⟨_, en⟩, u, hu, r⟩ => by
        have hi := hd.2 hi
        obtain rfl := (F hi).1 p
        have e1 : (⟨m, nm⟩ : Om M) = n i := smp_num sm' (sm hi)
        have lk : k < n i := by rw [← e1]; exact (en.2.2.1 _ _ hu).1
        exact ⟨hi.trans dl.le, (ll ((lk.le.trans (nl hi)).trans le_self_add)).le, rlb r⟩
      Q := fun {i x y x' y'} ⟨hi, _, _, _, _, ⟨⟨r1, r2⟩, r3, r4⟩, _⟩ => ⟨(hd.2 hi).trans dl.le, ⟨rlb r1, rlb r2⟩, rlb r3, rlb r4⟩
      dn := Om.d2_of_cl (cl_kn κ.1 d.1 f) l fun i v k => by
        have hi := hd.2 k.1
        rw [(Kn' (v := v) hi).1 k]
        exact ⟨hi.trans dl.le, (ll ((nl hi).trans le_self_add)).le⟩
      dD := Om.d2_of_cl (cl_kd t d.1 f) l fun i x ⟨hi, _, _, _, _, r⟩ => ⟨(hd.2 hi).trans dl.le, rlb r⟩
      dE := Om.d2_of_cl (cl_ke t e) l fun _ _ ⟨_, _, ⟨r, r'⟩, _⟩ => ⟨rlb r, rlb r'⟩
      dG := Om.d3_of_cl (cl_kg t κ.1 d.1 f) l fun i k x ⟨hi, X, m, ⟨p, nm, sm'⟩, U, g, ⟨_, en⟩, u, hu, r⟩ => by
        have hi := hd.2 hi
        obtain rfl := (F hi).1 p
        have e1 : (⟨m, nm⟩ : Om M) = n i := smp_num sm' (sm hi)
        have lk : k < n i := by rw [← e1]; exact (en.2.2.1 _ _ hu).1
        exact ⟨⟨hi.trans dl.le, (ll ((lk.le.trans (nl hi)).trans le_self_add)).le⟩, rlb r⟩
      dQ := Om.d5_of_cl (cl_kq t κ.1 d.1 e) l fun i x y x' y' ⟨hi, _, _, _, _, ⟨⟨r1, r2⟩, r3, r4⟩, _⟩ => ⟨(hd.2 hi).trans dl.le, ⟨rlb r1, rlb r2⟩, rlb r3, rlb r4⟩ }
end Uni
open Uni

/-- **Certificates of every length in every model of ZFC**, for the third sample.
The length may be a nonstandard number. -/
theorem exists_hasCert_zfc (M : Type u) [Uni M] (d : Om M) (ax : ZFC (Uni.mem (M := M))) : ∃ b, HasCert 0 b d := by
  have : Power M := ⟨ax.powerSet⟩
  obtain ⟨κ, W, q, b, w, e, B, S, h⟩ := exists_sys (M := M) ax.wellOrdering d
  obtain ⟨f, hf⟩ := h.chain d
  exact h.cert hf

/-- **The threshold is strict.** ZFC proves the sentence on certificates for the
third sample, and ZFC without Power Set does not. -/
theorem certSentence_strict : ZFCProves.{0} (certSentence 0) ∧ ¬ZFCminusProves.{0} (certSentence 0) :=
  strict_of_zfc fun M _ d ax => exists_hasCert_zfc M d ax

/-- **One more sample proves more arithmetic**, for the rule with three tests. -/
theorem selection_strict {s : ℕ} (hs : 1 ≤ s) : ∃ σ : ArFml Empty 0, SelectionProves.{0} s σ ∧ ¬SelectionProves.{0} 0 σ :=
  ⟨certSentence 0, (selection_iff_zfc hs _).2 certSentence_strict.1, fun h => certSentence_strict.2 ((selection_iff_zfcMinus _).1 h)⟩
theorem eventual_strict {s : ℕ} (hs : 1 ≤ s) : ∃ σ : ArFml Empty 0, EventualProves.{0} s σ ∧ ¬EventualProves.{0} 0 σ :=
  ⟨certSentence 0, (eventual_iff_zfc hs _).2 certSentence_strict.1, fun h => certSentence_strict.2 ((eventual_iff_zfcMinus _).1 h)⟩

/-- The same for one repeated cost. -/
theorem motion_strict {s : ℕ} (hs : 1 ≤ s) :
    ∃ σ : ArFml Empty 0, RuleProves.{0} (fun C => C.OneMotion s) σ ∧ ¬RuleProves.{0} (fun C => C.OneMotion 0) σ :=
  ⟨certSentence 0, (motion_iff_zfc hs _).2 certSentence_strict.1, fun h => certSentence_strict.2 ((motion_iff_zfcMinus _).1 h)⟩

/-- The same for diameter edges, with targets sampled up to `m` samples after the tested part. -/
theorem edge_strict {r m : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) (hm : 2 ≤ m) : ∃ σ : ArFml Empty 0,
    RuleProves.{0} (fun C => C.EdgeTests r (C.sampled r m)) σ ∧ ¬RuleProves.{0} (fun C => C.EdgeTests r (C.sampled r 1)) σ :=
  ⟨certSentence 0, (edge_sampled_iff_zfc hr hr2 hm _).2 certSentence_strict.1, fun h => certSentence_strict.2 ((edge_sampled_iff_zfcMinus hr hr2 _).1 h)⟩

end Samples
