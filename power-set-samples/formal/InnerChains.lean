import InnerSamples

/-! Sequences of samples of any length of the model, by induction inside the model.
The last sample can still be adapted to any finite set, until the next one is chosen. -/

open Classical

set_option linter.unusedSectionVars false

namespace Samples.Uni
variable {M : Type u} [Uni M]

/-- `f` is a sequence with places up to `j`. Its members satisfy `S1`, neighbours `S2`, and three in a row `S3`. -/
def Chn (S1 : M → Prop) (S2 : M → M → Prop) (S3 : M → M → M → Prop) (f j : M) : Prop :=
  (∀ i D, OnPair Uni.mem f i D → i ε j ∨ i = j) ∧ (∀ i, i ε j ∨ i = j → ∃ D, OnPair Uni.mem f i D ∧ ∀ D', OnPair Uni.mem f i D' → D' = D) ∧
  (∀ i D, OnPair Uni.mem f i D → S1 D) ∧
  (∀ i i' D D', IsSucc Uni.mem i i' → OnPair Uni.mem f i D → OnPair Uni.mem f i' D' → S2 D D') ∧
  ∀ i i' i'' D D' D'', IsSucc Uni.mem i i' → IsSucc Uni.mem i' i'' → OnPair Uni.mem f i D → OnPair Uni.mem f i' D' → OnPair Uni.mem f i'' D'' → S3 D D' D''

section
variable {S1 : M → Prop} {S2 : M → M → Prop} {S3 : M → M → M → Prop}
theorem cl_chn (h1 : C1 S1) (h2 : C2 S2) (h3 : C3 S3) : C2 (Chn S1 S2 S3) := by show Cl _; unfold Chn; cl

theorem Chn.one {z D : M} (hz : IsZero Uni.mem z) (h : S1 D) : ∃ f, Chn S1 S2 S3 f z ∧ OnPair Uni.mem f z D := by
  obtain ⟨f, hf⟩ := axm.insert_pair z z D
  have hf : ∀ i D', OnPair Uni.mem f i D' ↔ i = z ∧ D' = D := fun i D' => (hf i D').trans (or_iff_right fun ⟨p, _, k⟩ => hz p k)
  refine ⟨f, ⟨fun i D' k => .inr ((hf _ _).1 k).1, fun i hi => ⟨D, (hf _ _).2 ⟨hi.resolve_left (hz i), rfl⟩, fun D' k => ((hf _ _).1 k).2⟩,
    fun i D' k => ((hf _ _).1 k).2 ▸ h, fun i i' D D' s _ k => ?_, fun i i' i'' D D' D'' s _ _ k => ?_⟩, (hf _ _).2 ⟨rfl, rfl⟩⟩
  · exact absurd (((hf _ _).1 k).1 ▸ hz) (ZFminus.succ_ne_zero s)
  · exact absurd (((hf _ _).1 k).1 ▸ hz) (ZFminus.succ_ne_zero s)

/-- Add one more sample. -/
theorem Chn.ext {f j j' D D' : M} (h : Chn S1 S2 S3 f j) (sj : IsSucc Uni.mem j j') (hD : OnPair Uni.mem f j D) (h1 : S1 D') (h2 : S2 D D')
    (h3 : ∀ i P, IsSucc Uni.mem i j → OnPair Uni.mem f i P → S3 P D D') : ∃ f', Chn S1 S2 S3 f' j' ∧ OnPair Uni.mem f' j D ∧ OnPair Uni.mem f' j' D' := by
  obtain ⟨f', hf⟩ := axm.insert_pair f j' D'
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  have jj' : j ε j' := (sj j).2 (.inr rfl)
  have no : ∀ {i}, i ε j ∨ i = j → i ≠ j' := fun {i} k e => by
    subst e; exact k.elim (axm.asymm jj') fun e => irr j (by rw [e] at jj'; exact jj')
  have old : ∀ {i X}, i ε j ∨ i = j → (OnPair Uni.mem f' i X ↔ OnPair Uni.mem f i X) := fun {i X} k => (hf i X).trans (or_iff_left fun e => no k e.1)
  have new : ∀ {X}, OnPair Uni.mem f' j' X ↔ X = D' := fun {X} => (hf j' X).trans ⟨fun k => k.elim (fun k => absurd rfl (no (a1 _ _ k))) fun k => k.2, fun k => .inr ⟨rfl, k⟩⟩
  have cs : ∀ {i X}, OnPair Uni.mem f' i X → (i ε j ∨ i = j) ∨ i = j' := fun {i X} k => ((hf i X).1 k).imp (a1 i X) fun k => k.1
  -- predecessors of old places are old
  have pre : ∀ {i i'}, IsSucc Uni.mem i i' → i' ε j ∨ i' = j → ∀ {X}, OnPair Uni.mem f' i X → i ε j ∨ i = j := fun {i i'} s k X q0 => by
    refine (cs q0).resolve_right fun e => ?_
    subst e
    have l : i ε i' := (s i).2 (.inr rfl)
    obtain ⟨p, hp⟩ := axm.pairing i i'
    rcases k with k | rfl
    · -- a cycle of three
      obtain ⟨t, ht⟩ := ex_ins p j
      obtain ⟨m, hm, q⟩ := axm.foundation t ⟨i, (ht i).2 (.inl ((hp i).2 (.inl rfl)))⟩
      rcases (ht m).1 hm with k' | rfl
      · rcases (hp m).1 k' with rfl | rfl
        · exact q j jj' ((ht j).2 (.inr rfl))
        · exact q i l ((ht i).2 (.inl ((hp i).2 (.inl rfl))))
      · exact q i' k ((ht i').2 (.inl ((hp i').2 (.inr rfl))))
    · exact axm.asymm jj' l
  have inj : ∀ {i}, IsSucc Uni.mem i j' → i = j := fun s => axm.succ_inj s sj
  have un : ∀ {X}, OnPair Uni.mem f j X → X = D := fun k => by
    obtain ⟨E, _, u⟩ := a2 j (.inr rfl); exact (u _ k).trans (u _ hD).symm
  refine ⟨f', ⟨fun i X k => (cs k).elim (fun k => .inl ((sj i).2 k)) .inr, fun i hi => ?_, fun i X k => ?_, fun i i' X X' s k k' => ?_,
    fun i i' i'' X X' X'' s s' k k' k'' => ?_⟩, (old (.inr rfl)).2 hD, new.2 rfl⟩
  · by_cases e : i = j'
    · subst e; exact ⟨D', new.2 rfl, fun X k => new.1 k⟩
    · have hi := (sj i).1 (hi.resolve_right e)
      obtain ⟨X, k, u⟩ := a2 i hi
      exact ⟨X, (old hi).2 k, fun X' k' => u X' ((old hi).1 k')⟩
  · rcases cs k with l | rfl
    · exact a3 i X ((old l).1 k)
    · exact new.1 k ▸ h1
  · rcases cs k' with l | rfl
    · exact a4 i i' X X' s ((old (pre s l k)).1 k) ((old l).1 k')
    · obtain rfl := inj s
      rw [new.1 k', un ((old (.inr rfl)).1 k)]; exact h2
  · rcases cs k'' with l | rfl
    · have l' := pre s' l k'
      exact a5 i i' i'' X X' X'' s s' ((old (pre s l' k)).1 k) ((old l').1 k') ((old l).1 k'')
    · obtain rfl := inj s'
      have l' : i' ε i' ∨ i' = i' := .inr rfl
      rw [new.1 k'', un ((old l').1 k')]
      exact h3 i X s ((old (pre s l' k)).1 k)
end

/-! ### The conditions on samples -/

/-- `c` is the largest member of `D`. -/
def Mx (D c : M) : Prop := c ε D ∧ ∀ x, x ε D → x ε c ∨ x = c
theorem cl_mx : C2 (Mx (M := M)) := by show Cl _; unfold Mx; cl
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := Mx) cl_mx ?_ ?_) <;> vt)

def Q1 (κ W d D : M) : Prop := ∃ n, (Num Uni.mem n ∧ d ε n) ∧ Smp κ W D n
def Q2 (κ W d e B D D' : M) : Prop := ∃ c, (Mx D c ∧ ∀ x, x ε D → x ε D') ∧
  (∀ n n', (Num Uni.mem n ∧ Num Uni.mem n') ∧ Smp κ W D n ∧ Smp κ W D' n' → n ε n') ∧ Gd e κ d B D c D' ∧ ∀ a, a ε D → ∀ z, Lz e κ d a a z → z ε D'
def Q3 (κ d e B D D' D'' : M) : Prop := ∃ c, Mx D c ∧ (∀ t, t ε D' → ∀ z, Rz e κ d D t z → z ε D'') ∧ Tw e κ d B D c D' D''
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of7 (P := Gd) cl_gd ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> vt)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of4 (P := Tw _ _ _ _) (cl_tw _ _ _ _) ?_ ?_ ?_ ?_) <;> vt)
theorem cl_q1 (κ W d : M) : C1 (Q1 κ W d) := by show Cl _; unfold Q1; cl
theorem cl_q2 (κ W d e B : M) : C2 (Q2 κ W d e B) := by show Cl _; unfold Q2; cl
theorem cl_q3 (κ d e B : M) : C3 (Q3 κ d e B) := by show Cl _; unfold Q3; cl
/-- A sequence of samples with places up to `j`. -/
abbrev Sq (κ W d e B : M) : M → M → Prop := Chn (Q1 κ W d) (Q2 κ W d e B) (Q3 κ d e B)
theorem cl_sq (κ W d e B : M) : C2 (Sq κ W d e B) := cl_chn (cl_q1 ..) (cl_q2 ..) (cl_q3 ..)
macro_rules | `(tactic| cl_atom) => `(tactic| (with_reducible refine Cl.of2 (P := Sq _ _ _ _ _) (cl_sq _ _ _ _ _) ?_ ?_) <;> vt)

theorem smp_num {κ W D : M} {n n' : Om M} (h : Smp κ W D n.1) (h' : Smp κ W D n'.1) : n = n' :=
  Subtype.ext (ext fun k => ⟨fun hk => let l := num_mem _ n.2 k hk; (h'.2.1 k l).1 ((h.2.1 k l).2 hk),
    fun hk => let l := num_mem _ n'.2 k hk; (h.2.1 k l).1 ((h'.2.1 k l).2 hk)⟩)

theorem smp_max {κ : Od M} {W D n : M} (h : Smp κ.1 W D n) : ∃ c, Mx D c := by
  obtain ⟨m, hm, l⟩ := FO.max ⟨h.1.1, fun x hx => κ.2.mem (h.1.2.2 x hx)⟩ ⟨W, h.1.2.1⟩
  exact ⟨m.1, hm, fun x hx => le_def.1 (l ⟨x, κ.2.mem (h.1.2.2 x hx)⟩ hx)⟩

/-- Samples up to `j` are chosen, and sample `j+1` can still be adapted to any finite set `K`. -/
def Pn (κ W d e B j : M) : Prop := ∃ F C c n, ((Mx F c ∧ Fi C) ∧ Num Uni.mem n) ∧ ∀ K, Fi K → ∃ f j' D, ((IsSucc Uni.mem j j' ∧ Sq κ W d e B f j') ∧
  (OnPair Uni.mem f j F ∧ OnPair Uni.mem f j' D) ∧ Smp κ W D n) ∧ Tw e κ d B F c D K ∧ (∀ x, x ε D → x ε c ∨ x = c → x ε C) ∧ ∀ t, t ε D → Cw e κ d F c t C

namespace Sys
variable {κ W : Od M} {d q b w : Om M} {e B S : M} (h : Sys κ W d q b w e B S)
include h

theorem first : Pn κ.1 W.1 d.1 e B (0 : Om M).1 := by
  have Wκ := h.fst.om h.om
  obtain ⟨V, sV, hV⟩ := sz_one W.1
  obtain ⟨D, sm, _, _⟩ := h.make (Y := fun _ => True) (.const _) (fun β hβ => let ⟨x, a, b, _⟩ := h.fst.gt (x := ⟨β, κ.2.mem hβ⟩) hβ; ⟨x.1, b, a, trivial⟩) Wκ le_rfl
    (V := V) ⟨_, Subtype.prop _, sV⟩ (fun x hx => (hV x).1 hx ▸ Wκ) ((hV _).2 rfl) sV (n := d + 1) le_add_self fun k hk =>
      absurd ((hV _).1 hk ▸ (h.om _).2 k.2) (irr _)
  obtain ⟨c, mx⟩ := smp_max sm
  obtain ⟨Q, sQ, hQ⟩ := h.rz_all (Sys.smp_sz sm) sm.1.2.2 fun _ h => h
  obtain ⟨g, hg⟩ := Fi.bound ⟨_, Subtype.prop _, sQ⟩
  let n' := max (d + 1 + 1) (max g (rm q b w (d+1)))
  have l1 : d + 1 < n' := (Om.lt_s.2 le_rfl).trans_le (le_max_left _ _)
  obtain ⟨C, fC, k⟩ := h.plan (P := D) (fun _ h => h) sm mx.1 mx.2 l1 ((le_max_right _ _).trans (le_max_right _ _)) fun t ht k r =>
    (hg k ((hQ _).2 ⟨t, ht, r⟩)).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨D, C, c, n'.1, ⟨⟨mx, fC⟩, n'.2⟩, fun K fK => ?_⟩
  obtain ⟨D', sm', k1, k2, k3, k4, _, k6, k7⟩ := k K fK
  have q1 : Q1 κ.1 W.1 d.1 D := ⟨(d+1).1, ⟨(d+1).2, (Om.lt_s.2 le_rfl : d < d + 1)⟩, sm⟩
  have q1' : Q1 κ.1 W.1 d.1 D' := ⟨n'.1, ⟨n'.2, (Om.lt_s.2 le_rfl : d < d + 1).trans l1⟩, sm'⟩
  obtain ⟨f, hf, hD⟩ := Chn.one (S1 := Q1 κ.1 W.1 d.1) (S2 := Q2 κ.1 W.1 d.1 e B) (S3 := Q3 κ.1 d.1 e B) Om.zero_spec q1
  obtain ⟨f', hf', a, a'⟩ := hf.ext (Om.succ_spec 0) hD q1' ⟨c, ⟨mx, k1⟩, fun m m' ⟨⟨h1, h2⟩, h3, h4⟩ => by
      have e1 : m = (d + 1).1 := congrArg Subtype.val (smp_num (n := ⟨m, h1⟩) h3 sm)
      have e2 : m' = n'.1 := congrArg Subtype.val (smp_num (n := ⟨m', h2⟩) h4 sm')
      rw [e1, e2]; exact l1, k3, fun a ha z hz => k2 a ha z ⟨a, .inl ha, .inl hz⟩⟩ fun i P s _ => absurd Om.zero_spec (ZFminus.succ_ne_zero s)
  exact ⟨f', _, D', ⟨⟨Om.succ_spec 0, hf'⟩, ⟨a, a'⟩, sm'⟩, k4, k6, k7⟩

theorem next {j : Om M} (hj : Pn κ.1 W.1 d.1 e B j.1) : Pn κ.1 W.1 d.1 e B j.succ.1 := by
  obtain ⟨F, C, c, n, ⟨⟨mx, fC⟩, nn⟩, k⟩ := hj
  let n1 : Om M := ⟨n, nn⟩
  obtain ⟨g, hg⟩ := fC.bound
  let n' := max (n1 + 1) (max g (rm q b w n1))
  have l1 : n1 < n' := (Om.lt_s.2 le_rfl).trans_le (le_max_left _ _)
  obtain ⟨K, hK⟩ := ex_un2 n'.1 C
  obtain ⟨f, j', D, ⟨⟨sj, sq⟩, ⟨a, a'⟩, sm⟩, tw, k1, k2⟩ := k K ((fi_num _ n'.2).un fC K hK)
  obtain rfl : j' = j.succ.1 := axm.succ_unique sj j.succ_spec
  obtain ⟨_, ⟨mx1, sub⟩, _, _, _⟩ := sq.2.2.2.1 _ _ _ _ sj a a'
  have oD : ∀ {x}, x ε D → IsOrd x := fun hx => κ.2.mem (sm.1.2.2 _ hx)
  have WF : W.1 ε F := by obtain ⟨m, _, k⟩ := sq.2.2.1 _ _ a; exact k.1.2.1
  have low : ∀ k : Om M, k.1 ε c := fun k => (mx.2 _ WF).elim (fun l => (oD (sub c mx.1)).tr ((h.om _).2 k.2) l) fun e => e ▸ (h.om _).2 k.2
  obtain ⟨c', mx'⟩ := smp_max sm
  obtain ⟨C', fC', k⟩ := h.plan (P := F) (n := n1) sub sm mx'.1 mx'.2 l1 ((le_max_right _ _).trans (le_max_right _ _)) fun t ht k r =>
    (hg k (k2 t ht _ r (.inl (low k)))).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨D, C', c', n'.1, ⟨⟨mx', fC'⟩, n'.2⟩, fun K' fK' => ?_⟩
  obtain ⟨D', sm', k3, k4, k5, k6, k7, k8, k9⟩ := k K' fK'
  have q1' : Q1 κ.1 W.1 d.1 D' := by
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := sq.2.2.1 _ _ a'
    have e1 : (⟨m, h1⟩ : Om M) = n1 := smp_num h3 sm
    exact ⟨n'.1, ⟨n'.2, lt_trans (b := n1) (by rw [← e1]; exact h2 : d < n1) l1⟩, sm'⟩
  obtain ⟨f', hf', b, b'⟩ := sq.ext j.succ.succ_spec a' q1' ⟨c', ⟨mx', k3⟩, fun m m' ⟨⟨h1, h2⟩, h3, h4⟩ => by
      have e1 : m = n1.1 := congrArg Subtype.val (smp_num (n := ⟨m, h1⟩) h3 sm)
      have e2 : m' = n'.1 := congrArg Subtype.val (smp_num (n := ⟨m', h2⟩) h4 sm')
      rw [e1, e2]; exact l1, k5, fun a ha z hz => k4 a ha z ⟨a, .inr rfl, .inl hz⟩⟩ fun i P s hP => by
    obtain rfl := axm.succ_inj s sj
    obtain rfl : P = F := by obtain ⟨E, _, u⟩ := sq.2.1 j.1 (.inl ((sj j.1).2 (.inr rfl))); exact (u _ hP).trans (u _ a).symm
    refine ⟨c, mx, k4, fun a ha p hp up => ?_⟩
    obtain ⟨u, v, i1, i2, i3, i4⟩ := tw a ha p hp up
    refine ⟨u, v, i1, i2, i3, fun k hk l => i4 k ((hK k).2 ?_) l⟩
    rcases k7 k hk with r | r | ⟨t, ht, r⟩ | r
    · exact .inl r
    · exact .inr (k1 k r l)
    · exact .inr (k2 t ht k r l)
    · exfalso
      have cc := mx'.2 c (sub c mx.1)
      have oc := oD mx'.1
      have : k ε c' ∨ k = c' := by
        rcases l with l | rfl
        · exact .inl (cc.elim (oc.tr l) fun e => e ▸ l)
        · exact cc
      exact this.elim (axm.asymm r) fun e => irr _ (e ▸ r)
  exact ⟨f', _, D', ⟨⟨j.succ.succ_spec, hf'⟩, ⟨b, b'⟩, sm'⟩, k6, k8, k9⟩

/-- **Sequences of samples of every length of the model.** -/
theorem chain (j : Om M) : ∃ f, Sq κ.1 W.1 d.1 e B f j.succ.1 := by
  have : Pn κ.1 W.1 d.1 e B j.1 := Om.ind' (P := fun j : Om M => Pn κ.1 W.1 d.1 e B j.1) (Q := fun j => Pn κ.1 W.1 d.1 e B j)
    (by show Cl _; unfold Pn; cl) (fun _ => Iff.rfl) h.first (fun _ => h.next) j
  obtain ⟨F, C, c, n, _, k⟩ := this
  obtain ⟨z, hz⟩ := ex_emp (M := M)
  obtain ⟨f, j', D, ⟨⟨sj, sq⟩, _⟩, _⟩ := k z (fi_zero hz)
  exact ⟨f, axm.succ_unique sj j.succ_spec ▸ sq⟩
end Sys
end Samples.Uni
