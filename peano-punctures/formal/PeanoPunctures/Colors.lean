import PeanoPunctures.BackForth

/-!
# Extending a finite match in two densely colored orders

This is the child-order argument in the tree construction. Composing the
source coloring with a permutation specifies the induced action on colors.
-/

open Order

namespace PeanoPunctures.Colors

variable {A B C : Type*} [LinearOrder A] [LinearOrder B] (c : A → C) (d : B → C)

def DenseColors : Prop := ∀ k x y, x < y → ∃ z, x < z ∧ z < y ∧ c z = k

abbrev Match := {p : PartialIso A B // ∀ z ∈ p.val, c z.1 = d z.2}

private theorem swap_mem (p : PartialIso A B) (a : A) (b : B) :
    (b, a) ∈ p.comm.val ↔ (a, b) ∈ p.val := by
  change (b, a) ∈ p.val.image (Equiv.prodComm A B) ↔ _
  rw [← Finset.mem_coe, Finset.coe_image, Equiv.image_eq_preimage_symm]
  rfl

private def flip (p : Match c d) : Match d c :=
  ⟨p.val.comm, fun ⟨b,a⟩ h ↦ (p.property (a,b) ((swap_mem _ _ _).mp h)).symm⟩

variable [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B]

private theorem add_left (hd : DenseColors d) (p : Match c d) (a : A) :
    ∃ q ≥ p, ∃ b, (a,b) ∈ q.val.val := by
  by_cases done : ∃ b, (a,b) ∈ p.val.val
  · exact ⟨p, le_rfl, done⟩
  obtain ⟨u, hu⟩ := PartialIso.exists_across p.val a
  let lo := (p.val.val.filter (fun z ↦ z.2 < u)).image Prod.snd
  obtain ⟨l, hl, hlu⟩ := exists_between_finsets lo {u} (by
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_singleton.mp hy]
    exact (Finset.mem_filter.mp hz).2)
  obtain ⟨b, h₁, h₂, hcol⟩ := hd (c a) l u (hlu _ (by simp))
  have across : ∀ z ∈ p.val.val, cmp z.1 a = cmp z.2 b := by
    rintro ⟨x,y⟩ h
    have hxy : cmp x a = cmp y u := hu _ h
    have ne : x ≠ a := fun he ↦ done ⟨y, he ▸ h⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · have hy := (lt_iff_lt_of_cmp_eq_cmp hxy).mp lt
      have hyl : y < l := hl _ (Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_filter.mpr ⟨h, hy⟩, rfl⟩)
      exact ((cmp_eq_lt_iff _ _).mpr lt).trans ((cmp_eq_lt_iff _ _).mpr (hyl.trans h₁)).symm
    · have hy := (lt_iff_lt_of_cmp_eq_cmp (cmp_eq_cmp_symm.mp hxy)).mp gt
      exact ((cmp_eq_gt_iff _ _).mpr gt).trans ((cmp_eq_gt_iff _ _).mpr (h₂.trans hy)).symm
  refine ⟨⟨⟨insert (a,b) p.val.val, ?_⟩, ?_⟩, Finset.subset_insert _ _,
    b, Finset.mem_insert_self _ _⟩
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · simp
    · exact cmp_eq_cmp_symm.mpr (across _ hy)
    · exact across _ hx
    · exact p.val.property _ hx _ hy
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hcol.symm
    · exact p.property _ hz

variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]

theorem extend [Countable A] [Countable B] (hc : DenseColors c) (hd : DenseColors d)
    (p : Match c d) :
    ∃ e : A ≃o B, (∀ a, c a = d (e a)) ∧ ∀ z ∈ p.val.val, e z.1 = z.2 := by
  have right (q : Match c d) (b : B) : ∃ r ≥ q, ∃ a, (a,b) ∈ r.val.val := by
    obtain ⟨t, h, a, ha⟩ := add_left d c hc (flip c d q) b
    refine ⟨flip d c t, ?_, a, (swap_mem _ _ _).mpr ha⟩
    change (flip c d q).val.val ⊆ t.val.val at h
    change q.val.val ⊆ t.val.comm.val
    rintro ⟨x,y⟩ hxy
    exact (swap_mem _ _ _).mpr (h ((swap_mem _ _ _).mpr hxy))
  obtain ⟨e, he, hs⟩ := back_forth p (fun q a b ↦ (a,b) ∈ q.val.val)
    (fun {q r} h ↦ by change q.val.val ⊆ r.val.val at h; exact fun {_ _} hx ↦ h hx)
    (fun q a b x y h g ↦ eq_iff_eq_of_cmp_eq_cmp (q.val.property _ h _ g))
    (add_left c d hd) right
  have mono : ∀ {a x}, e a ≤ e x ↔ a ≤ x := by
    intro a x
    obtain ⟨q, _, h⟩ := hs {a,x}
    exact (le_iff_le_of_cmp_eq_cmp (q.val.property _ (h a (by simp)) _ (h x (by simp)))).symm
  refine ⟨⟨e, mono⟩, ?_, fun ⟨a,b⟩ h ↦ he a b h⟩
  intro a
  obtain ⟨q, _, h⟩ := hs {a}
  exact q.property _ (h a (by simp))

end PeanoPunctures.Colors
