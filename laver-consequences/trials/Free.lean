import Std

/-! A free ultrafilter on the natural numbers, using only Lean's standard library. -/
namespace TrialLimit

abbrev Event := Nat → Prop
abbrev Family := Event → Prop

def Sub (a b : Family) := ∀ p, a p → b p
def Chain (c : Family → Prop) := ∀ a, c a → ∀ b, c b → Sub a b ∨ Sub b a
def join (c : Family → Prop) : Family := fun p ↦ ∃ a, c a ∧ a p

theorem Sub.refl (a : Family) : Sub a a := fun _ h ↦ h
theorem Sub.trans {a b c : Family} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun _ e ↦ k _ (h _ e)
theorem Sub.antisymm {a b : Family} (h : Sub a b) (k : Sub b a) : a = b :=
  funext fun p ↦ propext ⟨h p,k p⟩

/-- Closure of the starting family under a progressive operation and nonempty chain unions. -/
inductive Stage (a : Family) (f : Family → Family) : Family → Prop
  | base : Stage a f a
  | step {x} : Stage a f x → Stage a f (f x)
  | limit (c) : (∃ x, c x) → Chain c → (∀ x, c x → Stage a f x) → Stage a f (join c)

section
variable {a : Family} {f : Family → Family} {x : Family}

theorem bottom (s : Stage a f x) (inc : ∀ y, Sub y (f y)) : Sub a x := by
  induction s with
  | base => exact .refl _
  | step _ ih => exact ih.trans (inc _)
  | limit c ne _ _ ih =>
    obtain ⟨y,hy⟩ := ne
    exact fun p e ↦ ⟨y,hy,ih y hy p e⟩

def Nice (a : Family) (f : Family → Family) (x : Family) :=
  ∀ y, Stage a f y → Sub y x ∨ Sub (f x) y

theorem splitAt (s : Stage a f x) (inc : ∀ y, Sub y (f y))
    (below : ∀ y, Stage a f y → Sub y x → ¬ Sub x y → Sub (f y) x) : Nice a f x := by
  intro y h
  induction h with
  | base => exact .inl (bottom s inc)
  | @step y sy ih =>
    rcases ih with e | e
    · by_cases g : Sub x y
      · rw [e.antisymm g]; exact .inr (.refl _)
      · exact .inl (below y sy e g)
    · exact .inr (e.trans (inc _))
  | limit c _ _ _ ih =>
    by_cases h : ∀ z, c z → Sub z x
    · exact .inl fun p ⟨z,hz,e⟩ ↦ h z hz p e
    obtain ⟨z,hz⟩ := Classical.not_forall.mp h
    obtain ⟨m,no⟩ := Classical.not_imp.mp hz
    exact .inr fun p e ↦ ⟨z,m,(ih z m).resolve_left no p e⟩

theorem niceBelow (s : Stage a f x) (inc : ∀ y, Sub y (f y)) :
    ∀ z, Stage a f z → Sub z x → Nice a f z := by
  suffices ∀ y, Stage a f y → Sub y x → ¬ Sub x y → Nice a f y by
    intro z sz zx
    by_cases e : Sub x z
    · rw [zx.antisymm e]
      exact splitAt s inc fun y sy yx no ↦ (this y sy yx no x s).resolve_left no
    exact this z sz zx e
  induction s with
  | base => exact fun y sy _ no ↦ (no (bottom sy inc)).elim
  | @step x sx ih =>
    have nx := splitAt sx inc fun y sy yx no ↦ (ih y sy yx no x sx).resolve_left no
    intro y sy _ no
    have yx := (nx y sy).resolve_right no
    by_cases e : Sub x y
    · rwa [yx.antisymm e]
    exact ih y sy yx e
  | limit c ne ch all ih =>
    intro y sy _ no
    have ex : ∃ z, c z ∧ ¬ Sub z y := by
      apply Classical.byContradiction
      intro miss
      exact no fun p ⟨z,hz,e⟩ ↦ Classical.byContradiction fun bad ↦
        miss ⟨z,hz,fun k ↦ bad (k p e)⟩
    obtain ⟨z,hz,ny⟩ := ex
    have nz := splitAt (all z hz) inc fun w sw wz k ↦
      (ih z hz w sw wz k z (all z hz)).resolve_left k
    have yz := (nz y sy).resolve_right (fun k ↦ ny ((inc z).trans k))
    exact ih z hz y sy yz ny

theorem fixed (a : Family) (inc : ∀ y, Sub y (f y)) : ∃ x, Stage a f x ∧ f x = x := by
  have chain : Chain (Stage a f) := by
    intro u su v sv
    rcases niceBelow su inc u su (.refl _) v sv with vu|uv
    · exact .inr vu
    · exact .inl ((inc _).trans uv)
  have h : Stage a f (join (Stage a f)) :=
    .limit _ ⟨a,.base⟩ chain (fun _ e ↦ e)
  exact ⟨_,h,Sub.antisymm (fun p e ↦ ⟨_,.step h,e⟩) (inc _)⟩

end

def eventually (p : Event) := ∃ n, ∀ i, n ≤ i → p i
structure Filter (u : Family) : Prop where
  tails : Sub eventually u
  up : ∀ {p q}, u p → (∀ i, p i → q i) → u q
  both : ∀ {p q}, u p → u q → u (fun i ↦ p i ∧ q i)
  proper : ¬ u (fun _ ↦ False)

theorem initial : Filter eventually := by
  refine ⟨.refl _,?_,?_,?_⟩
  · exact fun ⟨n,h⟩ g ↦ ⟨n,fun i e ↦ g i (h i e)⟩
  · exact fun ⟨n,h⟩ ⟨m,g⟩ ↦ ⟨max n m,fun i e ↦ ⟨h i (by omega),g i (by omega)⟩⟩
  · exact fun ⟨n,h⟩ ↦ h n (Nat.le_refl n)

theorem combine {c : Family → Prop} (ne : ∃ x, c x) (ch : Chain c)
    (filters : ∀ x, c x → Filter x) : Filter (join c) := by
  obtain ⟨x,hx⟩ := ne
  refine ⟨fun p e ↦ ⟨x,hx,(filters x hx).tails p e⟩,?_,?_,?_⟩
  · exact fun ⟨z,hz,e⟩ g ↦ ⟨z,hz,(filters z hz).up e g⟩
  · rintro p q ⟨u,hu,e⟩ ⟨v,hv,d⟩
    rcases ch u hu v hv with uv|vu
    · exact ⟨v,hv,(filters v hv).both (uv p e) d⟩
    · exact ⟨u,hu,(filters u hu).both e (vu q d)⟩
  · exact fun ⟨z,hz,e⟩ ↦ (filters z hz).proper e

theorem maximal : ∃ u, Filter u ∧ ∀ v, Filter v → Sub u v → Sub v u := by
  classical
  let extend (u : Family) := ∃ v, Filter v ∧ Sub u v ∧ ¬ Sub v u
  let f (u : Family) := if h : extend u then h.choose else u
  have inc (u) : Sub u (f u) := by
    unfold f; split
    next h => exact h.choose_spec.2.1
    next => exact .refl _
  obtain ⟨u,s,e⟩ := fixed eventually inc
  have filt : Filter u := by
    clear e
    induction s with
    | base => exact initial
    | step _ ih =>
      unfold f; split
      next h => exact h.choose_spec.1
      next => exact ih
    | limit _ ne ch _ ih => exact combine ne ch ih
  refine ⟨u,filt,fun v hv uv ↦ ?_⟩
  apply Classical.byContradiction
  intro no
  have h : extend u := ⟨v,hv,uv,no⟩
  simp only [f,dite_eq_left h] at e
  exact h.choose_spec.2.2 (by rw [e]; exact .refl _)

structure Ultra where
  big : Family
  laws : Filter big
  decide : ∀ p, ¬ big p → big (fun i ↦ ¬ p i)

theorem free : Nonempty Ultra := by
  obtain ⟨u,h,m⟩ := maximal
  refine ⟨⟨u,h,?_⟩⟩
  intro p no
  apply Classical.byContradiction
  intro miss
  let v : Family := fun q ↦ u (fun i ↦ p i → q i)
  have sub : Sub u v := fun _ e ↦ h.up e fun _ q _ ↦ q
  have g : Filter v := by
    refine ⟨h.tails.trans sub,?_,?_,miss⟩
    · exact fun e f ↦ h.up e fun i q a ↦ f i (q a)
    · exact fun e f ↦ h.up (h.both e f) fun _ q a ↦ ⟨q.1 a,q.2 a⟩
  exact no (m v g sub p (h.tails _ ⟨0,fun _ _ a ↦ a⟩))

#print axioms free
end TrialLimit
