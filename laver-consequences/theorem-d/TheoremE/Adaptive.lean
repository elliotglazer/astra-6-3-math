import TheoremE.Race

/-! The scan runs at a larger radius than an adaptive client may ever reach.
Its certificate supplies both termination and the bound for every legal next move. -/

namespace TheoremE.Book

variable (b : Book)

def Sweep (M r s v : Nat) :=
  Loop b.Scan M M r ∧ b.Scan r s ∧ Loop b.Scan (3*s+3) s v

inductive Play (s : Nat) : Nat → Nat → Prop
  | start : Play s 0 s
  | move {j y c x t r} : Play s j y → b.Allowed y c x → b.First c x t r →
      Play s (j+1) (max y (max t r.value))

/-- Every history stays in range and every permitted continuation has a first reply. -/
def Control (s v : Nat) := ∀ j y, j ≤ 3*s+3 → b.Play s j y →
  y ≤ v ∧ (j < 3*s+3 → ∀ c x, b.Allowed y c x →
    ∃ t r, b.First c x t r ∧ max y (max t r.value) < v ∧
      ((∀ i, b.premise c i) →
        ∃ i a, r = .output a ∧ b.program c x i = some a ∧ t = 2*i+1))

variable {b} {M r s v n j y z : Nat}

theorem increasing (run : Loop b.Scan n y z) : y ≤ z := by
  induction run with
  | nil => exact le_rfl
  | step h _ ih => have := h.room; omega

theorem unique (a : Loop b.Scan n y z) (d : Loop b.Scan n y v) : z = v := by
  induction a generalizing v with
  | nil => cases d; rfl
  | step h _ ih =>
    cases d with
    | step k t =>
      have eq := Nat.le_antisymm (h.le k le_rfl) (k.le h le_rfl)
      exact ih (eq.symm ▸ t)

theorem Sweep.unique (a : b.Sweep M r s v) {r' s' v'} (d : b.Sweep M r' s' v') :
    r = r' ∧ s = s' ∧ v = v' := by
  obtain ⟨u,h,k⟩ := a
  obtain ⟨u',h',k'⟩ := d
  obtain rfl := Book.unique u u'
  obtain rfl := Nat.le_antisymm (h.le h' le_rfl) (h'.le h le_rfl)
  exact ⟨rfl,rfl,Book.unique k k'⟩

theorem Play.large (p : b.Play s j y) : s ≤ y := by
  induction p with
  | start => exact le_rfl
  | move _ _ _ ih => exact ih.trans (le_max_left ..)

/-- A sharper prefix bound retains the unused suffix of the scan. -/
theorem Play.suffix (p : b.Play s j y) (run : Loop b.Scan n s v) (le : j ≤ n) :
    ∃ u, y ≤ u ∧ Loop b.Scan (n-j) u v := by
  induction p with
  | start => exact ⟨s,le_rfl,run⟩
  | @move j y c x t r p ok first ih =>
    obtain ⟨u,yu,suffix⟩ := ih (by omega)
    rw [show n-j = n-(j+1)+1 by omega] at suffix
    cases suffix with
    | step h rest =>
      obtain ⟨_,_,g,lt⟩ := h.reply yu ok
      obtain ⟨rfl,rfl⟩ := first.unique g
      exact ⟨_,lt.le,rest⟩

theorem Sweep.control (h : b.Sweep M r s v) : b.Control s v := by
  intro j y le p
  obtain ⟨u,yu,run⟩ := p.suffix h.2.2 le
  refine ⟨yu.trans (increasing run), ?_⟩
  intro lt c x ok
  rw [show 3*s+3-j = 3*s+3-(j+1)+1 by omega] at run
  cases run with
  | step k rest =>
    obtain ⟨t,a,f,small⟩ := k.reply yu ok
    exact ⟨t,a,f,small.trans_le (increasing rest),f.actual⟩

/-- Ordinary program and proof sizes remain hypotheses in the applications.
Only correctness of returned outputs is needed, since the sweep supplies termination. -/
def Computes (b : Book) (r : Nat) (f : Nat → Nat) :=
  ∃ c, b.valid c ∧ c < limit r ∧ (∀ i, b.premise c i) ∧
    ∀ x i a, b.program c x i = some a → a = f x

variable {f g : Nat → Nat}

theorem Sweep.initial (h : b.Sweep M r s v) (hf : b.Computes r f) : f M < s := by
  obtain ⟨c,val,cost,truth,out⟩ := hf
  obtain ⟨_,_,hit,lt⟩ := h.2.1.reply le_rfl (show b.Allowed r c M from
    ⟨val,cost,increasing h.1⟩)
  obtain ⟨i,a,rfl,ha,_⟩ := hit.actual truth
  rw [← out M i a ha]
  exact lt_of_le_of_lt ((le_max_right _ a).trans (le_max_right ..)) lt

def Reached (b : Book) (s j x : Nat) := ∃ y, b.Play s j y ∧ x ≤ y

theorem Reached.next {x} (p : b.Reached s j x) (h : b.Sweep M r s v)
    (lt : j < 3*s+3) (hf : b.Computes r f) : b.Reached s (j+1) (f x) := by
  obtain ⟨y,play,xy⟩ := p
  obtain ⟨c,val,cost,truth,out⟩ := hf
  have rs := h.2.1.room
  have ok : b.Allowed y c x := ⟨val,cost.trans_le (limit_mono
    (le_trans (by omega : r ≤ s) play.large)),xy⟩
  obtain ⟨t,a,hit,_,good⟩ := (h.control j y lt.le play).2 lt c x ok
  obtain ⟨i,z,rfl,hz,_⟩ := good truth
  exact ⟨_,.move play ok hit,(out x i z hz).symm.le.trans
    ((le_max_right _ z).trans (le_max_right ..))⟩

theorem Reached.bound {x} (p : b.Reached s j x) (h : b.Sweep M r s v)
    (le : j ≤ 3*s+3) : x ≤ v := by
  obtain ⟨y,play,xy⟩ := p
  exact xy.trans (h.control j y le play).1

theorem Sweep.words (h : b.Sweep M r s v) (hf : b.Computes r f) (hg : b.Computes r g)
    {x k : Nat} (xs : x ≤ s) (ks : k ≤ s) :
    (fun i ↦ f (g (f i)))^[k] x ≤ v := by
  suffices b.Reached s (3*k) ((fun i ↦ f (g (f i)))^[k] x) from this.bound h (by omega)
  induction k with
  | zero => exact ⟨_,.start,xs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.mul_succ]
    exact (((ih (by omega)).next h (by omega) hf).next h (by omega) hg).next h (by omega) hf

theorem Sweep.diagonal (h : b.Sweep M r s v) (hf : b.Computes r f) (hg : b.Computes r g) :
    (fun i ↦ f (g i))^[f M] (f M) ≤ v := by
  have small := h.initial hf
  have aux (k : Nat) (ks : k ≤ s) : b.Reached s (2*k) ((fun i ↦ f (g i))^[k] (f M)) := by
    induction k with
    | zero => exact ⟨_,.start,small.le⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.mul_succ]
      exact ((ih (by omega)).next h (by omega) hg).next h (by omega) hf
  exact (aux _ small.le).bound h (by omega)

end TheoremE.Book
