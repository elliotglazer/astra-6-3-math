import Consequences.Headroom
import Consequences.Insertion
import Consequences.Game

/-! Project the edge below j(4N), then play the game in that smaller order. -/

namespace Consequences.Rows

variable {T : Rows} (C : Cutoff T) {m : Nat}

def clip (T : Rows) (m : Nat) (P : T.Row) (x : Nat) :=
  if x < m then min m (T.act P x) else x

include C in
theorem clip_min (P : T.Row) (x : Nat) :
    T.clip m P (min m x) = min m (T.act P x) := by
  have := C.inflation P x
  unfold clip
  split
  · rw [show min m x = x by omega]
  omega

def project (hm : m ≤ T.cap) : Rows where
  Row := T.Row
  cap := m
  act := T.clip m
  crit P := min m (T.crit P)
  app := T.app
  comp := T.comp
  unit := T.unit
  identity x := by unfold clip; rw [T.identity]; split <;> omega
  compose P Q x := by
    by_cases e : x < m
    · rw [clip, ite_eq_left e, T.compose, clip.eq_1 T m Q x, ite_eq_left e, clip_min C]
    simp only [clip, ite_eq_right e]
  transport P Q x := by
    by_cases e : x < m
    · rw [clip.eq_1 T m P x, ite_eq_left e, clip_min C, T.transport, clip.eq_1 T m Q x, ite_eq_left e, clip_min C]
    simp only [clip, ite_eq_right e]
  critical P Q := by rw [T.critical, clip_min C]
  fix P x h := by unfold clip; rw [T.fix P x (by omega)]; split <;> omega
  mono P x y h := by
    have := T.mono P _ _ h
    unfold clip
    split <;> split <;> omega
  strict P x y h t := by
    unfold clip at *
    have ys : T.act P y < T.cap := by split at t <;> omega
    have := T.strict P _ _ h ys
    split at t <;> split <;> omega

theorem project_edge {d : Nat} {X Y : Col} (hm : m ≤ T.cap)
    (edge : T.Edge d X Y) (ok : Y d < m) : (project C hm).Edge d X Y := by
  have x := Nat.lt_trans edge.sep
    (Nat.lt_of_le_of_lt (edge.dst.le (Nat.zero_le _) (Nat.le_refl _)) ok)
  refine ⟨⟨edge.src.inc, x⟩, ⟨edge.dst.inc, ok⟩, edge.sep, ?_⟩
  intro i hi
  obtain ⟨P, cp, align, up⟩ := edge.witness _ hi
  refine ⟨P, ?_, ?_, ?_⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans (edge.src.le (Nat.zero_le _) (Nat.le_refl _))
      (Nat.le_of_lt x), cp⟩
  · intro k hk
    have kd : k ≤ d := by omega
    have := edge.src.le kd (Nat.le_refl _)
    have := edge.dst.le kd (Nat.le_refl _)
    change T.clip m P (X k) = Y k
    rw [clip, ite_eq_left (by omega), align _ hk]; omega
  · have := edge.dst.le (Nat.le_of_lt hi) (Nat.le_refl _)
    change T.clip m P (Y i) ≤ _
    rw [clip, ite_eq_left (by omega)]; omega

open Budget Game

/-- The height and the smaller cap are both consequences of the construction. -/
theorem projected {r : Nat} (O : Orbit T r) (D : Low T O.j) (E : Supplement C D) :
    ∃ X Y, (project C (Nat.sub_le T.cap 1)).Edge (edgeHeight (baseLength r)) X Y := by
  obtain ⟨W, w, _, rho, cap, line⟩ := proposition6 O D
  have top := Nat.lt_trans rho cap
  obtain ⟨F, a, u, room⟩ := E.transport W w.fix0 w.fix1 (below W (Nat.le_of_lt D.ur) top)
  rw [← a, ← u] at line
  obtain ⟨X, Y, edge, last⟩ := Insertion.insertion room line top
  exact ⟨X, Y, project_edge C _ edge (by unfold edgeHeight; omega)⟩

/-- From the orbit and low rows to adaptive play, conditional on the local
interpretation on usable chains. The interpretation may depend on the base. -/
theorem adaptive_of_rows {r : Nat} (O : Orbit T r) (D : Low T O.j) (E : Supplement C D)
    {R : Type} (Q : Requests R)
    (localRules : ∀ B, ∃ I : Interpretation Q (tower (height (baseLength r))) (T.cap - 1),
      Starts (project C (Nat.sub_le T.cap 1)) B I) :
    let L := tower (height (baseLength r))
    X L < T.cap - 1 ∧ Win Q (T.cap - 1) (X L) [] (X L) := by
  obtain ⟨B, Y, edge⟩ := projected C O D E
  obtain ⟨I, start⟩ := localRules B
  exact adaptive r edge I start

end Consequences.Rows
