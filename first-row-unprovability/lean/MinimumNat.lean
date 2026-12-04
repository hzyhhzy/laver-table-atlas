import Std

namespace LaverZ2.MinimumNat

private theorem hasMinimum {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ j, p j → n ≤ j := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ i, i < n ∧ p i
    · obtain ⟨i,lt,hi⟩ := earlier
      exact ih i lt hi
    · exact ⟨n,hn,fun j hj => Nat.le_of_not_gt (fun lt => earlier ⟨j,lt,hj⟩)⟩

noncomputable def least {p : Nat → Prop} (h : ∃ n, p n) : Nat := (hasMinimum h).choose

theorem least_spec {p : Nat → Prop} (h : ∃ n, p n) : p (least h) ∧ ∀ j, p j → least h ≤ j :=
  (hasMinimum h).choose_spec

end LaverZ2.MinimumNat
