import StoredBounds
import Z2BM4.Source.IntrinsicSevenCompiler

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicSevenCompiler (Open Hypotheses)
open Item1IntrinsicQuantified (N S read)
open Item1IntrinsicCode (Var Vars)

def ObjectBound (m : Nat) : (s : sig.SortSymbol) → fullModel.Carrier s → Prop
  | .num, x => (show Nat from x) ≤ m
  | .set, X => NameBound m X

def AssignmentBound {F} (m : Nat) (η : Env fullModel [] F) : Prop :=
  ∀ {s} (v : Variable F s), ObjectBound m s (η.freeVal v)

theorem assignment_push {F s m} {η : Env fullModel [] F} (h : AssignmentBound m η)
    (x : fullModel.Carrier s) (small : ObjectBound m s x) : AssignmentBound m (η.pushFree x) := by
  intro _ v
  cases v with
  | here => exact small
  | there v => exact h v

theorem assignment_weaken {F m M} {η : Env fullModel [] F} (h : AssignmentBound m η)
    (le : m ≤ M) : AssignmentBound M η := by
  intro s v
  cases s with
  | num => exact Nat.le_trans (h v) le
  | set => exact fun j eq => Nat.le_trans (h v j eq) le

/-- Finite root observations also apply in arbitrary formal-reference contexts. -/
def OpenView {F} {H : Hypotheses fullModel F} {a : OpenFormula sig F}
    (p : Open fullModel H a) (f : Nat → Nat) : Prop :=
  ∀ η V d cap fuel Γ refs k m, AssignmentBound m η →
    View m (f m) (@p.emit η V d cap fuel Γ refs k).1

theorem mp_view {F} {H : Hypotheses fullModel F} {A B : OpenFormula sig F}
    {x : Open fullModel H A} {p : Open fullModel H (A.imp B)} {f g}
    (h1 : OpenView x f) (h2 : OpenView p g) :
    OpenView (Item1IntrinsicSevenCompiler.mp x p) (fun m => max (f m) (g m)) := by
  intro η V d cap fuel Γ refs k m env
  cases d with
  | zero =>
    change x.bound + p.bound + Item1IntrinsicQuantified.rank A + Item1IntrinsicQuantified.rank (A.imp B) + 4 ≤ 0 at fuel
    omega
  | succ d =>
    constructor
    · intro _ _
      constructor
      · intro _ _
        exact True.intro
      · apply view_mono (Nat.le_refl m) (Nat.le_max_left (f m) (g m))
        apply h1 _ _ _ _ _ _ _ _ m env
    · apply view_mono (Nat.le_refl m) (Nat.le_max_right (f m) (g m))
      apply h2 _ _ _ _ _ _ _ _ m env

theorem generalize_view {F s} {a : OpenFormula sig (s :: F)}
    {H : Hypotheses fullModel F} {H' : Hypotheses fullModel (s::F)}
    {p : Open fullModel H' a} (same : ∀ η x, H' (η.pushFree x) = H η) {g}
    (h : OpenView p g) : OpenView (Item1IntrinsicSevenCompiler.generalize p same) g := by
  intro η V d cap fuel Γ refs k m env
  cases d with
  | zero => change p.bound + Item1IntrinsicQuantified.rank a + 5 ≤ 0 at fuel; omega
  | succ d =>
    constructor
    · intro x small
      apply h _ _ _ _ _ _ _ _ m (assignment_push env x ?_)
      cases s <;> exact small
    · exact True.intro

theorem substitute_view {F G} {a : OpenFormula sig F} {H : Hypotheses fullModel F}
    (σ : VariableSubstitution sig F [] G) {p : Open fullModel H a} {g t : Nat → Nat}
    (h : OpenView p g) (inc : ∀ m, m ≤ t m)
    (terms : ∀ m (η : Env fullModel [] G), AssignmentBound m η →
        AssignmentBound (t m) (η.pullback (Substitution.free_map σ))) :
    OpenView (Item1IntrinsicSevenCompiler.substitute σ p) (fun m => g (t m)) := by
  intro η V d cap fuel Γ refs k m env
  apply view_mono (inc m) (Nat.le_refl _)
  apply h _ _ _ _ _ _ _ _ (t m) (terms m η env)

private theorem object_weaken {s m M} {x : fullModel.Carrier s}
    (h : ObjectBound m s x) (le : m ≤ M) : ObjectBound M s x := by
  cases s with
  | num => exact Nat.le_trans h le
  | set => exact fun j eq => Nat.le_trans (h j eq) le

private theorem object_has_bound (s) (x : fullModel.Carrier s) : ∃ c, ObjectBound c s x := by
  cases s with
  | num => exact ⟨x, Nat.le_refl _⟩
  | set =>
    by_cases found : ∃ i, x = Item1IntrinsicDescriptorHeap.fullSupply.name i
    · obtain ⟨i,rfl⟩ := found
      exact ⟨i, fun j eq => Nat.le_of_eq (Item1IntrinsicDescriptorHeap.fullSupply.injective eq).symm⟩
    · exact ⟨0, fun j eq => (found ⟨j,eq⟩).elim⟩

theorem strengthen_view {F s} {A : OpenFormula sig F} {H : Hypotheses fullModel F}
    {H' : Hypotheses fullModel (s::F)} {p : Open fullModel H' (A.weakenFree s)} {g}
    (same : ∀ η x, H' (η.pushFree x) = H η) (h : OpenView p g) :
    ∃ c : Nat, OpenView (Item1IntrinsicSevenCompiler.strengthen p same) (fun m => g (max m c)) := by
  let x := Classical.choice (fullModel.nonempty s)
  obtain ⟨c, small⟩ := object_has_bound s x
  refine ⟨c, ?_⟩
  intro η V d cap fuel Γ refs k m env
  apply view_mono (Nat.le_max_left m c) (Nat.le_refl _)
  apply h _ _ _ _ _ _ _ _ (max m c)
  exact assignment_push (assignment_weaken env (Nat.le_max_left m c)) x
    (object_weaken small (Nat.le_max_right m c))

#print axioms mp_view
#print axioms generalize_view
#print axioms substitute_view
#print axioms strengthen_view

end LaverZ2.CompilerBounds
