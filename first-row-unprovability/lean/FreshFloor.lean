import CompilerBounds
import MinimumNat
import Z2BM4.Source.IntrinsicStoredAllocation

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (S)
open Item1IntrinsicDescriptor (Tag Code)
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicDeclarationHistory (Recipe Prefix Directory)
open Item1IntrinsicMarkerParameters (Earlier)

open LaverZ2.MinimumNat (least least_spec)

/-- The same witness controls the heap address and realizes the declared
family. The dispatcher's list of additional reserved names is empty. -/
theorem bounded_fresh {V m b : Nat} {Γ : List (Tag fullModel)} {d r D fits next}
    (h : View m b (@Code.fresh fullModel V Γ d r D fits next))
    {table : Directory fullModel} (trace : Prefix fullSupply table) :
    ∃ s : Recipe fullModel, s.family = ⟨r,D⟩ ∧ RecipeBound b s ∧
      ∀ i, max trace.limit b + 1 ≤ i → Earlier fullSupply s.assignment i := by
  obtain ⟨⟨s,eq,hs⟩,_⟩ := h
  refine ⟨s,eq,hs,?_⟩
  intro i big v j singleton
  have := hs v (j+1) singleton
  omega

/-- A local least admissible marker can also be used at every dispatch.
The actual assignment and its history alone determine this floor. -/
noncomputable def leastFloor {F} {table : Directory fullModel} (trace : Prefix fullSupply table)
    (η : Env fullModel [] F) : Nat := by
  classical
  exact least (p := fun i => trace.limit < i ∧ Earlier fullSupply η i) (by
    let W := Item1IntrinsicStoredAllocation.sourceWidth trace η []
    exact ⟨max (trace.limit+1) W, by omega,
      Item1IntrinsicStoredAllocation.sourceWidth_earlier trace η [] (Nat.le_max_right _ _)⟩)

theorem leastFloor_spec {F} {table : Directory fullModel} (t : Prefix fullSupply table)
    (η : Env fullModel [] F) : t.limit < leastFloor t η ∧ Earlier fullSupply η (leastFloor t η) := by
  classical
  unfold leastFloor
  exact (least_spec (p := fun i => t.limit < i ∧ Earlier fullSupply η i) _).1

theorem leastFloor_le {b} {table : Directory fullModel} (t : Prefix fullSupply table)
    (s : Recipe fullModel) (bound : RecipeBound b s) : leastFloor t s.assignment ≤ max t.limit b + 1 := by
  classical
  unfold leastFloor
  apply (least_spec _).2
  refine ⟨by omega,?_⟩
  intro v j eq
  have := bound v (j+1) eq
  omega

section OptimalSource

open Item1IntrinsicDescriptorHeap (Family NameSource)

private theorem sourceExists {I : Structure sig} (src : NameSource I) {F : Family I}
    (given : ∃ s : Recipe I, s.family = F) :
    ∃ n, ∃ s : Recipe I, s.family = F ∧ Earlier src s.assignment n := by
  obtain ⟨s,eq⟩ := given
  let floor := Item1IntrinsicStoredAllocation.sourceWidth (Prefix.empty (source := src)) s.assignment []
  exact ⟨floor,s,eq,Item1IntrinsicStoredAllocation.sourceWidth_earlier _ _ [] (Nat.le_refl floor)⟩

/-- A single choice function for all states: first minimize the marker
support, and only then select any witness at that least marker. -/
noncomputable def optimalSource {I : Structure sig} (src : NameSource I) {F : Family I}
    (given : ∃ s : Recipe I, s.family = F) : {s : Recipe I // s.family = F} :=
  let h := (least_spec (sourceExists src given)).1
  ⟨h.choose,h.choose_spec.1⟩

theorem optimalSource_earlier {I : Structure sig} (src : NameSource I) {F : Family I}
    (given : ∃ s : Recipe I, s.family = F) {n : Nat} (candidate : Recipe I)
    (eq : candidate.family = F) (h : Earlier src candidate.assignment n) :
    Earlier src (optimalSource src given).val.assignment n := by
  let best := least_spec (sourceExists src given)
  have le := best.2 n ⟨candidate,eq,h⟩
  intro v j same
  exact Nat.lt_of_lt_of_le (best.1.choose_spec.2 v j same) le

theorem optimalSource_bounded {F : Family fullModel} (given : ∃ s : Recipe fullModel, s.family = F)
    {b} {s : Recipe fullModel} (eq : s.family = F) (h : RecipeBound b s) :
    RecipeBound b (optimalSource fullSupply given).val := by
  have prior : Earlier fullSupply s.assignment b := by
    intro v j same
    have := h v (j+1) same
    omega
  have small := optimalSource_earlier fullSupply given s eq prior
  intro v j same
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact small v j same

end OptimalSource

#print axioms bounded_fresh
#print axioms leastFloor_le
#print axioms optimalSource_bounded

end LaverZ2.CompilerBounds
