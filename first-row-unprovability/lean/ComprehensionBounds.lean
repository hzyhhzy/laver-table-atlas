import CompilerBounds
import Z2BM4.Source.IntrinsicStoredSource

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (N S kont read rank)
open Item1IntrinsicCode (Var)
open Item1IntrinsicComprehensionLeaf (B)

/-- The bound also applies to impredicative comprehension instances. Only
the original free set names are needed in the chosen recipe. -/
theorem comprehension_view {F} (φ : OpenFormula sig (N :: F)) (η : Env fullModel [] F)
    {V d Γ m b} (wide : rank φ + 20 ≤ V) (fuel : 20 ≤ d) (le : m ≤ b)
    (params : ∀ v : Variable F S, NameBound b (η.freeVal v))
    (k : Var Γ (B (kont (read (Item1Comprehension.comprehension language.toMembership φ) η)))) :
    View m b (Item1IntrinsicComprehensionLeaf.source φ η wide fuel k) := by
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero => omega
      | succ d =>
        refine ⟨⟨⟨F, φ, η⟩, rfl, params⟩, ?_⟩
        intro Y hy
        have hyb : NameBound b Y := fun j hj => Nat.le_trans (hy j hj) le
        constructor
        · intro n hn
          have hnb : (show Nat from n) ≤ b := Nat.le_trans hn le
          repeat' first | assumption | exact True.intro | apply And.intro | (intro p hp)
        · repeat' first | assumption | exact True.intro | apply And.intro | (intro p hp)

#print axioms comprehension_view

open Item1IntrinsicComprehensionLeaf (Emitter)

def EmitterView {F} {a : OpenFormula sig F} (p : Emitter a) : Prop :=
  ∀ (η : Env fullModel [] F) (V d) (cap : p.bound ≤ V) (fuel : p.bound ≤ d)
    (Γ) (k : Var Γ (B (kont (read a η)))) (m b : Nat), m ≤ b →
      (∀ v : Variable F S, NameBound b (η.freeVal v)) →
      View m b (p.emit fullModel η V d cap fuel k)

private theorem generalized_view {F s} {a : OpenFormula sig (s :: F)} (p : Emitter a)
    (h : EmitterView p) : EmitterView (Item1IntrinsicComprehensionLeaf.generalize p) := by
  intro η V d cap fuel Γ k m b le prior
  cases d with
  | zero => change p.bound + rank a + 5 ≤ 0 at fuel; omega
  | succ d =>
    constructor
    · intro x input
      apply h _ _ _ _ _ _ _ m b le
      intro v
      cases v with
      | here => exact fun j same => Nat.le_trans (input j same) le
      | there v => exact prior v
    · exact True.intro

private theorem close_view : {F : SortContext sig} → (a : OpenFormula sig F) → (p : Emitter a) →
    EmitterView p → EmitterView (Item1IntrinsicComprehensionLeaf.close a p)
  | [], _, _, h => h
  | s :: _, a, p, h => close_view (a.forallFreeTop s) _ (generalized_view p h)

theorem closed_comprehension_view {F} (φ : OpenFormula sig (N :: F)) :
    EmitterView (Item1IntrinsicComprehensionLeaf.closed φ) := by
  apply close_view
  intro η V d cap fuel Γ k m b le prior
  change rank φ + 20 ≤ d at fuel
  exact comprehension_view φ η cap (by omega) le prior k

/-- The actual axiom emitter in any ambient Hilbert context, after closing
every free parameter, including all set parameters. -/
theorem axiom_comprehension_view {F G} (φ : OpenFormula sig (N :: F)) :
    EmitterView (Item1IntrinsicComprehensionLeaf.closedSource (G := G) φ) := by
  intro η V d cap fuel Γ k m b le prior
  apply closed_comprehension_view φ _ V d cap fuel _ _ m b le
  intro v
  cases v

#print axioms axiom_comprehension_view

end LaverZ2.CompilerBounds
