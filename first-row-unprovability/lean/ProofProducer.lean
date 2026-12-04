import ComprehensionBounds
import InductionBounds
import LogicalBounds
import Z2BM4.Source.PeirceSetEquality

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var)
open Item1IntrinsicDescriptor (Tag)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicSevenCompiler (Producer Leaves)
open Item1IntrinsicArithmeticLeaves (Arithmetic peano)
open Item1PeirceSetEquality (allowedTheory)

private theorem arithmetic_tame {F} {s : Sentence sig} (ax : Z2 s) (ok : Arithmetic s)
    (guard : ∀ b, LaverZ2.CompilerBounds.Arithmetic.Guard b
      (Item1IntrinsicQuantified.readTy s (Env.empty (M := fullModel)))) (locals : List (Tag fullModel)) :
    ∃ p : Producer fullModel (Formula.fromSentence (free := F) s), Tame (p.openIn (fun _ => locals)) :=
  ⟨Item1IntrinsicSevenLeaves.arithmetic ax ok,.input,Arithmetic.arithmetic_axiom_view ax ok guard _⟩

private theorem theory_leaf {F} {s : Sentence sig} (ax : Z2 s) (allowed : allowedTheory s)
    (locals : List (Tag fullModel)) :
    ∃ p : Producer fullModel (Formula.fromSentence (free := F) s), Tame (p.openIn (fun _ => locals)) := by
  cases ax with
  | nonzero => exact arithmetic_tame .nonzero peano.1 (fun b => (Arithmetic.peano_guards b).1) locals
  | injective => exact arithmetic_tame .injective peano.2.1 (fun b => (Arithmetic.peano_guards b).2.1) locals
  | predecessor => exact arithmetic_tame .predecessor peano.2.2.1 (fun b => (Arithmetic.peano_guards b).2.2.1) locals
  | addZero => exact arithmetic_tame .addZero peano.2.2.2.1 (fun b => (Arithmetic.peano_guards b).2.2.2.1) locals
  | addSucc => exact arithmetic_tame .addSucc peano.2.2.2.2.1 (fun b => (Arithmetic.peano_guards b).2.2.2.2.1) locals
  | mulZero => exact arithmetic_tame .mulZero peano.2.2.2.2.2.1 (fun b => (Arithmetic.peano_guards b).2.2.2.2.2.1) locals
  | mulSucc => exact arithmetic_tame .mulSucc peano.2.2.2.2.2.2 (fun b => (Arithmetic.peano_guards b).2.2.2.2.2.2) locals
  | extensionality => exact (allowed rfl).elim
  | induction =>
    let p : Producer fullModel (Formula.fromSentence (free := F) Item1PeirceQuantifiedInduction.sentence) :=
      ⟨20,fun η _ _ wide room {_} k => Item1IntrinsicSevenInduction.source η wide room k⟩
    refine ⟨p,.input,?_⟩
    intro η V d cap room Γ refs k m env
    exact induction_view cap room (Nat.le_refl m) _
  | comprehension φ =>
    refine ⟨Item1IntrinsicSevenCompiler.comprehension φ,.input,?_⟩
    intro η V d cap room Γ refs k m env
    exact axiom_comprehension_view φ η V d cap room Γ k m m (Nat.le_refl _) (fun v => env v)

private theorem actual_leaves (locals : List (Tag fullModel)) {F a} (D : HilbertDerivation Z2 F a)
    (safe : Item1SetTransportTranslation.Safe allowedTheory D) :
    ∃ p : Leaves fullModel locals D, TameLeaves locals D p := by
  induction D with
  | logical_axiom ax =>
    obtain ⟨p,h⟩ := Logical.logical_tame ax (fun _ => locals)
    exact ⟨p.openIn _,h⟩
  | theory_axiom ax =>
    obtain ⟨p,h⟩ := theory_leaf ax safe (F := _) locals
    exact ⟨p.openIn _,h⟩
  | modus_ponens x f hx hf =>
    obtain ⟨a,ha⟩ := hx safe.1
    obtain ⟨b,hb⟩ := hf safe.2
    exact ⟨⟨a,b⟩,ha,hb⟩
  | forall_generalization _ ih | free_substitution _ _ ih | free_strengthening _ ih => exact ih safe

/-- Each finite Z₂ proof of an arithmetically presented minimum principle
has a fixed finite-budget, source-authorized producer. All its observations
at horizon m have output at most one polynomial in m. The polynomial and
the chosen producer are independent of all subsequent inputs. -/
theorem minimum_producer (φ : OpenFormula sig [N,N]) (arith : Arithmetic φ)
    (D : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) :
    ∃ (p : Producer fullModel (Item1MinimumConsumer.sentence φ)) (poly : NatPolynomial),
      ∀ V d cap room Γ k m,
        View m (poly.atNat m) (@p.emit Env.empty V d cap room Γ k).1 := by
  obtain ⟨normalized,safe⟩ := Item1PeirceSetEquality.prepareRestricted φ arith D
  obtain ⟨leaves,small⟩ := actual_leaves [] normalized safe
  obtain ⟨poly,view⟩ := compile_tame [] normalized leaves small
  refine ⟨(Item1IntrinsicSevenCompiler.compile [] normalized leaves).closed,poly,?_⟩
  intro V d cap room Γ k m
  exact view Env.empty V d cap room Γ .nil k m (fun {_} v => nomatch v)

#print axioms minimum_producer

end LaverZ2.CompilerBounds
