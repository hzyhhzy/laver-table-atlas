import ArithmeticBounds
import Z2BM4.Source.IntrinsicSevenChallenger

namespace LaverZ2.CompilerBounds.Challenger

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var)
open Item1IntrinsicQuantified (N rank kont bot)
open Item1IntrinsicSevenChallenger (Comparison FormulaR P B token minimal edge)

variable {R : Nat → Nat → Prop} {φ : FormulaR}

def ComparisonsBounded (comp : Comparison φ R) : Prop :=
  ∀ (m y x : Nat) (legal : R y x), y ≤ m → x ≤ m → ∀ {Γ V d} cap room
    (k : Var Γ (B (kont (edge φ y x)))),
    View m m (@comp.emit y x legal Γ V d cap room k).1

theorem arithmetic_comparison {arith : Item1IntrinsicArithmeticLeaves.Arithmetic φ}
    {rep : ∀ y x, R y x → φ.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x)}
    (bounded : ∀ m y x, R y x → y ≤ m → x ≤ m →
      Arithmetic.Guard m (Item1IntrinsicQuantified.readTy φ (Item1ArithmeticRoot.Order.endpoints fullModel y x))) :
    ComparisonsBounded (Item1IntrinsicSevenChallenger.comparisonOfArithmetic arith rep) := by
  intro m y x legal hy hx Γ V d cap room k
  exact Arithmetic.positive_guard φ arith _ _ cap room k m (bounded m y x legal hy hx)

private theorem nameZero (m : Nat) : NameBound m P := by
  intro j eq
  have same : 0=j := Item1IntrinsicDescriptorHeap.fullSupply.injective eq
  omega

private abbrev comparisonBranch := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.comparisonBranch"
private abbrev caseBody := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.caseBody"
private abbrev pairBody := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.pairBody"
private abbrev witnessBody := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.witnessBody"
private abbrev openMinimum := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.openMinimum"
private abbrev provideWitness := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.provideWitness"
private abbrev consumer := pinnedBody "Z2BM4.Source.IntrinsicSevenChallenger" / "Item1IntrinsicSevenChallenger.consumer"

private theorem branch_view (comp : Comparison φ R) (ok : ComparisonsBounded comp)
    {m x y V} (wide : comp.bound + rank φ + 64 ≤ V) (hx : x ≤ m) (hy : y ≤ m)
    (edgeProof : R y x) {Γ} (py : Var Γ (B (token P y))) (k : Var Γ (B (minimal φ P x)))
    (stop : Var Γ (B (kont bot))) :
    View m m (comparisonBranch comp wide x y edgeProof py k stop).1 := by
  refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => True.intro,True.intro⟩,hy⟩,?_⟩
  apply ok m y x edgeProof hy hx

private theorem case_view (comp : Comparison φ R) (ok : ComparisonsBounded comp) {m x V}
    (wide : comp.bound + rank φ + 64 ≤ V) (hx : x ≤ m) : View m m (caseBody comp wide x).1 :=
  ⟨fun _ _ => ⟨nameZero m,hx,fun y legal hy => branch_view comp ok wide hx hy legal _ _ _⟩,True.intro⟩

private theorem witness_view (comp : Comparison φ R) (ok : ComparisonsBounded comp) {m x V}
    (wide : comp.bound + rank φ + 64 ≤ V) (hx : x ≤ m) : View m m (witnessBody comp wide x).1 :=
  ⟨fun _ _ => ⟨fun _ _ => case_view comp ok wide hx,True.intro⟩,True.intro⟩

private theorem open_view (comp : Comparison φ R) (ok : ComparisonsBounded comp) {m V}
    (wide : comp.bound + rank φ + 64 ≤ V) : View m m (openMinimum comp wide).1 :=
  ⟨fun _ _ => True.intro,⟨fun _ hx => witness_view comp ok wide hx,True.intro⟩⟩

private theorem provide_view (comp : Comparison φ R) (ok : ComparisonsBounded comp) {m V}
    (wide : comp.bound + rank φ + 64 ≤ V) : View m m (provideWitness comp wide).1 :=
  ⟨nameZero m,fun _ hx => ⟨fun _ _ => ⟨fun _ _ => True.intro,hx⟩,
    ⟨fun _ _ => open_view comp ok wide,True.intro⟩⟩⟩

theorem link_view (comp : Comparison φ R) (ok : ComparisonsBounded comp)
    (p : Item1IntrinsicSevenCompiler.Producer fullModel (Item1IntrinsicSevenChallenger.sentence φ))
    {f : Nat → Nat} (infl : ∀ m, m ≤ f m)
    (producer : ∀ V d cap room Γ k m, View m (f m) (@p.emit Env.empty V d cap room Γ k).1) (m : Nat) :
    View m (f m) (Item1IntrinsicSevenChallenger.link comp p).1 := by
  constructor
  · intro _ _
    apply view_mono (Nat.le_refl m) (infl m)
    exact ⟨fun _ _ => provide_view comp ok _,nameZero m⟩
  · apply producer

#print axioms arithmetic_comparison
#print axioms link_view

end LaverZ2.CompilerBounds.Challenger
