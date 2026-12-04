import AtlasUpper
import Z2Controlled
import Z2BM4.Converse.MatrixWellOrder

namespace LaverZ2

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open LaverLowerBounds LaverLowerBounds.FiniteTable.UniformBMS
open Item1IntrinsicSevenChallenger (FormulaR)
open CompilerBounds

/-- A finite path long enough to exceed the table bound rules out a
Hilbert derivation of the minimum sentence. OrdinaryPeriodUnprovable
applies this criterion to the search for first-row period witnesses. -/
theorem diagonal_obstruction (family : FiniteTable.BinaryFamily) (U : Unbounded family)
    (φ : FormulaR) (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ)
    (R : Nat → Nat → Prop) (u : NatPolynomial)
    (rep : ∀ y x, R y x → φ.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x))
    (guard : ∀ m y x, R y x → y ≤ m → x ≤ m →
      Arithmetic.Guard m (Item1IntrinsicQuantified.readTy φ (Item1ArithmeticRoot.Order.endpoints fullModel y x)))
    (long : LaverZ2Shared.LongPaths R u.atNat
      (fun n => iter (TableComparison.threshold family U) 92 (2^(2*n+1)))) :
    ¬ Nonempty (HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) := by
  rintro ⟨proof⟩
  have rank := CompilerComparison.certificate_of_proof Z2BM4.RowReflection.matrixWellOrder.wellFounded
    φ ar R rep guard proof u
  exact TableComparison.no_long_machine family U rank long

#print axioms diagonal_obstruction

end LaverZ2
