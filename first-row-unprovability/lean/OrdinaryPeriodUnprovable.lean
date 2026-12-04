import PeriodCertificate
import DiagonalObstruction

namespace LaverZ2
open Search TableSyntax PeriodCertificate LaverLowerBounds
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (pair)
open FiniteTable.UniformBMS (Unbounded)

private theorem iter_first (w : Nat → Nat) (r x : Nat) :
    iter w r (w x) = iter w (r+1) x := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg w ih

private theorem iterate_bound (family : FiniteTable.BinaryFamily) (U : Unbounded family)
    (C : Pred) (correct : ∀ {k cap : Nat}, Cert (M := fullModel) C (k+1) cap → Cert (M := fullModel) test k cap)
    (r : Nat) {a x J : Nat} (xa : x<a) (xJ : x≤J) (h : Cut (M := fullModel) C r a J) :
    iter (TableComparison.threshold family U) r x ≤ J := by
  induction r generalizing a x with
  | zero => exact xJ
  | succ r ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    obtain ⟨c,cJ,ok,tail⟩ := h
    have wc := Nat.lt_of_le_of_lt (TableComparison.threshold_mono family U (show x≤a by omega))
      (thresholds U (correct ok)).2
    rw [←iter_first]
    exact ih wc (Nat.le_trans (Nat.le_of_lt wc) ((standard_le ..).mp cJ)) tail

private theorem cutoff_bound (family : FiniteTable.BinaryFamily) (U : Unbounded family)
    (C : Pred) (correct : ∀ {k cap : Nat}, Cert (M := fullModel) C (k+1) cap → Cert (M := fullModel) test k cap)
    {k J : Nat} (h : Cut (M := fullModel) C 93 (k+2) J) :
    iter (TableComparison.threshold family U) 92 (2^k) ≤ J := by
  obtain ⟨c,cJ,ok,tail⟩ := h
  have hc := (thresholds U (correct ok)).1
  have lt := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self k)) hc
  exact iterate_bound family U C correct 92 lt (Nat.le_trans (Nat.le_of_lt lt) ((standard_le ..).mp cJ)) tail

private def labelBound : CompilerBounds.NatPolynomial :=
  let v : CompilerBounds.NatPolynomial := .add (.mul (.lit 2) .input) (.lit 3)
  .add (.mul v v) v

private theorem long (family : FiniteTable.BinaryFamily) (U : Unbounded family) :
    ∀ C : Pred, (∀ {k cap : Nat}, Cert (M := fullModel) C (k+1) cap → Cert (M := fullModel) test k cap) →
    LaverZ2Shared.LongPaths (Edge (M := fullModel) C 93) labelBound.atNat
      (fun n => iter (TableComparison.threshold family U) 92 (2^(2*n+1))) := by
  intro C correct n
  let k := 2*n+1
  let D := iter (TableComparison.threshold family U) 92 (2^k)
  let a (i : Nat) : Nat := pair (M := fullModel) (k+2) i
  refine ⟨a,D,Nat.le_refl _,?_,?_⟩
  · intro i _
    change (k+2+i)*(k+2+i)+(k+2) ≤ (2*(n+i)+3)*(2*(n+i)+3)+(2*(n+i)+3)
    have le : k+2+i ≤ 2*(n+i)+3 := by dsimp [k]; omega
    exact Nat.add_le_add (Nat.mul_le_mul le le) (by omega)
  · intro i hi
    have low : k+2+i+1 ≤ (k+2+(i+1))*(k+2+(i+1)) := by
      simpa only [Nat.mul_one,Nat.add_assoc] using
        Nat.mul_le_mul_left (k+2+(i+1)) (show 1≤k+2+(i+1) by omega)
    have ky : k+2≤a (i+1) := by change k+2≤(k+2+(i+1))*(k+2+(i+1))+(k+2); omega
    have iy : i≤a (i+1) := by change i≤(k+2+(i+1))*(k+2+(i+1))+(k+2); omega
    refine ⟨k+2,(standard_le ..).mpr ky,i,(standard_le ..).mpr iy,rfl,rfl,?_⟩
    intro cut
    have far : D ≤ i := cutoff_bound family U C correct cut
    omega

private theorem obstruction (C : Pred)
    (correct : ∀ {k cap : Nat}, Cert (M := fullModel) C (k+1) cap → Cert (M := fullModel) test k cap) :
    ¬ Nonempty (HilbertDerivation Z2 [] (universal C)) := by
  rintro ⟨proof⟩
  have all := (universal_read C fullModel).mp (proof.sound fullModel_models Env.empty)
  have standard := (universal_read test fullModel).mpr (fun k => (all (k+1)).imp (fun _ h => correct h))
  let family := familyOfTrue standard
  let U := (TableComparison.periods_iff family).mp ((standard_iff family).mp standard)
  exact diagonal_obstruction family U (edgeFormula C 93) (edge_arithmetic ..)
    (Edge (M := fullModel) C 93) labelBound
    (fun y x h => (edge_read (M := fullModel) C 93 y x).mpr h)
    (fun m y x _ hy _ => edge_guard C 93 m y x hy)
    (long family U C correct) ⟨minimumProof C 93 proof⟩

theorem Z2_not_prove_first_row_nonzero_columns :
    ¬ Nonempty (HilbertDerivation Z2 [] ordinaryUnbounded) :=
  obstruction test (fun h => lower_threshold (weaken_period (entry_to_period h)))

/-- Full second-order arithmetic, presented as the recursive two-sorted
Hilbert theory with full comprehension, has no proof that the ordinary
binary Laver tables have unbounded first-row periods. The source sentence
quantifies the first positive zero and checks all earlier positive columns. -/
theorem Z2_not_prove_first_row_periods_unbounded :
    ¬ Nonempty (HilbertDerivation Z2 [] periodsUnbounded) :=
  obstruction periodAtLeastTest lower_threshold

theorem Z2_not_prove_first_row_periods_strictly_unbounded :
    ¬ Nonempty (HilbertDerivation Z2 [] periodsStrictlyUnbounded) :=
  obstruction periodTest (fun h => lower_threshold (weaken_period h))

#print axioms Z2_not_prove_first_row_periods_unbounded
#print axioms Z2_not_prove_first_row_nonzero_columns
#print axioms Z2_not_prove_first_row_periods_strictly_unbounded
#print axioms PeriodCertificate.literal_standard_iff
end LaverZ2
