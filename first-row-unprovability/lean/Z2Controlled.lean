import TraceSimulation
import ProofProducer
import ChallengerBounds
import PolyClock

namespace LaverZ2.CompilerComparison

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicQuantified (N)
open Item1IntrinsicSevenChallenger (P FormulaR cap link comparisonOfArithmetic externalP)
open Item1IntrinsicLinkedExecution (start)
open Item1IntrinsicReceiptHistory (EnvSeen)
open LaverZ2.CompilerBounds LaverZ2.CompilerBounds.Challenger
open LaverZ2.Runtime LaverZ2.PhysicalBounds

private theorem linked_seed {R : Nat → Nat → Prop} {V d}
    (code : Item1IntrinsicSevenChallenger.Out R V [] d) :
    (start fullSupply V d code.val code.property).state.world.matrix.val.raw =
      LaverZ2Shared.programSeed V d :=
  LaverZ2.Fidelity.expand_eq (seed (((V+1)+1)+1)) (d+1)

private theorem empty_history {R : Nat → Nat → Prop} {V d}
    (code : Item1IntrinsicSevenChallenger.Out R V [] d) :
    EnvSeen P [] (start fullSupply V d code.val code.property).state.env :=
  fun ⟨i,h⟩ => by cases i <;> contradiction

private theorem start_profile {R : Nat → Nat → Prop} {V d}
    (code : Item1IntrinsicSevenChallenger.Out R V [] d) {f : Nat → Nat} {n}
    (hd : d ≤ n) (small : ∀ m, View m (f m) code.val) :
    Profile f n (start fullSupply V d code.val code.property).state :=
  ⟨⟨hd,(show 0≤n from Nat.zero_le _)⟩,(fun m _ => small m),
    fun ⟨i,h⟩ => by cases i <;> contradiction⟩

private def costPoly (f u : NatPolynomial) : NatPolynomial :=
  let succ : NatPolynomial := .add .input (.lit 1)
  let K : NatPolynomial := .add (.add (.add (.add f f) f) f) (.lit 10)
  let size : NatPolynomial := .add (.add f (.mul K (.add f (.lit 1)))) (.add (.add f f) (.lit 4))
  .add K (.add (.add succ size) (u.plug succ))

private theorem costEval (f u : NatPolynomial) (k : Nat) : (costPoly f u).atNat k =
    copyIndex (f.atNat k) + bump f.atNat u.atNat k := by
  simp only [costPoly,NatPolynomial.atNat,NatPolynomial.plug_eval,bump,copyIndex,newSize]

/-- For a genuine finite Z₂ proof the seed is chosen before the polynomial
bounding the source's labels, the initial horizon, or the source trajectory. -/
theorem proof_supplies_seed (wf : WellFounded GeneratedStrictDescent) (φ : FormulaR)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ) (R : Nat → Nat → Prop)
    (rep : ∀ y x, R y x → φ.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x))
    (guard : ∀ m y x, R y x → y ≤ m → x ≤ m →
      Arithmetic.Guard m (Item1IntrinsicQuantified.readTy φ (Item1ArithmeticRoot.Order.endpoints fullModel y x)))
    (D : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) :
    ∃ V d : Nat, ∀ u : NatPolynomial, ∃ N₀ : Nat, ∀ n, N₀ ≤ n →
      ∀ (a : Nat → Nat) (L : Nat), (∀ i, i<L → a i ≤ u.atNat (n+i)) →
      (∀ i, i+1<L → R (a (i+1)) (a i)) →
      ∃ b y, LaverZ2Shared.Walk (LaverZ2Shared.programSeed V d,n) (b,y) L := by
  obtain ⟨producer,poly,ready⟩ := minimum_producer φ ar D
  let cmp := comparisonOfArithmetic ar rep
  let V := cap cmp producer
  let d := V+1
  let code := link cmp producer
  let q := start fullSupply V d code.val code.property
  let f : NatPolynomial := .add (.add .input poly) (.lit 1)
  have infl : ∀ k, k ≤ f.atNat k := by intro k; change k ≤ k+poly.atNat k+1; omega
  have codeView (m : Nat) : View m (f.atNat m) code.val := by
    apply link_view cmp (arithmetic_comparison guard) producer infl
    intro W g cap room Γ kont i
    apply view_mono (Nat.le_refl i) _ (ready W g cap room Γ kont i)
    change poly.atNat i ≤ i+poly.atNat i+1
    omega
  have initRaw : q.state.world.matrix.val.raw = LaverZ2Shared.programSeed V d := linked_seed code
  have empty : EnvSeen P [] q.state.env := empty_history code
  refine ⟨V,d,?_⟩
  intro u
  obtain ⟨C,exp⟩ := (costPoly f u).eventually_exp
  refine ⟨C+d+4,?_⟩
  intro n hn a L labels adj
  have state : Profile f.atNat n q.state := start_profile code (show d≤n by omega) codeView
  have rate (k : Nat) (nk : n ≤ k) : copyIndex (f.atNat k)+bump f.atNat u.atNat k ≤ 2^k := by
    rw [← costEval]
    exact exp _ (by omega)
  obtain ⟨b,y,path⟩ := simulate_prefix wf (Nat.lt_succ_self V) externalP q empty f.atNat u.atNat
    infl (fun h => u.monotone h) n (by omega) state rate a L labels adj
  exact ⟨b,y,initRaw ▸ path⟩

#print axioms proof_supplies_seed

theorem certificate_of_proof (wf : WellFounded GeneratedStrictDescent) (φ : FormulaR)
    (ar : Item1IntrinsicArithmeticLeaves.Arithmetic φ) (R : Nat → Nat → Prop)
    (rep : ∀ y x, R y x → φ.satisfies (Item1ArithmeticRoot.Order.endpoints fullModel y x))
    (guard : ∀ m y x, R y x → y ≤ m → x ≤ m →
      Arithmetic.Guard m (Item1IntrinsicQuantified.readTy φ (Item1ArithmeticRoot.Order.endpoints fullModel y x)))
    (D : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) (u : NatPolynomial) :
    LaverZ2Shared.Certified R u.atNat := by
  obtain ⟨V,d,rest⟩ := proof_supplies_seed wf φ ar R rep guard D
  obtain ⟨C,h⟩ := rest u
  exact ⟨V,d,C,h⟩

#print axioms certificate_of_proof

end LaverZ2.CompilerComparison
