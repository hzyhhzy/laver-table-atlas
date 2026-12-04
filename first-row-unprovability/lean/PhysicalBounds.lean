import Z2BM4.Source.IntrinsicSourceRanking
import FreshFloor
import RouteBounds

/- The two quantitative geometry-choice lemmas are supplied by the
controlled build. All the surrounding evaluator types are upstream. -/
namespace LaverZ2.PhysicalBounds

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicGeometry (World)
open Item1IntrinsicFuelAllocation (Chain Fork fork)
open Item1IntrinsicCode (Var)
open Item1IntrinsicDescriptor (Tag row)
open Item1IntrinsicDescriptorHeap (NameSource fullSupply)
open Item1IntrinsicStoredValue (Env Value)
open Item1IntrinsicDeclarationHistory (Directory Prefix Recipe)
open Item1IntrinsicStoredTransfers (State)
open LaverZ2.RouteBounds (Geometry RawPath)
open LaverZ2.CompilerBounds (NameBound RecipeBound optimalSource)

theorem chain_length {w : World} {H tip d} (c : Chain w H tip d) : d ≤ tip := by
  have rank (j : Nat) (jlt : j < d) : j ≤ c.mark ⟨j,jlt⟩ := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      let prev : Fin d := ⟨j,by omega⟩
      have edge := isAncestor_lt (c.ordered prev ⟨j+1,jlt⟩ (Nat.lt_succ_self j))
      exact Nat.lt_of_le_of_lt (ih prev.isLt) edge
  cases d with
  | zero => exact Nat.zero_le _
  | succ d =>
    exact Nat.lt_of_le_of_lt (rank d (Nat.lt_succ_self _)) (isAncestor_lt (c.endEdge (Fin.last d)))

theorem funded_grade {I : Structure sig} {w : World} {H V t} {v : Value I V t}
    (funded : Item1IntrinsicStoredFuel.Funded w H v) : v.grade ≤ v.col :=
  chain_length funded.chain

theorem fork_geometry {I : Structure sig} {src : NameSource I} {table : Directory I} {V : Nat}
    {w : World} {Γ : List (Tag I)} {H d : Nat} (wf : WellFounded GeneratedStrictDescent)
    (env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ) (trace : Prefix src table)
    (c : Chain w H w.active (d+1)) (pos : 0 < H) (low : ∀ {t}, Var Γ t → row t < H) (n floor : Nat) :
    Geometry (n + (max trace.limit floor + n) + 2) w (fork wf env trace c pos low n floor).world :=
  Item1IntrinsicCallReserve.fromEdge_geometry wf w (c.endEdge (Fin.last d)) n (max trace.limit floor+n)

theorem install_path {w : World} {r} (site : Item1IntrinsicAllocation.Site w r) (addr : Nat) :
    RawPath 0 w.matrix.val (site.install addr).matrix.val := by
  exact .one _ 0 (by intro eq; have := w.inside; simp [eq] at this) (Nat.le_refl _)

private theorem listed_parameter {b : Nat} (F : SortContext sig)
    (val : Variable F Item1IntrinsicQuantified.S → fullModel.Carrier Item1IntrinsicQuantified.S)
    (small : ∀ v, NameBound b (val v)) : ∀ X ∈ Item1IntrinsicMarkerParameters.parameterNames F val, NameBound b X := by
  induction F with
  | nil => simp [Item1IntrinsicMarkerParameters.parameterNames]
  | cons s F ih =>
    cases s with
    | num => exact ih _ (fun v => small (.there v))
    | set =>
      intro X member
      rcases List.mem_cons.mp member with rfl | h
      · exact small .here
      · exact ih _ (fun v => small (.there v)) _ h

theorem chosen_width {F : Item1IntrinsicDescriptorHeap.Family fullModel} {b}
    (given : ∃ s : Recipe fullModel, s.family = F) {s : Recipe fullModel} (eq : s.family = F)
    (small : RecipeBound b s) {table : Directory fullModel} (trace : Prefix fullSupply table) :
    Item1IntrinsicStoredAllocation.sourceWidth trace (optimalSource fullSupply given).val.assignment [] ≤
      max trace.limit b + 1 := by
  have bound := LaverZ2.CompilerBounds.optimalSource_bounded given eq small
  apply Item1IntrinsicStoredAllocation.sourceWidth_le
  intro X mem j h
  simp only [List.append_nil] at mem
  exact listed_parameter _ _ bound X mem (j+1) h

#print axioms fork_geometry
#print axioms chosen_width

def ZeroTail (w v : World) : Prop :=
  (w.matrix.val = v.matrix.val ∨ RawPath 0 w.matrix.val v.matrix.val) ∧
  v.matrix.val.raw.length ≤ w.matrix.val.raw.length

theorem install_tail {w : World} {r} (s : Item1IntrinsicAllocation.Site w r) (a : Nat) :
    ZeroTail w (s.install a) := by
  refine ⟨Or.inr (install_path s a),?_⟩
  change (zeroIterate 1 w.matrix.val).raw.length ≤ w.matrix.val.raw.length
  rw [length_zeroIterate]; omega

theorem tail_join {w v z : World} (h : ZeroTail w v) (u : ZeroTail v z) : ZeroTail w z := by
  refine ⟨?_,Nat.le_trans u.2 h.2⟩
  rcases h.1 with eq | left
  · exact eq ▸ u.1
  rcases u.1 with eq | right
  · exact Or.inr (eq ▸ left)
  · exact Or.inr (.thenDo left right)

theorem batch_tail {I : Structure sig} {V H d n : Nat} {Γ Δ : List (Tag I)} {w v : World}
    {src : NameSource I} {table : Directory I}
    {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}
    {exitEnv : Item1IntrinsicStoredValue.Env (V := V) src table v v.active Δ}
    {b : Item1IntrinsicFuelAllocation.Batch I V H d Γ Δ n} {addr : Nat}
    (run : Item1IntrinsicFuelAllocation.BatchRun H d b (@env) addr (@exitEnv)) : ZeroTail w v := by
  induction run with
  | done => exact ⟨.inl rfl,Nat.le_refl _⟩
  | @alloc _ _ _ _ _ _ _ _ _ low _ _ _ _ bank addr _ _ _ ih =>
    exact tail_join (install_tail (bank.head low).site addr) ih

theorem geo_tail {K} {w v z : World} (p : Geometry K w v) (t : ZeroTail v z) : Geometry K w z := by
  refine ⟨?_,Nat.le_trans t.2 p.2⟩
  rcases t.1 with eq | positive
  · exact eq ▸ p.1
  · exact .thenDo p.1 (positive.weaken (Nat.zero_le _))

theorem geo_weaken {K L} {w v : World} (p : Geometry K w v) (le : K ≤ L) : Geometry L w v :=
  ⟨p.1.weaken le,Nat.le_trans p.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩

#print axioms batch_tail

end LaverZ2.PhysicalBounds
