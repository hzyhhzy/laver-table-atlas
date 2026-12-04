import RuntimeRecords

namespace LaverZ2.Runtime

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var)
open Item1IntrinsicDescriptor (Tag Code row)
open Item1IntrinsicDescriptorHeap (fullSupply Token)
open Item1IntrinsicStoredValue (Value)
open Item1IntrinsicStoredTransfers (State)
open Item1IntrinsicFueledExecution (Entry)
open Item1IntrinsicFueledDispatch (Source dispatch prepareOne)
open Item1IntrinsicStoredAllocation (sourceWidth)
open LaverZ2.CompilerBounds LaverZ2.PhysicalBounds

variable {V H : Nat}

theorem internal_records (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (entry : Entry fullSupply V H)
    {d k z f} (c : Code fullModel V entry.state.context d) (issued : entry.state.pc=⟨d,c⟩) (source : Source c)
    (infl : ∀ m, m ≤ f m) (enough : f k ≤ z) (space : entry.state.world.active+entry.state.world.active+1 ≤ z)
    (ready : From f k c) (old : Heap f k entry.state.env)
    (outSize : (dispatch wf entry.state entry.placed.chain wide entry.placed.rows c issued source).out.world.active ≤ z) :
    let out := (dispatch wf entry.state entry.placed.chain wide entry.placed.rows c issued source).out
    From f z out.pc.2 ∧ Heap f z out.env := by
  let q := entry.state
  have paid := Item1IntrinsicFueledDispatch.paid issued
  have work := chain_length entry.placed.chain
  have fuel : entry.state.fuel ≤ z := by omega
  have kz := Nat.le_trans (infl k) enough
  have prior : Heap f z q.env := heap_raise old kz
  cases c with
  | first | next => exact nomatch source
  | call cap target p xs => exact call_records wf q target p xs old (ready k (Nat.le_refl _)) (infl k) enough
  | unpack cap n m t caller => exact unpack_records wf q cap m t caller infl old kz space
  | alloc bound cap kind refs body next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : Heap f z fork.nextEnv := at_fork fork prior
    refine ⟨fun m zm => (ready m (Nat.le_trans kz zm)).2,?_⟩
    apply extend_heap
    · exact .record (by omega) (fun m zm p hp => (ready m (Nat.le_trans kz zm)).1 p hp) (fun x => held (refs.get x))
    · exact fun x => held x
  | allocBatch grade spec layout body after =>
    apply batch_records wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) layout body after old kz (by omega)
    · intro i m zm p hp
      have amount := (ready k (Nat.le_refl k)).1
      exact (ready m (Nat.le_trans kz zm)).2.1 i p (Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_trans amount (Nat.le_trans enough zm))) hp
    · exact fun m zm => (ready m (Nat.le_trans kz zm)).2.2
  | pack cap n key v next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : Heap f z fork.nextEnv := at_fork fork prior
    refine ⟨fun m zm => (ready m (Nat.le_trans kz zm)).2,?_⟩
    apply extend_heap
    · refine Live.record (Nat.zero_le _) ?_ ?_
      · intro _ _ p; exact (show Empty from p).elim
      · rintro a ⟨(_|(_|i)),hit⟩
        · cases hit; exact held key
        · cases hit; exact held v
        · exact nomatch hit
    · exact fun x => held x
  | fresh r D cap next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega)
      (sourceWidth q.history source.val.assignment [])
    let site := (fork.reserve.head (Nat.lt_of_le_of_lt cap wide)).site
    have held : Heap f z fork.nextEnv := at_fork fork prior
    change fork.world.active ≤ z at outSize
    have owner := isAncestor_lt site.reserved
    constructor
    · intro m zm
      apply (ready m (Nat.le_trans kz zm)).2
      intro j eq
      have same : site.binder+1=j := fullSupply.injective eq
      omega
    · apply extend_heap
      · refine Live.record (Nat.zero_le _) ?_ ?_
        · intro _ _ p; exact (show Empty from p).elim
        · rintro a ⟨i,hit⟩; cases i <;> contradiction
      · exact fun x => held x

private theorem vacant_token {y Y f z} (v : Value fullModel V (Token y Y)) (blank : v.caps = []) (low : v.grade ≤ z) :
    Live f z z v := by
  cases v with
  | record col addr caps kids grade body paid =>
    cases blank
    refine Live.record low ?_ ?_
    · intro _ _ p; exact (show Empty from p).elim
    · rintro a ⟨i,hit⟩; cases i <;> contradiction

theorem reply_heap {Y} {entry : Entry fullSupply V H} (frame : Item1IntrinsicFueledReply.Frame entry Y)
    {k f z} (old : Heap f k entry.state.env) (kz : k ≤ z) (active : frame.world.active ≤ z) (y : Nat) :
    Heap f z (frame.env y) := by
  have old' : Heap f z entry.state.env := heap_raise old kz
  apply extend_heap
  · apply vacant_token _ (frame.newSlot y).2.2.1
    exact Nat.le_trans (funded_grade (frame.funded y Var.newest))
      (Nat.le_trans (Nat.le_of_lt (isAncestor_lt (frame.env y Var.newest).edge)) active)
  · intro a x
    rw [frame.prior y x]
    exact old' x

#print axioms internal_records
#print axioms reply_heap

end LaverZ2.Runtime
