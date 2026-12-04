import PhysicalBounds

namespace LaverZ2.PhysicalBounds

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (N S)
open Item1IntrinsicDescriptor (Tag Code row)
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicFueledDispatch (Source prepareOne dispatch)
open Item1IntrinsicFueledExecution (Entry)
open Item1IntrinsicStoredAllocation (sourceWidth)
open Item1IntrinsicStoredTransfers (State)
open Item1IntrinsicFuelAllocation (Chain)
open LaverZ2.RouteBounds (Geometry)

variable {V H : Nat}

def copyIndex (b : Nat) := b+b+b+b+10
def newSize (b : Nat) := b + copyIndex b * (b+1) + (b+b+4)

def Size (q : State fullSupply V) (b : Nat) : Prop := q.world.active ≤ b ∧ q.history.limit ≤ b

private theorem newSize_high (b : Nat) : b+b+1 ≤ newSize b := by unfold newSize; omega

theorem final_size {w v : Item1IntrinsicGeometry.World} {b : Nat} (h : Geometry (copyIndex b) w v)
    (small : w.active ≤ b) : v.active ≤ newSize b := by
  have wbound := Nat.add_le_add small (Nat.mul_le_mul_left (copyIndex b) (Nat.succ_le_succ small))
  have use := v.inside
  have len := Nat.le_trans h.2 wbound
  exact Nat.le_trans (Nat.le_of_lt use) (Nat.le_trans len (Nat.le_add_right _ _))

def Moved (q v : State fullSupply V) (b : Nat) := Geometry (copyIndex b) q.world v.world ∧ Size v (newSize b)

def Floors (q : State fullSupply V) (b : Nat) {d} : (c : Code fullModel V q.context d) → Source c → Prop
  | .fresh .., s => sourceWidth q.history s.val.assignment [] ≤ b+1
  | @Code.allocBatch _ _ _ _ _ _ n _ _ _ _ _, _ => n ≤ b
  | .first .., s | .next .., s => nomatch s
  | .alloc .., _ | .call .., _ | .pack .., _ | .unpack .., _ => True

private theorem fork_cost {q : State fullSupply V} {b n floor d} (wf : WellFounded GeneratedStrictDescent)
    (small : Size q b) (c : Chain q.world H q.world.active (d+1)) (pos : 0 < H)
    (rows : ∀ {a}, Item1IntrinsicCode.Var q.context a → row a < H)
    (amount : n ≤ b+1) (hfloor : floor ≤ b+1) :
    Geometry (copyIndex b) q.world (Item1IntrinsicFuelAllocation.fork wf q.env q.history c pos rows n floor).world := by
  apply geo_weaken (fork_geometry wf q.env q.history c pos rows n floor)
  have old := small.2
  unfold copyIndex; omega

theorem finish_one {q : State fullSupply V} {b floor} (wf : WellFounded GeneratedStrictDescent)
    (entry : Entry fullSupply V H) (same : q = entry.state) (high : V < H)
    (paid : 0 < q.fuel) (small : Size q b) (hfloor : floor ≤ b+1) :
    Geometry (copyIndex b) q.world
      (prepareOne wf q (same ▸ entry.placed.chain) high (same ▸ entry.placed.rows) paid floor).world := by
  subst q
  apply fork_cost wf small <;> omega

private theorem retain_size {q v : State fullSupply V} {b : Nat} (small : Size q b)
    (moved : Geometry (copyIndex b) q.world v.world) (hist : v.history.limit = q.history.limit) : Moved q v b := by
  have old := small.2
  have high := newSize_high b
  exact ⟨moved,final_size moved small.1,by omega⟩

theorem dispatch_geometry (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (entry : Entry fullSupply V H)
    {d b} (c : Code fullModel V entry.state.context d) (issued : entry.state.pc=⟨d,c⟩) (s : Source c)
    (small : Size entry.state b) (floors : Floors entry.state b c s) :
    Moved entry.state (dispatch wf entry.state entry.placed.chain wide entry.placed.rows c issued s).out b := by
  let q := entry.state
  have paid := Item1IntrinsicFueledDispatch.paid issued
  have high := newSize_high b
  cases c with
  | first | next => exact nomatch s
  | call cap target p xs =>
    refine retain_size small ?_ (by rfl)
    apply geo_weaken (LaverZ2.RouteBounds.ordinary_geometry
      (Item1IntrinsicExpose.callRoute wf q.world (q.env target).edge (q.env target).value.grade))
    have gr := funded_grade (entry.placed.heap target)
    have col := isAncestor_lt (q.env target).edge
    have loc : q.world.active ≤ b := small.1
    unfold copyIndex; dsimp only [q] at *; omega
  | unpack cap n m t k =>
    rename_i Y r D
    let key := q.env m
    let tok := q.env t
    let fields := Item1IntrinsicStoredLookup.read tok key.valid.shape.2 key.valid.shape.1
    have reg : isAncestor q.world.matrix.val.raw (r+2) key.col tok.col = true := by
      change isAncestor _ _ key.value.col tok.col = true
      rw [← fields.keyAt]; exact fields.key.edge
    let z := Item1IntrinsicUnpackGeometry.fromEdge wf q.world key.edge reg (isAncestor_lt tok.edge) 0
    have geom : Geometry (copyIndex b) q.world z.world := geo_weaken
      (Item1IntrinsicUnpackGeometry.fromEdge_geometry wf q.world key.edge reg (isAncestor_lt tok.edge) 0)
      (by unfold copyIndex; omega)
    refine ⟨geom,final_size geom small.1,?_⟩
    change z.expansion.lastIndex + z.expansion.blockLength ≤ newSize b
    unfold ExpansionContext.blockLength
    rw [z.atUse]
    have loc : q.world.active ≤ b := small.1
    omega
  | alloc bound cap kind refs body next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    refine retain_size small ?_ (by rfl)
    exact geo_tail (finish_one wf entry rfl wide _ small (by omega))
      (install_tail (fork.reserve.head (Nat.lt_of_le_of_lt cap wide)).site q.nextAddress)
  | pack cap n m v next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    refine retain_size small ?_ (by rfl)
    exact geo_tail (finish_one wf entry rfl wide _ small (by omega))
      (install_tail (fork.reserve.head (by change 0 < H; omega)).site q.nextAddress)
  | fresh r D cap next =>
    let fork := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) (sourceWidth q.history s.val.assignment [])
    let site := (fork.reserve.head (Nat.lt_of_le_of_lt cap wide)).site
    have geom := geo_tail (finish_one wf entry rfl wide _ small floors) (install_tail site q.nextAddress)
    have active := final_size geom small.1
    refine ⟨geom,active,?_⟩
    change max q.history.limit (site.binder+1) ≤ newSize b
    have owner := isAncestor_lt site.reserved
    change fork.world.active ≤ newSize b at active
    have old : q.history.limit ≤ b := small.2
    omega
  | allocBatch grade spec layout body after =>
    rename_i g n
    let chain := entry.placed.chain.take (show g+1 ≤ entry.state.fuel by omega)
    let fork := Item1IntrinsicFuelAllocation.fork wf q.env q.history chain (Nat.zero_lt_of_lt wide) entry.placed.rows n 0
    let run := (Item1IntrinsicSevenBatch.toBatch wide layout body).execute fork.nextEnv fork.reserve q.nextAddress
    refine retain_size small ?_ (by rfl)
    exact geo_tail (fork_cost wf small chain (Nat.zero_lt_of_lt wide) entry.placed.rows
      (Nat.le_trans floors (Nat.le_succ _)) (Nat.zero_le _)) (batch_tail run.trace)

#print axioms dispatch_geometry

end LaverZ2.PhysicalBounds
