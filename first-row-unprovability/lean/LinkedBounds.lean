import DispatchRecords
import DispatchGeometry

namespace LaverZ2.Runtime

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicDescriptor (Code Tag)
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicQuantified (S)
open Item1IntrinsicStoredTransfers (State)
open Item1IntrinsicFueledExecution (Entry)
open Item1IntrinsicFueledDispatch (Source dispatch prepareOne)
open Item1IntrinsicLinkedExecution (Linked Answer execute fetch)
open Item1IntrinsicSourceTree (Permits SourcedWith)
open Item1IntrinsicTokenOrigin (External)
open LaverZ2.CompilerBounds LaverZ2.PhysicalBounds
open LaverZ2.RouteBounds (Geometry RawPath)

variable {V H : Nat} {P : fullModel.Carrier S} {R : Nat → Nat → Prop}

def Profile (f : Nat → Nat) (k : Nat) (q : State fullSupply V) : Prop :=
  Size q k ∧ From f k q.pc.2 ∧ Heap f k q.env

def BoundedAnswer (z : Nat) {Γ d} : (c : Code fullModel V Γ d) → Answer c → Prop
  | .first .., a => (show Nat from a) ≤ z
  | .next .., a => a.val ≤ z
  | .call .., _ | .alloc .., _ | .allocBatch .., _ | .fresh .., _ | .pack .., _ | .unpack .., _ => True

private theorem size_raise {q : State fullSupply V} {k z : Nat} (s : Size q k) (le : k ≤ z) : Size q z :=
  ⟨Nat.le_trans s.1 le,Nat.le_trans s.2 le⟩

private theorem internal_result (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (entry : Entry fullSupply V H)
    {d k z f} (c : Code fullModel V entry.state.context d) (issued : entry.state.pc=⟨d,c⟩) (s : Source c)
    (infl : ∀ m, m ≤ f m) (credit : newSize (f k) ≤ z) (small : Size entry.state k)
    (ready : From f k c) (old : Heap f k entry.state.env) (floor : Floors entry.state (f k) c s) :
    let out := (dispatch wf entry.state entry.placed.chain wide entry.placed.rows c issued s).out
    Geometry (copyIndex (f k)) entry.state.world out.world ∧ Profile f z out := by
  have moved := dispatch_geometry wf wide entry c issued s (size_raise small (infl k)) floor
  have sizes := size_raise moved.2 credit
  have upper : f k + f k + 1 ≤ z := Nat.le_trans (by unfold newSize; omega) credit
  have loc := small.1
  have kz := infl k
  have subs := internal_records wf wide entry c issued s infl (by omega) (by omega) ready old sizes.1
  exact ⟨moved.1,sizes,subs⟩

private theorem reply_geometry (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (entry : Entry fullSupply V H) (Y : fullModel.Carrier S) (auth : External fullSupply Y)
    (positive : 0 < entry.state.fuel) {b} (small : Size entry.state b) :
    Geometry (copyIndex b) entry.state.world (Item1IntrinsicFueledReply.prepare wf wide entry Y auth positive).world := by
  let fork := prepareOne wf entry.state entry.placed.chain wide entry.placed.rows positive 0
  exact geo_tail (finish_one wf entry rfl wide positive small (by omega))
    (install_tail (fork.reserve.head (show 0<H from Nat.zero_lt_of_lt wide)).site entry.state.nextAddress)

private theorem reply_result (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (entry : Entry fullSupply V H)
    (Y : fullModel.Carrier S) (auth : External fullSupply Y) (positive : 0 < entry.state.fuel)
    {d k z f} (y : Nat) (branch : Code fullModel V (Item1IntrinsicDescriptorHeap.Token y Y :: entry.state.context) d)
    (paid : d+1 ≤ entry.state.fuel) (infl : ∀ m, m ≤ f m) (credit : newSize (f k) ≤ z)
    (small : Size entry.state k) (old : Heap f k entry.state.env) (next : From f z branch) :
    let frame := Item1IntrinsicFueledReply.prepare wf wide entry Y auth positive
    let out := (frame.enter y branch paid).state
    Geometry (copyIndex (f k)) entry.state.world out.world ∧ Profile f z out := by
  let frame := Item1IntrinsicFueledReply.prepare wf wide entry Y auth positive
  have moved := reply_geometry wf wide entry Y auth positive (size_raise small (infl k))
  have active := Nat.le_trans (final_size moved (Nat.le_trans small.1 (infl k))) credit
  have fk := infl k
  have grow : f k ≤ z := Nat.le_trans (by unfold newSize; omega) credit
  exact ⟨moved,⟨active,Nat.le_trans small.2 (by omega)⟩,next,reply_heap frame old (by omega) active y⟩

theorem execute_step (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (ext : External fullSupply P)
    (q : Linked fullSupply V H P R) {d k z f} (c : Code fullModel V q.state.context d)
    (issued : q.state.pc=⟨d,c⟩) (known : SourcedWith (Permits P R) c) (a : Answer c)
    (infl : ∀ m, m ≤ f m) (credit : newSize (f k) ≤ z) (small : Size q.state k)
    (ready : From f k c) (old : Heap f k q.state.env) (reply : BoundedAnswer z c a) :
    let out := ((execute wf wide ext q c issued known).resume a).state
    Geometry (copyIndex (f k)) q.state.world out.world ∧ Profile f z out := by
  have fits := Item1IntrinsicFueledDispatch.paid issued
  have fk := infl k
  have grow : f k ≤ z := Nat.le_trans (by unfold newSize; omega) credit
  cases c with
  | call | alloc | pack | unpack => exact internal_result wf wide q.toEntry _ issued () infl credit small ready old True.intro
  | allocBatch => exact internal_result wf wide q.toEntry _ issued () infl credit small ready old (ready k (Nat.le_refl _)).1
  | fresh r D cap next =>
    obtain ⟨s,eq,rb⟩ := (ready k (Nat.le_refl _)).1
    apply internal_result wf wide q.toEntry _ issued (optimalSource fullSupply known.1) infl credit small ready old
    have bound := chosen_width known.1 eq rb q.state.history
    have history := small.2
    exact Nat.le_trans bound (by omega)
  | first Y branch =>
    apply reply_result wf wide q.toEntry Y (known.1.1 ▸ ext) (by omega) a (branch a) fits infl credit small old
    exact fun m zm => (ready m (by omega)).2 a (Nat.le_trans reply zm)
  | next rel x token branch =>
    apply reply_result wf wide q.toEntry _ (known.1.1 ▸ ext) (by omega) a.val (branch a.val a.property) fits infl credit small old
    exact fun m zm => (ready m (by omega)).2.2 a.val a.property (Nat.le_trans reply zm)

theorem fetch_step (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (ext : External fullSupply P)
    (q : Linked fullSupply V H P R) {k z f} (a : Answer q.state.pc.2) (infl : ∀ m, m ≤ f m)
    (credit : newSize (f k) ≤ z) (state : Profile f k q.state) (reply : BoundedAnswer z q.state.pc.2 a) :
    let out := ((fetch wf wide ext q).resume a).state
    RawPath (copyIndex (f k)) q.state.world.matrix.val out.world.matrix.val ∧ Profile f z out := by
  have h := execute_step wf wide ext q q.state.pc.2 rfl q.code a infl credit state.1 state.2.1 state.2.2 reply
  exact ⟨h.1.1,h.2⟩

#print axioms fetch_step

end LaverZ2.Runtime
