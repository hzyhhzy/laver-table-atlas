import RouteBounds
import PinnedBody
import Z2BM4.Source.IntrinsicCallReserve
import Z2BM4.Source.IntrinsicUnpackGeometry

namespace LaverZ2.RouteBounds

open YesMetaZFC.BMS
open Item1IntrinsicGeometry (World Pivot CallSite enter)
open Item1IntrinsicExpose (Route)
open Item1IntrinsicCallReserve (Reserves)
open Item1IntrinsicUnpackGeometry (Opened)

private abbrev reservePivot := pinnedBody "Z2BM4.Source.IntrinsicCallReserve" / "Item1IntrinsicCallReserve.atPivot"
private abbrev unpackPivot := pinnedBody "Z2BM4.Source.IntrinsicUnpackGeometry" / "Item1IntrinsicUnpackGeometry.atPivot"


/-- A reserved call with the incoming and captured records in their actual
physical slots can be chosen at bounded indices. -/
theorem bounded_reserve {w v : World} {r b grade} (route : Route r b grade w v)
    (count : Nat) (before : b < w.active) :
    ∃ e : Reserves w r b grade count, Geometry (grade+count+2) w e.world := by
  induction route with
  | invoke p eq =>
    subst b
    exact ⟨reservePivot p grade count, pivot_geometry p (grade+count)⟩
  | @prepare w H addr v p high _ _ ih =>
    let peel := enter p 0
    obtain ⟨t, geom⟩ := ih (peel.successorActive ▸ before)
    let result : Reserves w r b grade count := {
      world := t.world, down := t.down.trans peel.down, mark := t.mark, last := t.last
      beyond := fun i => Nat.le_trans (Nat.le_of_eq peel.successorActive.symm) (t.beyond i)
      chain := t.chain, room := t.room
      labels := fun i old => (t.labels i (peel.successorActive ▸ old)).trans (peel.successorLabel old)
      parents := fun i old k => (t.parents i (peel.successorActive ▸ old) k).trans (peel.successorParent old k)
      incoming := fun j {_ _} low edge => t.incoming j low (peel.operandAtEntry (Nat.lt_of_lt_of_le low high) edge rfl).1
      captured := fun j {_ _} edge => t.captured j (peel.successorEdge before edge) }
    exact ⟨result, peel_geometry p (by omega) geom⟩

/-- A packed token can be opened with all the relocation data required by
the upstream evaluator at an index of at most grade+3. -/
theorem bounded_unpack {w v : World} {r marker token grade}
    (route : Route r marker grade w v) (reg : isAncestor w.matrix.val.raw r marker token = true)
    (before : token < w.active) :
    ∃ e : Opened w r marker token grade, Geometry (grade+1+2) w e.world := by
  induction route with
  | invoke p eq =>
    subst marker
    exact ⟨unpackPivot p reg before grade, pivot_geometry p (grade+1)⟩
  | @prepare w H addr final p high _ _ ih =>
    let peel := enter p 0
    have old {i} (h : i < w.active) : i < peel.successor.active := peel.successorActive ▸ h
    obtain ⟨t,geom⟩ := ih (peel.successorEdge before reg) (old before)
    let result : Opened w r marker token grade := {
      world := t.world, down := t.down.trans peel.down, beyond := peel.successorActive ▸ t.beyond
      map := t.map, atToken := t.atToken
      labels := fun i h => (t.labels i (old h)).trans (peel.successorLabel h)
      parents := fun i h k => (t.parents i (old h) k).trans (peel.successorParent h k)
      mapLabel := fun i h => (t.mapLabel i (old h)).trans (peel.successorLabel h)
      mapEdge := fun h edge => t.mapEdge (old h) (peel.successorEdge h edge)
      incoming := fun low edge => t.incoming low (peel.operandAtEntry (Nat.lt_of_lt_of_le low high) edge rfl).1
      room := t.room, array := t.array, expansion := t.expansion, atMarker := t.atMarker
      atUse := t.atUse.trans peel.successorActive, relocation := t.relocation }
    exact ⟨result, peel_geometry p (by omega) geom⟩

#print axioms bounded_reserve
#print axioms bounded_unpack

end LaverZ2.RouteBounds
