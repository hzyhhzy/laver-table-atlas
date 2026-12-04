import AtlasBMS.BMS.Reference
import CommonTrace
import PinnedBody

namespace LaverZ2.AtlasFidelity

open AtlasBMS.BMS

private abbrev sharedAux := pinnedBody "BM4Shared" / "LaverZ2Shared.BMS.supportHeightAux"
private abbrev nativeAux : List Nat → Nat → Nat → Nat := by
  first | exact pinnedBody "Z2BM4.Source.Foundation.BMS.Reference" / "AtlasBMS.BMS.supportHeightAux"
        | exact pinnedBody "AtlasBMS.BMS.Reference" / "AtlasBMS.BMS.supportHeightAux"

private theorem support : supportHeight = LaverZ2Shared.BMS.supportHeight := by
  have aux (l : List Nat) (i r : Nat) : nativeAux l i r = sharedAux l i r := by
    induction l generalizing i r with
    | nil => rfl
    | cons v l ih => exact ih _ _
  funext l
  exact aux l 0 0

theorem height (a : BMSArray) : trimHeight a = LaverZ2Shared.BMS.trimHeight a := by
  simp only [trimHeight, LaverZ2Shared.BMS.trimHeight,support]

private theorem greatest : greatestBelow? = LaverZ2Shared.BMS.greatestBelow? := by
  funext n f
  induction n with
  | zero => rfl
  | succ n ih => simp only [greatestBelow?,LaverZ2Shared.BMS.greatestBelow?,ih]

private theorem chain : ancestorChain = LaverZ2Shared.BMS.ancestorChain := by
  funext f p n
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [ancestorChain,LaverZ2Shared.BMS.ancestorChain,ih]; cases f p <;> rfl

private theorem entries : entry? = LaverZ2Shared.BMS.entry? := rfl

private theorem parents (r : Nat) : parent r = LaverZ2Shared.BMS.parent r := by
  induction r with
  | zero => funext a i; simp only [parent,LaverZ2Shared.BMS.parent,greatest,entries]; with_unfolding_all rfl
  | succ n ih => funext a i; simp only [parent,LaverZ2Shared.BMS.parent,ih,chain,greatest,entries]; with_unfolding_all rfl

private theorem maxRow (a : BMSArray) : maximalParentRow a = LaverZ2Shared.BMS.maximalParentRow a := by
  simp only [maximalParentRow,LaverZ2Shared.BMS.maximalParentRow,parents,greatest]
  cases a.length <;> rfl

private theorem rising : ascending = LaverZ2Shared.BMS.ascending := by
  funext a m p i r
  simp only [ascending,LaverZ2Shared.BMS.ascending,isAncestor,LaverZ2Shared.BMS.isAncestor,chain,parents]

private theorem copy : copyBlock = LaverZ2Shared.BMS.copyBlock := by
  funext a block m p c last
  simp only [copyBlock,LaverZ2Shared.BMS.copyBlock,rising]
  with_unfolding_all rfl

theorem expand_eq (a : BMSArray) (i : Nat) : expand a i = LaverZ2Shared.BMS.expand a i := by
  simp only [expand,LaverZ2Shared.BMS.expand,trimZeroRows,LaverZ2Shared.BMS.trimZeroRows,
    height,expandRaw,LaverZ2Shared.BMS.expandRaw,maxRow,parents,copy,slice,LaverZ2Shared.BMS.slice]
  with_unfolding_all rfl

end LaverZ2.AtlasFidelity
