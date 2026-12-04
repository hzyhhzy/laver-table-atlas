import Z2BM4.Source.IntrinsicExpose

namespace LaverZ2.RouteBounds

open YesMetaZFC.BMS
open Item1IntrinsicGeometry (World Pivot enter)
open Item1IntrinsicExpose (Route)

/-- The indices on a nonempty, exact numeric BM4 path are bounded by K. -/
inductive RawPath (K : Nat) : ValidArray → ValidArray → Prop where
  | one (a : ValidArray) (i : Nat) : a.raw ≠ [] → i ≤ K → RawPath K a (a.expand i)
  | thenDo {a b c} : RawPath K a b → RawPath K b c → RawPath K a c

theorem RawPath.weaken {K L a b} (h : RawPath K a b) (le : K ≤ L) : RawPath L a b := by
  induction h with
  | one a i ne bound => exact .one a i ne (Nat.le_trans bound le)
  | thenDo _ _ h1 h2 => exact .thenDo h1 h2

private theorem truncate_and_copy (u : Nat) (a : ValidArray) (i K : Nat)
    (inside : u < a.raw.length) (le : i ≤ K) : RawPath K a ((zeroIterate u a).expand i) := by
  induction u generalizing a with
  | zero => exact .one a i (by intro eq; simp [eq] at inside) le
  | succ u ih =>
    have first : a.raw ≠ [] := by intro eq; simp [eq] at inside
    apply RawPath.thenDo (.one a 0 first (Nat.zero_le _))
    exact ih (a.expand 0) (by rw [ValidArray.length_expand_zero]; omega)

theorem enter_path {w : World} {row addr} (p : Pivot w row addr) (grade : Nat) :
    RawPath (grade + 2) w.matrix.val (enter p grade).successor.matrix.val := by
  let u := w.matrix.val.raw.length - (w.active + 1)
  have inside := w.inside
  exact truncate_and_copy u w.matrix.val (grade + 2) (grade + 2) (by dsimp [u]; omega) (Nat.le_refl _)

/-- Every exposure route, even one returned by classical choice, has a
concrete bounded-index schedule. No estimate for the number of peels is needed. -/
theorem route_path {w v : World} {r b grade} (route : Route r b grade w v) :
    RawPath (grade + 2) w.matrix.val v.matrix.val := by
  induction route with
  | invoke p _ => exact enter_path p _
  | prepare p _ _ _ ih => exact .thenDo ((enter_path p 0).weaken (by omega)) ih

theorem ordinary_call {w : World} (wf : WellFounded StabilityFrame.GeneratedStrictDescent) {r b}
    (edge : isAncestor w.matrix.val.raw r b w.active = true) (grade : Nat) :
    RawPath (grade + 2) w.matrix.val (Item1IntrinsicExpose.callFromEdge wf w edge grade).world.matrix.val :=
  route_path (Item1IntrinsicExpose.callRoute wf w edge grade)

#print axioms ordinary_call

open Item1IntrinsicGeometry (CallSite)

/-- The final width bound uses the active column before a route, so it is
independent of the number of internal peels. -/
def Geometry (K : Nat) (w v : World) : Prop :=
  RawPath K w.matrix.val v.matrix.val ∧ v.matrix.val.raw.length ≤ w.active + K * (w.active + 1)

theorem pivot_geometry {w : World} {r a} (p : Pivot w r a) (grade : Nat) :
    Geometry (grade+2) w (enter p grade).successor := by
  let s := enter p grade
  refine ⟨enter_path p grade, ?_⟩
  have eq := s.laterWidth (j := 0) (by omega)
  have block : s.copy.blockLength ≤ w.active + 1 := by
    unfold ExpansionContext.blockLength
    rw [s.atUse]
    omega
  change s.successor.matrix.val.raw.length ≤ _
  change s.successor.matrix.val.raw.length = s.successor.active + _ at eq
  rw [eq,s.successorActive,Nat.sub_zero]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ block) _

theorem peel_geometry {w v : World} {r a K} (p : Pivot w r a)
    (two : 2 ≤ K) (h : Geometry K (enter p 0).successor v) : Geometry K w v := by
  refine ⟨.thenDo ((enter_path p 0).weaken two) h.1, ?_⟩
  simpa only [(enter p 0).successorActive] using h.2

theorem ordinary_geometry {w v : World} {r b grade} (route : Route r b grade w v) :
    Geometry (grade+2) w v := by
  induction route with
  | invoke p _ => exact pivot_geometry p _
  | prepare p _ _ _ ih => exact peel_geometry p (by omega) ih

#print axioms ordinary_geometry

end LaverZ2.RouteBounds
