import RowPeriodThreshold
import RankSteelEndpoint
import LaverLowerBounds.HigherConstants

/-! A lower bound for row 17 from a nontrivial elementary self-embedding of a rank.
The finite-table statements and the rank interpretation are imported from the modules above. -/

set_option autoImplicit false
universe u
namespace Gamma11.Row17
open RankI3 TableElement LaverLowerBounds LaverLowerBounds.FiniteTable

variable {height : Ordinal.{u}} {j : Emb height} (hj : IsWitness j)
private noncomputable abbrev row (i : Nat) := ordinalImage (powerEmb hj.1 j i)
private def orbit {α : Type*} (next : α → α) (x : α) : Nat → α
  | 0 => x
  | n+1 => next (orbit next x n)

local notation "δ" => dyadicPoint hj
local notation "J" => ordinalImage j
local notation "F" => row hj
local notation "K" => orbit J (δ 0)

private theorem adjacent (i : Nat) (x : Below height) : F (i+1) (F i x) = F i (J x) := by
  have eqn := ordinalImage_commutes hj.1 (powerEmb hj.1 j i) j x
  rw [apply_generator] at eqn
  exact eqn

private theorem sup_adjacent (i : Nat) (x : Below height) :
    F i (imageSup j x) = imageSup (powerEmb hj.1 j (i+1)) (F i x) := by
  rw [← apply_generator hj.1 j i]
  exact imageSup_natural hj.1 _ j x

private theorem stable (x : Below height) (i m : Nat) (h : i ≤ m) :
    F (i+1) (orbit J x m) = orbit J x (m+1) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      have left := ih m (by omega)
      have right := ih (m+1) (by omega)
      exact (congrArg (F (i+2)) left.symm).trans ((adjacent hj (i+1) _).trans right)

private theorem gen_one : J (δ 1) = δ 2 :=
  read9 hj (a:=1) (by decide) (LowProducts.v1_2 _) (by decide) (by decide)

private theorem gen_three : J (δ 3) = δ 8 :=
  read9 hj (a:=1) (by decide) (LowProducts.v1_8 _) (by decide) (by decide)

private theorem k_three : K 3 = δ 4 := by
  change J (J (J (δ 0))) = δ 4
  have start : J (δ 0) = δ 1 := dyadic_self_image hj 0
  rw [start, gen_one hj, generator_two hj]

private theorem five_three : F 5 (δ 3) = J (δ 4) := by
  have h := adjacent hj 4 (δ 2)
  rw [show F 4 (δ 2) = δ 3 from dyadic_self_image hj 2, generator_two hj] at h
  have h4 := stable hj (δ 0) 3 3 le_rfl
  change F 4 (K 3) = J (K 3) at h4
  rw [k_three hj] at h4
  exact h.trans h4

/-- Transfer two finite-table comparisons at the first cut above κ₄. -/
private theorem low_rows (H : FirstRowUnbounded) :
    F 6 (δ 4) < J (δ 4) ∧ F 9 (δ 4) < J (δ 4) := by
  let m := image H 1 4 + 1
  have growth : PeriodAtLeast32 (tables m) := by
    apply (periodAtLeast32_iff tables m).mpr
    intro hz
    change (tables m).mul 1 (2^4) = 0 at hz
    rw [canonical_mul, numeral_zero_iff H] at hz
    exact Nat.not_succ_le_self _ hz
  have large := (threshold_gt_nine tables m growth).le
  have index53 : image H 5 3 = image H 1 4 :=
    (dyadicPoint_strict hj).injective ((native_image_of_index hj H (by decide : 0<5) 3).symm.trans
      ((five_three hj).trans (native_image_of_index hj H (by decide : 0<1) 4)))
  have a53 : act tables m 5 3 < m := by
    rw [numeral_cap_eq_min H, index53]
    exact lt_of_le_of_lt (Nat.min_le_right ..) (Nat.lt_succ_self _)
  have a62 : 9 ≤ act tables m 6 2 :=
    (le_act_iff tables m 6 2 9 large).mpr (LowProducts.v6_4 _)
  have a31 := act_from_low tables m 3 1 8 3 large (LowProducts.v3_2 _) (by decide) (by decide)
  have a51 := act_from_low tables m 5 1 504 3 large (LowProducts.v5_2 _) (by decide) (by decide)
  have twice := guarded_double tables m 5 2 (low_square tables m large) a31 a53 (by omega)
  rw [mul_next_small tables m 5 large (by decide)] at twice
  have a64 := (act_mono tables m 6 (show 4 ≤ act tables m 6 2 by omega)).trans_lt twice
  have a94 := first_endpoint tables m growth
  rw [numeral_cap_eq_min H, numeral_cap_eq_min H, index53] at a64
  rw [numeral_cap_eq_min H, numeral_cap_eq_min H] at a94
  have transfer (i : Nat) (pos : 0 < i) (lt : image H i 4 < image H 1 4) :
      F i (δ 4) < J (δ 4) :=
    (native_image_of_index hj H pos 4).trans_lt
      ((dyadicPoint_strict hj lt).trans_eq (native_image_of_index hj H (by decide : 0<1) 4).symm)
  exact ⟨transfer 6 (by decide) (by omega), transfer 9 (by decide) (by omega)⟩

/-- Four presentations of the same low point μ = J₇(κ₂). -/
private theorem middle_images :
    F 8 (δ 4) = F 7 (δ 2) ∧ F 9 (δ 2) = F 7 (δ 2) ∧
    F 10 (δ 2) = F 7 (δ 2) ∧ F 11 (δ 2) = F 7 (δ 2) := by
  have e8 := adjacent hj 7 (δ 1)
  have e9 := adjacent hj 8 (δ 2)
  have e10 := adjacent hj 9 (δ 1)
  have e11 := adjacent hj 10 (δ 1)
  rw [show F 7 (δ 1) = δ 4 from read9 hj (by decide) (LowProducts.v7_2 _) (by decide) (by decide),
    gen_one hj] at e8
  rw [show F 8 (δ 2) = δ 2 from read9 hj (by decide) (LowProducts.v8_4 _) (by decide) (by decide),
    generator_two hj, e8] at e9
  rw [show F 9 (δ 1) = δ 2 from read9 hj (by decide) (LowProducts.v9_2 _) (by decide) (by decide),
    gen_one hj, e9] at e10
  rw [show F 10 (δ 1) = δ 2 from read9 hj (by decide) (LowProducts.v10_2 _) (by decide) (by decide),
    gen_one hj, e10] at e11
  exact ⟨e8, e9, e10, e11⟩

private theorem middle_ge_nine : δ 9 ≤ F 7 (δ 2) :=
  (native_cut hj (by decide : 0 < 7) 2 9).mp
    ((canonical_mul 9 7 4).symm.trans (LowProducts.v7_4 _))

private theorem middle_lt_six : F 7 (δ 2) < F 6 (δ 2) := by
  have link := adjacent hj 6 (δ 1)
  rw [show F 6 (δ 1) = δ 3 from read9 hj (by decide) (LowProducts.v6_2 _) (by decide) (by decide),
    gen_one hj] at link
  exact ((ordinalImage_strictMono _) (dyadicPoint_strict hj (by decide : 2 < 3))).trans_eq link

/-- The essential strict comparison. The argument s is the supremum of
the images below κ₁. We only need the cut μ, without its exact index 256. -/
private theorem sixth_image (H : FirstRowUnbounded) : F 6 (J (δ 4)) < J (F 7 (δ 2)) := by
  let s := imageSup j (δ 1)
  have inc := dyadicPoint_strict hj
  have small : s < δ 2 := imageSup_lt_critical hj.1 _ j (dyadicPoint_critical hj 2)
    (inc (by decide : 1 < 2)) (gen_one hj).le
  have fix : F 4 s = s := point_injective ((ordinalImage_spec _ _).symm.trans
    ((dyadicPoint_critical hj 2).1 s small))
  have agree : F 11 s = J (J s) := by
    have rank : (point s).val.rank < (δ 2).val := by
      change s.val.toZFSet.rank < _
      rw [Ordinal.rank_toZFSet]
      exact small
    have eqn := eleven_agrees_below_two hj (native_image_of_index hj H (by decide : 0 < 11) 2)
      (point s) rank
    rw [ordinalImage_spec, ordinalImage_spec, ordinalImage_spec] at eqn
    exact point_injective eqn
  have cut : J (J s) < F 7 (δ 2) :=
    agree.symm.trans_lt (((ordinalImage_strictMono _) small).trans_eq (middle_images hj).2.2.2)
  have sup2 := sup_adjacent hj 1 (δ 1)
  rw [show F 1 (δ 1) = δ 2 from gen_one hj] at sup2
  have strict2 : F 2 s < J s := (lt_imageSup _ (critical_prelimit hj.1 _ (dyadicPoint_critical hj 2))
    small).trans_eq sup2.symm
  have strict3 : J (J s) < F 3 (J s) :=
    (adjacent hj 1 s).symm.trans_lt ((adjacent hj 2 s).symm.trans_lt
      ((ordinalImage_strictMono _) strict2))
  have strict4 : F 4 (J (J s)) < J (J (J s)) :=
    ((ordinalImage_strictMono _) strict3).trans_eq
      ((adjacent hj 3 (J s)).trans (stable hj s 2 2 le_rfl))
  have five := sup_adjacent hj 5 (δ 1)
  rw [show F 5 (δ 1) = δ 3 from read9 hj (by decide) (LowProducts.v5_2 _) (by decide) (by decide)] at five
  have eight : δ 8 < F 5 s :=
    (inc (by decide : 8 < 9)).trans_le (middle_ge_nine hj) |>.trans ((middle_lt_six hj).trans
      ((lt_imageSup _ (critical_prelimit hj.1 _ (dyadicPoint_critical hj 3))
        (inc (by decide : 2 < 3))).trans_eq five.symm))
  have five_s := adjacent hj 4 s
  rw [fix] at five_s
  have six := adjacent hj 5 (δ 3)
  rw [five_three hj, gen_three hj] at six
  calc
    F 6 (J (δ 4)) = F 5 (δ 8) := six
    _ < F 5 (F 5 s) := (ordinalImage_strictMono _) eight
    _ = F 4 (J (J s)) := (congrArg (F 5) five_s).trans (adjacent hj 4 (J s))
    _ < J (J (J s)) := strict4
    _ < J (F 7 (δ 2)) := (ordinalImage_strictMono _) cut

private theorem eighth_image (H : FirstRowUnbounded) :
    J (J (J (δ 4))) < F 8 (J (δ 4)) := by
  let μ := F 7 (δ 2)
  have below : F 7 μ < J (δ 4) := calc
    F 7 μ < F 7 (F 6 (δ 2)) := (ordinalImage_strictMono _) (middle_lt_six hj)
    _ = F 6 (δ 4) := (adjacent hj 6 (δ 2)).trans (congrArg (F 6) (generator_two hj))
    _ < J (δ 4) := (low_rows hj H).1
  have top := stable hj (δ 0) 5 5 le_rfl
  change F 6 (J (J (K 3))) = J (J (J (K 3))) at top
  rw [k_three hj] at top
  calc
    J (J (J (δ 4))) = F 6 (J (J (δ 4))) := top.symm
    _ = F 7 (F 6 (J (δ 4))) := (adjacent hj 6 _).symm
    _ < F 7 (J μ) := (ordinalImage_strictMono _) (sixth_image hj H)
    _ = F 8 (F 7 μ) := (adjacent hj 7 _).symm
    _ < F 8 (J (δ 4)) := (ordinalImage_strictMono _) below

/-- Move from J₈(κ₄) up to J₁₇(γ₃), checking each strict comparison at κ₃. -/
private theorem eighth_to_seventeenth (H : FirstRowUnbounded) :
    F 8 (J (δ 4)) < F 17 (δ 3) := by
  let μ := F 7 (δ 2)
  have inc := dyadicPoint_strict hj
  have before : δ 4 < μ := (inc (by decide : 4 < 9)).trans_le (middle_ge_nine hj)
  obtain ⟨e8, e9, e10, e11⟩ := middle_images hj
  have c9 := adjacent hj 9 (δ 2)
  have c10 := adjacent hj 10 (δ 2)
  rw [e9, generator_two hj] at c9
  rw [e10, generator_two hj] at c10
  have low9 := (low_rows hj H).2
  have low10 : F 10 (δ 4) < J (δ 4) :=
    ((ordinalImage_strictMono _) before).trans (c9.trans_lt low9)
  have low11 : F 11 (δ 4) < J (δ 4) :=
    ((ordinalImage_strictMono _) before).trans (c10.trans_lt low10)
  have middle : μ < J (δ 4) := e11.symm.trans_lt
    (((ordinalImage_strictMono _) (inc (by decide : 2 < 4))).trans low11)
  have c11 := adjacent hj 11 (δ 1)
  rw [show F 11 (δ 1) = δ 4 from read9 hj (by decide) (LowProducts.v11_2 _) (by decide) (by decide),
    gen_one hj, e11] at c11
  have low13 := (restriction_source hj).trans_lt (e11.trans_lt middle)
  have c13 := adjacent hj 13 (δ 1)
  rw [show F 13 (δ 1) = δ 4 from read9 hj (by decide) (LowProducts.v13_2 _) (by decide) (by decide),
    gen_one hj] at c13
  have low14 : F 14 (δ 4) < J (δ 4) := c13.trans_lt
    (((ordinalImage_strictMono _) (inc (by decide : 2 < 4))).trans low13)
  have step (i : Nat) (low : F i (δ 4) < J (δ 4)) : F i (J (δ 4)) < F (i+1) (J (δ 4)) :=
    (adjacent hj i _).symm.trans_lt ((ordinalImage_strictMono _) low)
  have fifteen := adjacent hj 14 (δ 1)
  rw [show F 14 (δ 1) = δ 4 from read9 hj (by decide) (LowProducts.v14_2 _) (by decide) (by decide),
    gen_one hj,
    show F 14 (δ 2) = δ 8 from read9 hj (by decide) (LowProducts.v14_4 _) (by decide) (by decide)] at fifteen
  have left := adjacent hj 15 (δ 4)
  rw [fifteen] at left
  have right := adjacent hj 16 (δ 3)
  rw [show F 16 (δ 3) = δ 3 from read9 hj (by decide) (LowProducts.v16_8 _) (by decide) (by decide),
    gen_three hj] at right
  calc
    F 8 (J (δ 4)) < F 9 (J (δ 4)) := step 8 (e8.trans_lt middle)
    _ < F 10 (J (δ 4)) := step 9 low9
    _ < F 11 (J (δ 4)) := step 10 low10
    _ < F 12 (J (δ 4)) := step 11 low11
    _ < F 13 (J (δ 4)) := step 12 (c11.trans_lt middle)
    _ < F 14 (J (δ 4)) := step 13 low13
    _ < F 15 (J (δ 4)) := step 14 low14
    _ = F 16 (δ 8) := left.symm
    _ = F 17 (δ 3) := right.symm

include hj in
private theorem threefold_index (H : FirstRowUnbounded) :
    image H 1 (image H 1 (image H 1 4)) < image H 17 3 := by
  have bound := (eighth_image hj H).trans (eighth_to_seventeenth hj H)
  have read (t : Nat) : J (δ t) = δ (image H 1 t) :=
    native_image_of_index hj H (by decide : 0 < 1) t
  rw [read 4, read _, read _, show F 17 (δ 3) = δ (image H 17 3) from
    native_image_of_index hj H (by decide : 0 < 17) 3] at bound
  exact (dyadicPoint_strict hj).lt_iff_lt.mp bound

/-- At an I3 witness the ordinary positive row 17 first attains period 16
strictly after three iterations of the first-row threshold, starting at 5. -/
theorem q17_four_gt_threefold (h : I3.{u}) : q 1 (q 1 (q 1 5)) < q 17 4 := by
  obtain ⟨height, j, hj⟩ := h
  let H := first_row_of_witness hj
  have bound := threefold_index hj H
  have mono : StrictMono (image H 1) := fun _ _ hxy => (numeral 1).index_strict (numeral_total H 1) hxy
  have fit : 17 ≤ 2 ^ (image H 17 3 + 1) := by
    have first := mono.le_apply (x := 4)
    have second := mono.le_apply (x := image H 1 4)
    have third := mono.le_apply (x := image H 1 (image H 1 4))
    exact (show 17 ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  rw [first_q H 4, first_q H, first_q H, q_eq_image_succ H (by decide : 0 < 17) 3 fit]
  exact Nat.succ_lt_succ bound

#print axioms q17_four_gt_threefold
end Gamma11.Row17
