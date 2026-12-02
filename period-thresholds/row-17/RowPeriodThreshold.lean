import ManuscriptEndpoint
import Mathlib.Data.Nat.Find

/-! First attainment of an exact period in an ordinary positive row. -/

set_option autoImplicit false
namespace Gamma11.Row17
open LaverLowerBounds LaverLowerBounds.FiniteTable TableElement

/-- Order m contains the positive row a, and its least positive period is 2^b. -/
def Attains (a b m : Nat) : Prop :=
  0 < a ∧ a ≤ 2 ^ m ∧ (tables m).FirstZero a (2 ^ b)

/-- The least such order. The default only totalizes the function at missing thresholds. -/
noncomputable def q (a b : Nat) : Nat := by
  classical
  exact if h : ∃ m, Attains a b m then Nat.find h else 0

theorem q_isLeast {a b : Nat} (h : ∃ m, Attains a b m) :
    Attains a b (q a b) ∧ ∀ m, Attains a b m → q a b ≤ m := by
  classical
  simp only [q, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hm => Nat.find_min' h hm⟩

/-- Critical indices are zero based. The row first attains period 2^(x+1)
at the next table order, provided the positive row exists at that order. -/
theorem q_eq_image_succ (H : FirstRowUnbounded) {a : Nat} (pos : 0 < a) (x : Nat)
    (fit : a ≤ 2 ^ (image H a x + 1)) : q a (x+1) = image H a x + 1 := by
  let m := image H a x + 1
  have nonzero : (tables m).mul a (2^x) ≠ 0 := by
    intro hz
    rw [canonical_mul, numeral_zero_iff H] at hz
    exact Nat.not_succ_le_self _ hz
  have zero : (tables m).mul a (2^(x+1)) = 0 := by
    rw [canonical_mul, numeral_zero_iff H]
    exact (numeral a).index_strict (numeral_total H a) (Nat.lt_succ_self x)
  obtain ⟨p, hp⟩ := (tables m).exists_firstZero a
  obtain ⟨k, _, rfl⟩ := period_is_power_two tables m a p hp
  have upper := (tables m).firstZero_le_of_zero hp (Nat.two_pow_pos _) zero
  have eqn : k = x+1 := by
    rcases lt_trichotomy k (x+1) with lo | eqn | hi
    · exact False.elim (nonzero (((tables m).firstZero_iff_mod hp _).mpr
        (Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : k ≤ x)))))
    · exact eqn
    · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1 < 2) hi).not_ge upper)
  subst k
  have attained : Attains a (x+1) m := ⟨pos, fit, hp⟩
  obtain ⟨hit, least⟩ := q_isLeast (Exists.intro m attained)
  apply Nat.le_antisymm (least m attained)
  apply Nat.le_of_not_gt
  intro early
  have hz : (tables (q a (x+1))).mul a (2^x) = 0 := by
    rw [canonical_mul, numeral_zero_iff H]
    exact Nat.le_of_lt_succ early
  exact hit.2.2.2.2 _ (Nat.two_pow_pos _) (Nat.pow_lt_pow_succ (by decide : 1<2)) hz

theorem first_q (H : FirstRowUnbounded) (x : Nat) :
    q 1 (x+1) = image H 1 x + 1 :=
  q_eq_image_succ H (by decide) x (Nat.two_pow_pos _)

end Gamma11.Row17
