import UniformBMS
import AtlasFidelity
import MinimumNat

namespace LaverZ2.TableComparison

open AtlasBMS.BMS
open LaverLowerBounds LaverLowerBounds.NumericBMS.PeriodControl LaverLowerBounds.FiniteTable.UniformBMS
open LaverZ2Shared (Walk)

private theorem liftBlock {K s t} (block : LaverZ2Shared.Block K s t)
    (a : ValidArray) (eq : a.raw=s) : ∃ b : ValidArray, b.raw=t ∧ Block K a b := by
  induction block generalizing a with
  | one s i ne bound =>
    subst s
    exact ⟨a.expand i,LaverZ2.AtlasFidelity.expand_eq _ _,.one a i ne bound⟩
  | trans _ _ first second =>
    obtain ⟨b,hb,ab⟩ := first a eq
    obtain ⟨c,hc,bc⟩ := second b hb
    exact ⟨c,hc,.trans ab bc⟩

private theorem attach {s t l} (run : Walk s t l) (a : ValidArray) (eq : a.raw=s.1)
    (L : Nat) (tail : ∀ v : ValidArray, v.raw=t.1 → Macro (fun x => 2^x) (v,t.2) L) :
    Macro (fun x => 2^x) (a,s.2) (l+L) := by
  induction run generalizing L with
  | start => simpa using tail a eq
  | @extend b c x y K l prior block low xy budget ih =>
    have joined := ih (L+1) (by
      intro vb hb
      obtain ⟨vc,hc,seg⟩ := liftBlock block vb hb
      exact .more seg low xy budget (tail vc hc))
    simpa [Nat.add_assoc,Nat.add_comm 1] using joined

/-- The same raw walk type accepted by the proof simulator, with the fixed
program seed and no assumption whatsoever on the walk's intermediate lengths. -/
theorem table_length_bound (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2^x) ≠ 0) {V d n l e y} (lo : 4 ≤ n)
    (run : Walk (LaverZ2Shared.programSeed V d,n) (e,y) l) :
    l < iter w 92 (2^(LaverZ2Shared.BMS.trimHeight (LaverZ2Shared.programSeed V d) +
      (LaverZ2Shared.programSeed V d).length+n+1)) := by
  let a := (validSeed (((V+1)+1)+1)).expand (d+1)
  have raw : a.raw = LaverZ2Shared.programSeed V d := LaverZ2.AtlasFidelity.expand_eq _ _
  have path := attach run a raw 0 (fun v _ => .done v y)
  have upper := numeric_macro_bound_exp family w hw lo path
  simpa only [LaverZ2.AtlasFidelity.height,raw,Nat.add_zero] using upper

#print axioms table_length_bound

private theorem iter_mono {w : Nat → Nat} (mono : ∀ {x y}, x ≤ y → w x ≤ w y)
    (t : Nat) {x y} (le : x ≤ y) : iter w t x ≤ iter w t y := by
  induction t with
  | zero => exact le
  | succ t ih => exact mono ih

theorem eventual_domination (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2^x) ≠ 0) (mono : ∀ {x y}, x ≤ y → w x ≤ w y)
    {R u g} (rank : LaverZ2Shared.Certified R u) (slow : LaverZ2Shared.LongPaths R u g) :
    ∃ N, ∀ n, N ≤ n → g n < iter w 92 (2^(2*n+1)) := by
  obtain ⟨V,d,C,produce⟩ := rank
  let s := LaverZ2Shared.programSeed V d
  refine ⟨C + LaverZ2Shared.BMS.trimHeight s + s.length + 4,?_⟩
  intro n hn
  obtain ⟨a,L,long,labels,edges⟩ := slow n
  obtain ⟨b,y,path⟩ := produce n (by omega) a L labels edges
  have upper := table_length_bound family w hw (by omega) path
  have power : 2^(LaverZ2Shared.BMS.trimHeight s+s.length+n+1) ≤ 2^(2*n+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  exact Nat.lt_of_le_of_lt long (Nat.lt_of_lt_of_le upper (iter_mono mono 92 power))

theorem incompatible (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2^x) ≠ 0) (mono : ∀ {x y}, x ≤ y → w x ≤ w y)
    {R u} (rank : LaverZ2Shared.Certified R u)
    (slow : LaverZ2Shared.LongPaths R u (fun n => iter w 92 (2^(2*n+1)))) : False := by
  obtain ⟨N,lt⟩ := eventual_domination family w hw mono rank slow
  exact Nat.lt_irrefl _ (lt N (Nat.le_refl _))

#print axioms eventual_domination
#print axioms incompatible

noncomputable def threshold (family : FiniteTable.BinaryFamily) (U : Unbounded family) (x : Nat) : Nat :=
  LaverZ2.MinimumNat.least (U x)

theorem threshold_spec (family : FiniteTable.BinaryFamily) (U : Unbounded family) (x : Nat) :
    (family (threshold family U x)).mul 1 (2^x) ≠ 0 ∧
      ∀ j, (family j).mul 1 (2^x) ≠ 0 → threshold family U x ≤ j :=
  LaverZ2.MinimumNat.least_spec (U x)

theorem threshold_mono (family : FiniteTable.BinaryFamily) (U : Unbounded family) {x y : Nat}
    (le : x ≤ y) : threshold family U x ≤ threshold family U y := by
  apply (threshold_spec family U x).2
  let T := family (threshold family U y)
  obtain ⟨p,hp⟩ := T.exists_firstZero 1
  intro zero
  have divides : p ∣ 2^x := Nat.dvd_of_mod_eq_zero ((T.firstZero_iff_mod hp _).mp zero)
  have dy : p ∣ 2^y := Nat.dvd_trans divides (Nat.pow_dvd_pow 2 le)
  exact (threshold_spec family U y).1 ((T.firstZero_iff_mod hp _).mpr (Nat.mod_eq_zero_of_dvd dy))

theorem no_long_machine (family : FiniteTable.BinaryFamily) (U : Unbounded family)
    {R u} (rank : LaverZ2Shared.Certified R u) :
    ¬ LaverZ2Shared.LongPaths R u (fun n => iter (threshold family U) 92 (2^(2*n+1))) :=
  incompatible family (threshold family U) (fun x => (threshold_spec family U x).1)
    (fun h => threshold_mono family U h) rank

#print axioms no_long_machine

def UnboundedPeriods (family : FiniteTable.BinaryFamily) : Prop :=
  ∀ k : Nat, ∃ m : Nat, ∀ p, (family m).FirstZero 1 p → 2^k ≤ p

theorem periods_iff (family : FiniteTable.BinaryFamily) : UnboundedPeriods family ↔ Unbounded family := by
  constructor
  · intro periods x
    obtain ⟨m,big⟩ := periods (x+1)
    obtain ⟨p,hp⟩ := (family m).exists_firstZero 1
    have high := big p hp
    rw [Nat.pow_succ] at high
    have pos : 0 < 2^x := Nat.two_pow_pos _
    exact ⟨m,hp.2.2 _ pos (by omega)⟩
  · intro U k
    obtain ⟨m,h⟩ := U k
    refine ⟨m,?_⟩
    intro p hp
    obtain ⟨r,_,eq⟩ := FiniteTable.period_is_power_two family m 1 p hp
    by_cases large : k ≤ r
    · exact eq ▸ Nat.pow_le_pow_right (by decide : 0<2) large
    · have divides : p ∣ 2^k := eq ▸ Nat.pow_dvd_pow 2 (show r≤k by omega)
      exact False.elim (h (((family m).firstZero_iff_mod hp _).mpr (Nat.mod_eq_zero_of_dvd divides)))

#print axioms periods_iff

end LaverZ2.TableComparison
