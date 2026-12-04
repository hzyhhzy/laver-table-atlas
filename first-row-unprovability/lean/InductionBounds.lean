import CompilerBounds
import Z2BM4.Source.IntrinsicSevenInduction

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (N S kont)
open Item1IntrinsicCode (Var)
open Item1IntrinsicSevenInduction (B Token Steps Block)

private theorem forward_view {V m b i} (wide : 4 ≤ V) (X : fullModel.Carrier S) (bound : i ≤ b) :
    View m b (Item1IntrinsicSevenInduction.forward wide X i).1 := by
  repeat' first | assumption | exact True.intro | apply And.intro | (intro p hp)

private def BlockView {V Γ n} (m b : Nat) (block : Block V Γ n) : Prop :=
  n ≤ b ∧ (∀ i p, i.val ≤ m → ArgBound m (block.spec i).target p → View m b (block.body i p).1) ∧
    View m b block.deliver.1

private theorem plan_view {V m b} (wide : 4 ≤ V) (X : fullModel.Carrier S) (n : Nat)
    {Γ} (base : Var Γ (B (Token X 0))) (step : Var Γ (B (Steps X)))
    (k : Var Γ (B (kont (Token X n)))) (bound : n ≤ b) :
    BlockView m b (Item1IntrinsicSevenInduction.plan wide X n base step k) := by
  induction n generalizing Γ with
  | zero =>
    exact ⟨bound, fun i => Fin.elim0 i, True.intro⟩
  | succ n ih =>
    let t := B (kont (Token X n))
    have small : n ≤ b := by omega
    have rest := ih base.weaken step.weaken (Var.newest (A := t)) small
    refine ⟨bound, ?_, rest.2.2⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro p _ _
      exact forward_view wide X small
    · intro p within hp
      exact rest.2.1 j p (by change j.val + 1 ≤ m at within; omega) hp

private theorem emit_view {V m b n Γ} (wide : 4 ≤ V) (X : fullModel.Carrier S)
    (base : Var Γ (B (Token X 0))) (step : Var Γ (B (Steps X)))
    (k : Var Γ (B (kont (Token X n)))) (bound : n ≤ b) :
    View m b (Item1IntrinsicSevenInduction.emit
      (Item1IntrinsicSevenInduction.plan wide X n base step k)).1 :=
  plan_view wide X n base step k bound

theorem induction_view {V d Γ m b} (wide : 20 ≤ V) (room : 20 ≤ d) (le : m ≤ b)
    (k : Var Γ (B (kont Item1IntrinsicSevenInduction.Induction))) :
    View m b (Item1IntrinsicSevenInduction.schema wide room k).1 := by
  cases d with
  | zero => omega
  | succ d =>
    repeat' first
      | exact True.intro
      | apply emit_view; exact Nat.le_trans (by assumption) le
      | apply And.intro
      | (intro p hp)

#print axioms induction_view

end LaverZ2.CompilerBounds
