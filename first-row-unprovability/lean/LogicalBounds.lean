import ArithmeticBounds
import TermBounds

namespace LaverZ2.CompilerBounds.Logical

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var Vars)
open Item1IntrinsicQuantified (Code Tag kont read)
open Item1IntrinsicPropositional (Checked)
open LaverZ2.CompilerBounds.Arithmetic (PlainView lower_view)

private abbrev checkedCode := pinnedBody "Z2BM4.Source.IntrinsicQuantifiedProof" / "Item1IntrinsicQuantifiedProof.emitChecked"
private abbrev checkedRows := pinnedBody "Z2BM4.Source.IntrinsicQuantifiedProof" / "Item1IntrinsicQuantifiedProof.checkRows"

theorem view_rename_refs {m b V Γ Δ d} (c : Code fullModel V Γ d) (h : PlainView m b c)
    (ren : Vars Δ Γ) : PlainView m b (c.rename ren) := by
  induction c generalizing Δ with
  | call => exact h
  | alloc _ _ _ _ _ body after => exact ⟨h.1,after h.2 _⟩

private theorem checked_view {F} (η : Env fullModel [] F) {V Γ q} (c : Checked Γ q) (d : Nat)
    (fuel : q.bound ≤ d) (cap : checkedRows c ≤ V) (m : Nat) :
    PlainView m m (checkedCode η c d fuel cap) := by
  induction c generalizing d with
  | absurd | jump1 | jump2 => trivial
  | save1 n b hn hb | save2 n b hn hb =>
    cases d with
    | zero => simp [Item1OpenCommandSyntax.Cmd.bound] at fuel
    | succ d => exact ⟨fun _ _ => hb _ _ _,hn _ _ _⟩

private theorem proposition_view {F} {a : OpenFormula sig F} (ax : HilbertBaseAxiom sig a)
    {template} (found : Item1IntrinsicPropositional.template ax = some template) (η : Env fullModel [] F)
    {V d} (cap : (Item1IntrinsicQuantifiedProof.proposition ax found).bound ≤ V)
    (fuel : (Item1IntrinsicQuantifiedProof.proposition ax found).bound ≤ d)
    {Γ} (k : Var Γ (kont (read a η))) (m : Nat) :
    PlainView m m ((Item1IntrinsicQuantifiedProof.proposition ax found).emit fullModel η V d cap fuel k) := by
  unfold Item1IntrinsicQuantifiedProof.proposition
  dsimp only
  apply view_rename_refs
  apply checked_view

def leafPoly {F} {a : OpenFormula sig F} : HilbertBaseAxiom sig a → NatPolynomial
  | .forall_specialization _ _ t | .exists_introduction _ _ t => .add .input (termPoly t)
  | _ => .input

private theorem enlarged {F m} {η : Env fullModel [] F} (bound : AssignmentBound m η)
    {s} (v : OpenTerm sig F s) : ObjectBound (m + (termPoly v).atNat m) s (v.eval η) := by
  have small := term_bound bound v
  cases s with
  | num => exact Nat.le_trans small (Nat.le_add_left _ _)
  | set => exact fun j e => Nat.le_trans (small j e) (Nat.le_add_left _ _)

private noncomputable abbrev eqSub := pinnedBody "Z2BM4.Source.IntrinsicLogical" / "Item1IntrinsicLogical.equalitySub"
private abbrev req := pinnedBody "Z2BM4.Source.IntrinsicLogical" / "Item1IntrinsicLogical.bound"

private theorem bothBranches {α : Sort _} {p : Prop} {dec : Decidable p} {t : p → α} {e : ¬p → α}
    {P : α → Prop} (yes : ∀ h, P (t h)) (no : ∀ h, P (e h)) : P (@dite α p dec t e) := by
  cases dec with
  | isTrue h => exact yes h
  | isFalse h => exact no h

private theorem equality_view {s r} (a : fullModel.Carrier s → Item1IntrinsicQuantified.Ty fullModel r)
    (x y : fullModel.Carrier s) {Γ V d} (cap : req r 0 ≤ V) (fuel : req r 0 ≤ d) (k : Var Γ _) (m : Nat) :
    PlainView m m (eqSub a x y cap fuel k) := by
  classical
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
  | succ d =>
    constructor
    · intro p _
      change PlainView m m (if _ : x = y then _ else _)
      apply bothBranches (P := fun c => PlainView m m c) (p := x = y)
      · intro eq; subst y; exact ⟨fun _ _ => True.intro,True.intro⟩
      · intro _; exact True.intro
    · exact True.intro

local macro "walk" : tactic => `(tactic|
  repeat' first | exact True.intro | assumption | apply And.intro | intro)

private theorem remaining_view {F} {a : OpenFormula sig F} (ax : HilbertBaseAxiom sig a)
    (other : Item1PeirceSource.propositional ax = false) (η : Env fullModel [] F) {V d}
    (cap : (Item1IntrinsicLogical.logical ax other).bound ≤ V)
    (fuel : (Item1IntrinsicLogical.logical ax other).bound ≤ d) {Γ} (k : Var Γ (kont (read a η)))
    (m : Nat) (env : AssignmentBound m η) :
    PlainView ((leafPoly ax).atNat m) ((leafPoly ax).atNat m)
      ((Item1IntrinsicLogical.logical ax other).emit fullModel η V d cap fuel k) := by
  cases ax <;> try contradiction
  case equality_substitution => exact equality_view _ _ _ cap fuel _ _
  case forall_specialization s a v =>
    have small := enlarged env v
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ d => cases s <;> walk
  case exists_introduction s a v =>
    have small := enlarged env v
    cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ d => cases s <;> walk
  case forall_distribution s a c => cases s <;> cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ _ => exact ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ hx =>
        ⟨fun _ _ => ⟨fun _ _ => True.intro,hx⟩,hx⟩,True.intro⟩,True.intro⟩,True.intro⟩
  case exists_elimination s a c => cases s <;> cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ _ => walk
  case equality_reflexivity s v => cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ _ => exact ⟨fun p _ => (p.down rfl).elim,True.intro⟩
  all_goals cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ _ => walk

private noncomputable abbrev wrap := pinnedBody "Z2BM4.Source.IntrinsicSevenLeaves" / "Item1IntrinsicSevenLeaves.fromProducer"

theorem logical_tame {F} {a : OpenFormula sig F} (ax : HilbertBaseAxiom sig a)
    (H : Item1IntrinsicSevenCompiler.Hypotheses fullModel F) :
    ∃ p : Item1IntrinsicSevenCompiler.Producer fullModel a, Tame (p.openIn H) := by
  cases found : Item1IntrinsicPropositional.template ax with
  | some q =>
    let p := wrap (I := fullModel) (Item1IntrinsicQuantifiedProof.proposition ax found)
      (fun η V d cap fuel => Item1IntrinsicQuantifiedProof.regularProposition ax found η V d cap fuel _)
    refine ⟨p,.input,?_⟩
    intro η V d cap fuel Γ refs k m env
    apply lower_view
    exact proposition_view ax found η cap fuel _ m
  | none =>
    have other : Item1PeirceSource.propositional ax = false := by cases ax <;> first | rfl | cases found
    let p := wrap (I := fullModel) (Item1IntrinsicLogical.logical ax other)
      (fun η V d cap fuel => Item1IntrinsicLogical.regularLogical ax other η V d cap fuel _)
    refine ⟨p,leafPoly ax,?_⟩
    intro η V d cap fuel Γ refs k m env
    have larger : m ≤ (leafPoly ax).atNat m := by cases ax <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
    apply view_mono larger (Nat.le_refl _)
    apply lower_view
    exact remaining_view ax other η cap fuel _ m env

#print axioms logical_tame

end LaverZ2.CompilerBounds.Logical
