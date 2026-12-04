import StoredBounds
import HilbertBounds
import PinnedBody
import Z2BM4.Source.IntrinsicSevenLeaves

namespace LaverZ2.CompilerBounds.Arithmetic

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (Ty Param Code)
open Item1IntrinsicArithmeticLeaves (Pure truth signed limit)
open Item1IntrinsicRegular (Regular base)
open Item1IntrinsicCode (Var)

def PlainView (m b : Nat) {V : Nat} : {Γ : List (Item1IntrinsicQuantified.Tag fullModel)} → {d : Nat} → Code fullModel V Γ d → Prop
  | _,_,@Code.call _ _ _ _ t _ _ p _ => ArgBound b (base t) p
  | _,_,@Code.alloc _ _ _ _ t _ _ _ _ _ body rest =>
    (∀ p, ArgBound m (base t) p → PlainView m b (body p)) ∧ PlainView m b rest

theorem lower_view {m b V Γ d} (c : Code fullModel V Γ d) (ok : Regular c)
    (h : PlainView m b c) {Θ : List (Item1IntrinsicDescriptor.Tag fullModel)}
    (bind : ∀ {a}, Var Γ a → Var Θ (base a)) :
    View m b (Item1IntrinsicSevenLeaves.lower c ok bind).1 := by
  induction c generalizing Θ with
  | call => exact h
  | alloc _ _ _ body rest left right =>
    exact ⟨fun p small => left p (ok.2.1 p) (h.1 p small) _,right ok.2.2 h.2 _⟩

def ObjBound (b : Nat) : (s : sig.SortSymbol) → fullModel.Carrier s → Prop
  | .num, n => n ≤ b
  | .set, X => NameBound b X

/-- A counterexample to a universal, if the arithmetic emitter has to
choose one, fits in the bound, even for the original classical choice. -/
def Guard (b : Nat) : {r : Nat} → Ty fullModel r → Prop
  | _,.bot | _,.eqv .. | _,.mem .. => True
  | _,.kont a => Guard b a
  | _,.proc a c => Guard b a ∧ Guard b c
  | _,.all s a => (∀ x, ObjBound b s x → Guard b (a x)) ∧ (∀ x, ¬truth (a x) → ObjBound b s x)

structure SignedSmall {r : Nat} (b : Nat) (t : Ty fullModel r) (pure : Pure t) : Prop where
  pos : ∀ (yes : truth t) {Γ : List (Item1IntrinsicQuantified.Tag fullModel)} {V d} (cap : limit r ≤ V) (room : limit r ≤ d)
    (k : Var Γ (Item1IntrinsicQuantified.kont ⟨r,t⟩)), PlainView b b ((signed t pure).positive yes cap room k)
  neg : ∀ (no : ¬truth t) {Γ : List (Item1IntrinsicQuantified.Tag fullModel)} {V d} (cap : limit r ≤ V) (room : limit r ≤ d)
    (f : Var Γ ⟨r,t⟩), PlainView b b ((signed t pure).negative no cap room f)

private theorem obj_arg (b : Nat) (s : sig.SortSymbol) {r} (a : fullModel.Carrier s → Ty fullModel r)
    (x : fullModel.Carrier s) : ArgBound b (base ⟨_,.all s a⟩) x ↔ ObjBound b s x := by cases s <;> rfl

theorem signed_small (b : Nat) {r} (t : Ty fullModel r) (pure : Pure t) (guard : Guard b t) :
    SignedSmall b t pure := by
  classical
  induction t with
  | bot =>
    constructor
    · intro impossible; exact impossible.elim
    · intros; trivial
  | mem => exact pure.elim
  | eqv x y =>
    constructor
    · intro yes Γ V d cap room k
      cases d with
      | zero => simp [limit] at room
      | succ d =>
        constructor
        · intro different _; exact (different.down yes).elim
        · trivial
    · intros; trivial
  | kont a ih =>
    have old := ih pure guard
    constructor
    · intro deny Γ V d cap room k
      cases d with
      | zero => simp [limit] at room
      | succ d => exact ⟨fun _ _ => old.neg deny _ _ _, trivial⟩
    · intro deny Γ V d cap room f
      exact old.pos (Classical.byContradiction deny) _ _ _
  | proc a c left right =>
    have L := left pure.1 guard.1
    have R := right pure.2 guard.2
    constructor
    · intro yes Γ V d cap room k
      cases d with
      | zero => simp [limit] at room
      | succ d =>
        constructor
        · intro p _
          change PlainView b b (Subtype.val (if h : truth a then _ else _))
          split
          · rename_i h; exact R.pos (yes h) _ _ _
          · rename_i h; exact L.neg h _ _ _
        · trivial
    · intro no Γ V d cap room f
      cases d with
      | zero => simp [limit] at room
      | succ d =>
        constructor
        · intro _ _
          exact ⟨fun _ _ => R.neg (fun hc => no (fun _ => hc)) _ _ _, trivial⟩
        · exact L.pos (Classical.byContradiction (fun den => no (fun h => (den h).elim))) _ _ _
  | @all s r a ih =>
    constructor
    · intro each Γ V d cap room k
      cases d with
      | zero => simp [limit] at room
      | succ d =>
        constructor
        · intro x bound
          exact (ih x (pure x) (guard.1 x ((obj_arg b s a x).1 bound))).pos (each x) _ _ _
        · trivial
    · intro no Γ V d cap room f
      let x := (Classical.not_forall.mp no).choose
      have bad := (Classical.not_forall.mp no).choose_spec
      have small := guard.2 x bad
      cases d with
      | zero => simp [limit] at room
      | succ d =>
        exact ⟨fun _ _ => (ih x (pure x) (guard.1 x small)).neg bad _ _ _, (obj_arg b s a x).2 small⟩

#print axioms signed_small

open YesMetaZFC.Logic
open Item1IntrinsicQuantified (readTy rank N)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

private abbrev truthRead := pinnedBody "Z2BM4.Source.IntrinsicArithmeticLeaves" / "Item1IntrinsicArithmeticLeaves.truthRead"

theorem positive_guard {B F} (a : Formula sig B F) (arith : Arithmetic a) (η : Env fullModel B F)
    (yes : a.satisfies η) {V d} (cap : limit (rank a) ≤ V) (room : limit (rank a) ≤ d) {Γ}
    (k : Var Γ (base (Item1IntrinsicQuantified.kont (Item1IntrinsicQuantified.read a η))))
    (b : Nat) (guard : Guard b (readTy a η)) :
    View b b (Item1IntrinsicSevenLeaves.arithmeticPositive a arith η yes cap room k).1 := by
  apply lower_view
  exact (signed_small b _ _ guard).pos _ _ _ _

def HasNoBinder : {r : Nat} → Ty fullModel r → Prop
  | _,.all .. => False
  | _,.bot | _,.mem .. | _,.eqv .. => True
  | _,.kont a => HasNoBinder a
  | _,.proc a c => HasNoBinder a ∧ HasNoBinder c

theorem noBinder_guard {r} (t : Ty fullModel r) (qf : HasNoBinder t) (b : Nat) : Guard b t := by
  induction t with
  | bot | mem | eqv => trivial
  | kont _ ih => exact ih qf
  | proc _ _ l r => exact ⟨l qf.1,r qf.2⟩
  | all => exact qf.elim

def Universal : {r : Nat} → Ty fullModel r → Prop
  | _, .all _ a => ∀ x, Universal (a x)
  | _, .bot | _, .mem .. | _, .eqv .. => True
  | _, .kont a => HasNoBinder a
  | _, .proc a c => HasNoBinder a ∧ HasNoBinder c

theorem true_universal_guard {r} (t : Ty fullModel r) (form : Universal t) (holds : truth t) (b : Nat) :
    Guard b t := by
  induction t with
  | bot | eqv | mem => trivial
  | kont a _ => exact noBinder_guard a form b
  | proc a c _ _ => exact ⟨noBinder_guard a form.1 b,noBinder_guard c form.2 b⟩
  | all s a ih => exact ⟨fun x _ => ih x (form x) (holds x), fun x bad => (bad (holds x)).elim⟩

private abbrev AtAx (b : Nat) {a : Sentence sig} (_ : Z2 a) := Guard b (readTy a (Env.empty (M := fullModel)))

private theorem universal_ax {a : Sentence sig} (ax : Z2 a) (arith : Arithmetic a)
    (form : Universal (readTy a (Env.empty (M := fullModel)))) (b : Nat) : AtAx b ax :=
  true_universal_guard _ form ((truthRead a arith _).2 (fullModel_models a ax)) b

private theorem predecessor_guard (b : Nat) : AtAx b .predecessor := by
  have holds := (truthRead _ Item1IntrinsicArithmeticLeaves.peano.2.2.1 (Env.empty (M := fullModel))).2
    (fullModel_models _ .predecessor)
  refine ⟨?_,fun x bad => (bad (holds x)).elim⟩
  intro x hx
  have hxb : x ≤ b := hx
  have guardAll : Guard b (Ty.all N (fun y : Nat => Ty.proc (Ty.eqv (s := N) x (y+1)) Ty.bot)) := by
    refine ⟨fun _ _ => ⟨trivial,trivial⟩,?_⟩
    intro y violation
    have eq : x = y+1 := Classical.byContradiction violation
    change y ≤ b
    exact Nat.le_trans (by rw [eq]; exact Nat.le_succ y) hxb
  exact ⟨⟨trivial,trivial⟩,⟨⟨⟨guardAll,trivial⟩,trivial⟩,trivial⟩⟩

theorem peano_guards (b : Nat) : AtAx b .nonzero ∧ AtAx b .injective ∧ AtAx b .predecessor ∧
    AtAx b .addZero ∧ AtAx b .addSucc ∧ AtAx b .mulZero ∧ AtAx b .mulSucc := by
  obtain ⟨nz,inj,_,az,asuc,mz,msuc⟩ := Item1IntrinsicArithmeticLeaves.peano
  exact ⟨universal_ax _ nz (fun _ => ⟨trivial,trivial⟩) b,
    universal_ax _ inj (fun _ _ => ⟨trivial,trivial⟩) b,predecessor_guard b,
    universal_ax _ az (fun _ => True.intro) b,universal_ax _ asuc (fun _ _ => True.intro) b,
    universal_ax _ mz (fun _ => True.intro) b,universal_ax _ msuc (fun _ _ => True.intro) b⟩

theorem arithmetic_axiom_view {F : SortContext sig} {a : Sentence sig} (ax : Z2 a) (ok : Arithmetic a)
    (small : ∀ b, AtAx b ax) (H : Item1IntrinsicSevenCompiler.Hypotheses fullModel F) :
    OpenView ((Item1IntrinsicSevenLeaves.arithmetic ax ok).openIn H) id := by
  intro η V d cap fuel Γ refs k m env
  apply lower_view
  exact (signed_small m _ _ (small m)).pos _ _ _ _

/-- A positive existential tuple can be handled by induction over its binders.
Full proof search or an unbounded choice of tuple components is unnecessary
when every satisfying extension of the prefix fits in the input bound. -/
theorem exists_guard (b : Nat) {r} (a : Nat → Ty fullModel r)
    (children : ∀ x ≤ b, Guard b (a x)) (fits : ∀ x, truth (a x) → x ≤ b) :
    Guard b (Item1IntrinsicQuantified.exist N r a).2 := by
  refine ⟨⟨fun x hx => ⟨children x hx,trivial⟩,fun x bad => fits x (Classical.byContradiction bad)⟩,trivial⟩

#print axioms positive_guard
#print axioms peano_guards
#print axioms arithmetic_axiom_view

end LaverZ2.CompilerBounds.Arithmetic
