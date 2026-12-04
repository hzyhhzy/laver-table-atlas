import ArithmeticBounds
import Z2BM4.Converse.DiagramPairing

/-! Bounded numerical tests in the actual language of the Hilbert calculus.
Only variables can bound a quantifier. Arithmetic terms in atomic equations
may be arbitrarily large. -/
namespace LaverZ2.Search
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N NT)
open Z2BM4.DiagramColumns (Num)
open Item1IntrinsicQuantified (readTy)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open LaverZ2.CompilerBounds.Arithmetic (Guard exists_guard)

universe u
variable {M : Structure.{0,0,0,u} sig}

def add (a b : Num M) : Num M := Z2BM4.DiagramPairing.add a b
def mul (a b : Num M) : Num M := M.funcInterp .mul (.cons a (.cons b .nil))
def le (a b : Num M) : Prop := ∃ d, add a d = b
def addT (a b : NT B F) : NT B F := .app (σ := sig) Func.add (.cons a (.cons b .nil))
def mulT (a b : NT B F) : NT B F := .app (σ := sig) Func.mul (.cons a (.cons b .nil))

def leAt (a b : NT B F) : Formula sig B F :=
  .existsE N (.equal (addT (a.weakenBound N) (.bvar .here)) (b.weakenBound N))

theorem le_read (η : Env M B F) (a b : NT B F) :
    (leAt a b).satisfies η ↔ le (a.eval η) (b.eval η) := by
  simp only [leAt, Formula.satisfies, addT, Term.eval, Arguments.eval, Term.eval_weakenBound]
  rfl

theorem standard_le (a b : Nat) : le (M := fullModel) a b ↔ a ≤ b :=
  ⟨fun ⟨d,e⟩ => show a ≤ b by change a+d=b at e; omega,
   fun h => ⟨b-a,show a+(b-a)=b by omega⟩⟩

theorem le_guard (η : Env fullModel B F) (a b : NT B F) (m : Nat)
    (bound : b.eval η ≤ m) : Guard m (readTy (leAt a b) η) := by
  apply exists_guard
  · intros; trivial
  · intro d eq
    change (addT (a.weakenBound N) (.bvar .here)).eval (η.pushBound d) =
      (b.weakenBound N).eval (η.pushBound d) at eq
    change (a.weakenBound N).eval (η.pushBound d) + d = _ at eq
    rw [Term.eval_weakenBound,Term.eval_weakenBound] at eq
    exact Nat.le_trans (eq ▸ Nat.le_add_left d (a.eval η)) bound

inductive Expr
  | var (i : Nat)
  | zero
  | succ (a : Expr)
  | add (a b : Expr)
  | mul (a b : Expr)

def update {α : Type u} (v : Nat → α) (i : Nat) (x : α) (j : Nat) :=
  if j=i then x else v j

def Expr.val (v : Nat → Num M) : Expr → Num M
  | .var i => v i
  | .zero => Z2BM4.DiagramColumns.zero M
  | .succ a => Z2BM4.DiagramColumns.succ (a.val v)
  | .add a b => Search.add (a.val v) (b.val v)
  | .mul a b => Search.mul (a.val v) (b.val v)

def Expr.write (e : Nat → NT B F) : Expr → NT B F
  | .var i => e i
  | .zero => .app (σ := sig) Func.zero .nil
  | .succ a => .app (σ := sig) Func.succ (.cons (a.write e) .nil)
  | .add a b => addT (a.write e) (b.write e)
  | .mul a b => mulT (a.write e) (b.write e)

theorem Expr.read (η : Env M B F) (e : Nat → NT B F) (t : Expr) :
    (t.write e).eval η = t.val (fun i => (e i).eval η) := by
  induction t with
  | var | zero => rfl
  | succ _ ih => exact congrArg Z2BM4.DiagramColumns.succ ih
  | add _ _ l r => change Search.add _ _ = Search.add _ _; rw [l,r]
  | mul _ _ l r => change Search.mul _ _ = Search.mul _ _; rw [l,r]

inductive Pred
  | eq (a b : Expr)
  | neg (p : Pred)
  | conj (p q : Pred)
  | imp (p q : Pred)
  | ex (i cap : Nat) (p : Pred)
  | all (i cap : Nat) (p : Pred)

def Pred.holds (v : Nat → Num M) : Pred → Prop
  | .eq a b => a.val v = b.val v
  | .neg p => ¬ p.holds v
  | .conj p q => p.holds v ∧ q.holds v
  | .imp p q => p.holds v → q.holds v
  | .ex i cap p => ∃ x, le x (v cap) ∧ p.holds (update v i x)
  | .all i cap p => ∀ x, le x (v cap) → p.holds (update v i x)

def enter (e : Nat → NT B F) (i : Nat) : Nat → NT (N::B) F :=
  update (fun j => (e j).weakenBound N) i (.bvar .here)
def gate (cap : NT B F) : Formula sig (N::B) F :=
  leAt (.bvar .here) (cap.weakenBound N)

def Pred.write (e : Nat → NT B F) : Pred → Formula sig B F
  | .eq a b => .equal (a.write e) (b.write e)
  | .neg p => .neg (p.write e)
  | .conj p q => .conj (p.write e) (q.write e)
  | .imp p q => .imp (p.write e) (q.write e)
  | .ex i cap p => .existsE N (.conj (gate (e cap)) (p.write (enter e i)))
  | .all i cap p => .forallE N (.imp (gate (e cap)) (p.write (enter e i)))

theorem enter_read (η : Env M B F) (e : Nat → NT B F) (i : Nat) (x : Num M) :
    (fun j => (enter e i j).eval (η.pushBound x)) = update (fun j => (e j).eval η) i x := by
  funext j
  by_cases h : j=i
  · subst j; simp only [enter,update]; rfl
  · simp only [enter,update,if_neg h,Term.eval_weakenBound]

theorem gate_read (η : Env M B F) (b : NT B F) (x : Num M) :
    (gate b).satisfies (η.pushBound x) ↔ le x (b.eval η) := by
  rw [gate,le_read,Term.eval_weakenBound]; rfl

theorem Pred.read (p : Pred) (e : Nat → NT B F) (η : Env M B F) :
    (p.write e).satisfies η ↔ p.holds (fun j => (e j).eval η) := by
  induction p generalizing B with
  | eq a b => simp only [Pred.write,Pred.holds,Formula.satisfies,Expr.read]
  | neg p ih => exact not_congr (ih e η)
  | conj p q hp hq => exact and_congr (hp e η) (hq e η)
  | imp p q hp hq => exact imp_congr (hp e η) (hq e η)
  | ex i cap p ih =>
    exact exists_congr fun x =>
      and_congr (gate_read η _ x) ((ih _ _).trans (by rw [enter_read]))
  | all i cap p ih =>
    exact forall_congr' fun x =>
      imp_congr (gate_read η _ x) ((ih _ _).trans (by rw [enter_read]))

theorem Pred.arithmetic (p : Pred) (e : Nat → NT B F) : Arithmetic (p.write e) := by
  induction p generalizing B with
  | eq => trivial
  | neg _ ih => exact ih _
  | conj _ _ l r | imp _ _ l r => exact ⟨l _,r _⟩
  | ex _ _ _ ih | all _ _ _ ih => exact ⟨rfl,⟨rfl,rfl⟩,ih _⟩

private abbrev truthRead := pinnedBody "Z2BM4.Source.IntrinsicArithmeticLeaves" / "Item1IntrinsicArithmeticLeaves.truthRead"

private theorem entered {m : Nat} {e : Nat → NT B F} {η : Env fullModel B F}
    (small : ∀ i, (e i).eval η ≤ m) (i x : Nat) (hx : x ≤ m) :
    ∀ j, (enter e i j).eval (η.pushBound x) ≤ m := by
    have h := enter_read η e i x
    intro j
    change (fun k => (enter e i k).eval (η.pushBound x)) j ≤ m
    rw [h]; unfold update; split <;> simp_all
private theorem capGuard {m : Nat} {e : Nat → NT B F} {η : Env fullModel B F}
    (small : ∀ i, (e i).eval η ≤ m) (cap x : Nat) :
    Guard m (readTy (gate (e cap)) (η.pushBound x)) := by
    apply le_guard
    rw [Term.eval_weakenBound]; exact small cap
theorem Pred.guard (m : Nat) (p : Pred) (e : Nat → NT B F)
    (η : Env fullModel B F) (small : ∀ i, (e i).eval η ≤ m) :
    Guard m (readTy (p.write e) η) := by
  induction p generalizing B with
  | eq => trivial
  | neg _ ih => exact ⟨ih _ _ small,trivial⟩
  | conj _ _ l r => exact ⟨⟨l _ _ small,r _ _ small,trivial⟩,trivial⟩
  | imp _ _ l r => exact ⟨l _ _ small,r _ _ small⟩
  | ex i cap p ih =>
    apply exists_guard
    · intro x hx; exact ⟨⟨capGuard small cap x,ih _ _ (entered small i x hx),trivial⟩,trivial⟩
    · intro x yes
      have h := (truthRead _ (show Arithmetic (.conj (gate (e cap)) (p.write (enter e i))) from
        ⟨⟨rfl,rfl⟩,p.arithmetic _⟩) (η.pushBound x)).mp yes
      exact Nat.le_trans ((standard_le _ _).mp ((gate_read η _ x).mp h.1)) (small cap)
  | all i cap p ih =>
    refine ⟨fun x hx => ⟨capGuard small cap x,ih _ _ (entered small i x hx)⟩,?_⟩
    intro x bad
    apply Classical.byContradiction
    intro large
    apply bad
    intro gateTrue
    have h := (truthRead (gate (e cap)) (show Arithmetic _ from ⟨rfl,rfl⟩) (η.pushBound x)).mp gateTrue
    exact (large (Nat.le_trans ((standard_le _ _).mp ((gate_read η _ x).mp h)) (small cap))).elim

end LaverZ2.Search
