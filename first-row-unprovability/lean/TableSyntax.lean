import Residues
import FiniteSearch

/-! A certificate consists of a doubling list and a flattened multiplication
table. The test checks the two Laver equations and a nonzero first-row entry.
The two lists use the ordinary Gödel beta function. -/
namespace LaverZ2.TableSyntax
open LaverZ2.Search
open Item1SchemaChallenge
open Expr (var)

def allLt (i b : Nat) (p : Pred) : Pred :=
  .all i b (.imp (.neg (.eq (.var i) (.var b))) p)
def look (b c : Nat) (i : Expr) (out : Nat) (p : Pred) : Pred :=
  .ex out b (.conj (digit b c i (.var out)) p)

theorem allLt_read (e : Nat → Nat) (i b : Nat) (p : Pred) (diff : b≠i) :
    H e (allLt i b p) ↔ ∀ x<e b, H (update e i x) p := by
  change (∀ x, le (M := fullModel) x (e b) → update e i x i ≠ update e i x b →
    H (update e i x) p) ↔ _
  simp only [standard_le,update,if_neg diff,ite_true]
  constructor
  · intro h x hx; exact h x (by omega) (by omega)
  · intro h x hx ne; exact h x (by omega)

theorem look_read (e : Nat → Nat) (b c : Nat) (i : Expr) (out : Nat) (p : Pred)
    (hb : b≠out) (hc : c≠out) (hi : i.bound≤out) :
    H e (look b c i out p) ↔ H (update e out (raw (e b) (e c) (V e i))) p := by
  change (∃ x, le (M := fullModel) x (e b) ∧ H (update e out x) (digit b c i (.var out)) ∧ _) ↔ _
  simp only [standard_le,digit_read,stable e _ i hi]
  change (∃ x≤e b, raw (update e out x b) (update e out x c) (V e i)= update e out x out ∧ _) ↔ _
  simp only [update,if_neg hb,if_neg hc]
  exact ⟨fun ⟨_,_,eq,ok⟩ => eq ▸ ok,fun ok => ⟨_,raw_le ..,rfl,ok⟩⟩

def index (a b : Expr) : Expr := .add (.mul a (.var 3)) b
abbrev one : Expr := .succ .zero
def Powers (k m s t b c : Nat) : Prop :=
  raw b c 0=1 ∧ raw b c m=s ∧ raw b c k=t ∧
    ∀ i<m, raw b c (i+1)=raw b c i+raw b c i
def cell (b c s a d : Nat) := raw b c (a*s+d)
def Laws (s b c : Nat) : Prop :=
  (∀ a<s, ∀ d<s, cell b c s a d<s) ∧
  (∀ a<s, (a+1=s → cell b c s a 1=0) ∧ (a+1≠s → cell b c s a 1=a+1)) ∧
  (∀ a<s, ∀ d<s, ∀ f<s,
    cell b c s a (cell b c s d f)=cell b c s (cell b c s a d) (cell b c s a f))

def doublesThrough (bound : Nat) : Pred :=
  allLt 9 bound (look 5 6 (.var 9) 12 (digit 5 6 (.succ (.var 9)) (.add (.var 12) (.var 12))))
def powersTest : Pred :=
  .conj (digit 5 6 .zero one) <| .conj (digit 5 6 (.var 2) (.var 3)) <|
  .conj (digit 5 6 (.var 0) (.var 4)) <|
  doublesThrough 2

def closedTest : Pred :=
  allLt 9 3 (allLt 10 3 (look 7 8 (index (.var 9) (.var 10)) 12 (ltVar (.var 12) 3)))

def oneTest : Pred :=
  let a := Expr.var 9
  let wrap := Pred.eq (.succ a) (.var 3)
  allLt 9 3 (.conj (.imp wrap (digit 7 8 (index a one) .zero))
    (.imp (.neg wrap) (digit 7 8 (index a one) (.succ a))))

def ldTest : Pred :=
  let a := Expr.var 9
  let b := Expr.var 10
  let c := Expr.var 11
  allLt 9 3 <| allLt 10 3 <| allLt 11 3 <|
  look 7 8 (index b c) 12 <| look 7 8 (index a b) 13 <| look 7 8 (index a c) 14 <|
  look 7 8 (index a (.var 12)) 15 <| digit 7 8 (index (.var 13) (.var 14)) (.var 15)

private theorem eq_read (e : Nat → Nat) (a b : Expr) : H e (.eq a b) ↔ V e a = V e b := Iff.rfl
private theorem and_read (e : Nat → Nat) (p q : Pred) : H e (.conj p q) ↔ H e p ∧ H e q := Iff.rfl
private theorem imp_read (e : Nat → Nat) (p q : Pred) : H e (.imp p q) ↔ (H e p → H e q) := Iff.rfl
private theorem neg_read (e : Nat → Nat) (p : Pred) : H e (.neg p) ↔ ¬H e p := Iff.rfl
private theorem ex_read (e : Nat → Nat) (i b : Nat) (p : Pred) :
    H e (.ex i b p) ↔ ∃ x≤e b, H (update e i x) p :=
  exists_congr fun _ => and_congr (standard_le ..) Iff.rfl
private theorem vvar (e : Nat → Nat) (i : Nat) : V e (.var i) = e i := rfl
private theorem vzero (e : Nat → Nat) : V e .zero=0 := rfl
private theorem vsucc (e : Nat → Nat) (a : Expr) : V e (.succ a)=V e a+1 := rfl
private theorem vadd (e : Nat → Nat) (a b : Expr) : V e (.add a b)=V e a+V e b := rfl
private theorem vidx (e : Nat → Nat) (a b : Expr) : V e (index a b)=V e a * e 3 + V e b := rfl

local macro "readTests" : tactic => `(tactic|
  simp (disch := decide) [and_read,imp_read,neg_read,eq_read,allLt_read,look_read,
    digit_read,lt_read,vidx,one,vvar,vzero,vsucc,vadd,update,cell])

theorem powers_read (e : Nat → Nat) : H e powersTest ↔ Powers (e 0) (e 2) (e 3) (e 4) (e 5) (e 6) := by
  unfold powersTest doublesThrough Powers; readTests
theorem input_doubles_read (e : Nat → Nat) : H e (doublesThrough 0) ↔
    ∀ i<e 0, raw (e 5) (e 6) (i+1)=raw (e 5) (e 6) i+raw (e 5) (e 6) i := by
  unfold doublesThrough; readTests
theorem closed_read (e : Nat → Nat) : H e closedTest ↔
    ∀ a<e 3, ∀ b<e 3, cell (e 7) (e 8) (e 3) a b < e 3 := by
  unfold closedTest; readTests
theorem one_read (e : Nat → Nat) : H e oneTest ↔ ∀ a<e 3,
    (a+1=e 3 → cell (e 7) (e 8) (e 3) a 1=0) ∧ (a+1≠e 3 → cell (e 7) (e 8) (e 3) a 1=a+1) := by
  unfold oneTest; readTests
theorem ld_read (e : Nat → Nat) : H e ldTest ↔ ∀ a<e 3, ∀ b<e 3, ∀ c<e 3,
    let f := cell (e 7) (e 8) (e 3)
    f a (f b c)=f (f a b) (f a c) := by
  unfold ldTest; readTests
  constructor <;> intro h a ha b hb c hc <;> exact (h a ha b hb c hc).symm

/-- Slots 0,1 are the exponent and the certificate budget. Slots 2–8 hold the
table order, size, probed column, and the two pairs of beta parameters. -/
def withTable (range query : Pred) : Pred :=
  .ex 2 1 <| .ex 3 1 <| .ex 4 1 <| .ex 5 1 <| .ex 6 1 <| .ex 7 1 <| .ex 8 1 <|
  .conj range <| .conj powersTest <|
  .conj closedTest <| .conj oneTest <| .conj ldTest query

def test := withTable (ltVar (.var 0) 2) (.neg (digit 7 8 (index one (.var 4)) .zero))

/-- The literal positive first zero. When p equals the table size, column
zero is its representative in the residue convention. -/
def periodQuery (threshold : Pred) : Pred :=
  let p := Expr.var 16
  let wrap := Pred.eq p (.var 3)
  .ex 16 3 <| .conj threshold <|
    .conj (.imp wrap (digit 7 8 (index one .zero) .zero)) <|
    .conj (.imp (.neg wrap) (digit 7 8 (index one p) .zero)) <|
    allLt 9 16 (.imp (.neg (.eq (.var 9) .zero)) (.neg (digit 7 8 (index one (.var 9)) .zero)))

def periodTest := withTable (ltVar (.var 0) 2) (periodQuery (ltVar (.var 4) 16))
/-- The literal non-strict sentence searches every positive table order, with
no comparison between k and m. The doubling list is verified up to both. -/
def periodAtLeastTest := withTable (.conj (ltVar .zero 2) (doublesThrough 0))
  (periodQuery (.neg (ltVar (.var 16) 4)))

def FirstPeriod (compare : Nat → Nat → Prop) (s b c t : Nat) : Prop :=
  ∃ p≤s, compare t p ∧ (p=s → cell b c s 1 0=0) ∧ (p≠s → cell b c s 1 p=0) ∧
    ∀ i<p, i≠0 → cell b c s 1 i≠0

theorem period_read (e : Nat → Nat) : H e (periodQuery (ltVar (.var 4) 16)) ↔
    FirstPeriod (·<·) (e 3) (e 7) (e 8) (e 4) := by
  unfold periodQuery FirstPeriod
  simp (disch := decide) [ex_read,and_read,imp_read,neg_read,eq_read,allLt_read,lt_read,
    digit_read,vidx,one,vvar,vzero,vsucc,update,cell]

theorem period_at_least_read (e : Nat → Nat) : H e (periodQuery (.neg (ltVar (.var 16) 4))) ↔
    FirstPeriod (·≤·) (e 3) (e 7) (e 8) (e 4) := by
  unfold periodQuery FirstPeriod
  simp (disch := decide) [ex_read,and_read,imp_read,neg_read,eq_read,allLt_read,lt_read,
    digit_read,vidx,one,vvar,vzero,vsucc,update,cell]

def Certificate (k cap : Nat) : Prop :=
  ∃ m≤cap, ∃ s≤cap, ∃ t≤cap, ∃ pb≤cap, ∃ pc≤cap, ∃ b≤cap, ∃ c≤cap,
    k<m ∧ Powers k m s t pb pc ∧ Laws s b c ∧ cell b c s 1 t≠0

theorem read_certificate (k cap : Nat) : Cert (M := fullModel) test k cap ↔ Certificate k cap := by
  change H (slots 0 k cap) test ↔ _
  unfold test withTable Certificate Laws
  simp (disch := decide) [ex_read,and_read,neg_read,lt_read,powers_read,closed_read,one_read,ld_read,
    digit_read,vidx,one,vvar,vzero,vsucc,update,slots,cell,and_assoc]

def PeriodWitness (compare : Nat → Nat → Prop) (k cap : Nat) : Prop :=
  ∃ m≤cap, ∃ s≤cap, ∃ t≤cap, ∃ pb≤cap, ∃ pc≤cap, ∃ b≤cap, ∃ c≤cap,
    k<m ∧ Powers k m s t pb pc ∧ Laws s b c ∧ FirstPeriod compare s b c t

theorem read_period_witness (k cap : Nat) :
    Cert (M := fullModel) periodTest k cap ↔ PeriodWitness (·<·) k cap := by
  change H (slots 0 k cap) periodTest ↔ _
  unfold periodTest withTable PeriodWitness Laws
  simp (disch := decide) [ex_read,and_read,lt_read,powers_read,closed_read,one_read,ld_read,
    period_read,vvar,update,slots,and_assoc]

theorem read_weak_period_witness (k cap : Nat) :
    Cert (M := fullModel) periodAtLeastTest k cap ↔
    ∃ m≤cap, ∃ s≤cap, ∃ t≤cap, ∃ pb≤cap, ∃ pc≤cap, ∃ b≤cap, ∃ c≤cap,
      0<m ∧ (∀ i<k, raw pb pc (i+1)=raw pb pc i+raw pb pc i) ∧
      Powers k m s t pb pc ∧ Laws s b c ∧ FirstPeriod (·≤·) s b c t := by
  change H (slots 0 k cap) periodAtLeastTest ↔ _
  unfold periodAtLeastTest withTable Laws
  simp (disch := decide) [ex_read,and_read,lt_read,powers_read,closed_read,one_read,ld_read,
    period_at_least_read,input_doubles_read,vzero,update,slots,and_assoc]

theorem powers_prefix {k m s t b c} (h : Powers k m s t b c) (i : Nat) (lim : i≤m) :
    raw b c i=2^i := by
  induction i with
  | zero => exact h.1
  | succ i ih =>
    rw [h.2.2.2 i (by omega),ih (by omega),Nat.pow_succ]; omega

theorem powers_correct {k m s t b c} (h : Powers k m s t b c) (hk : k≤m) : s=2^m ∧ t=2^k := by
  exact ⟨h.2.1 ▸ powers_prefix h m (Nat.le_refl _), h.2.2.1 ▸ powers_prefix h k hk⟩

#print axioms read_certificate
end LaverZ2.TableSyntax
