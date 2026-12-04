import SearchLanguage
import Z2BM4.NativeCompleteness
import Z2BM4.Source.MinimumConsumer

namespace LaverZ2.Search
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT)
open Z2BM4.DiagramColumns (Num Real zero succ pair member pairAt)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicQuantified (readTy)
open CompilerBounds.Arithmetic (Guard exists_guard)

universe u
variable {M : Structure.{0,0,0,0} sig}

def slots {α : Type u} (z a b : α) : Nat → α
  | 0 => a
  | 1 => b
  | _+2 => z

abbrev zeroT {B F} : NT B F := .app (σ := sig) Func.zero .nil
abbrev succT (a : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons a .nil)
abbrev last {B F} : NT (N::B) F := .bvar .here
abbrev lift (a : NT B F) : NT (N::B) F := a.weakenBound N

def certAt (C : Pred) (a b : NT B F) := C.write (slots zeroT a b)
def Cert (C : Pred) (a b : Num M) := C.holds (slots (zero M) a b)
theorem cert_read (C : Pred) (a b : NT B F) (η : Env M B F) :
    (certAt C a b).satisfies η ↔ Cert C (a.eval η) (b.eval η) := by
  apply (C.read _ _).trans
  have e : (fun j => (slots zeroT a b j).eval η) = slots (zero M) (a.eval η) (b.eval η) := by
    funext j; cases j with | zero => rfl | succ j => cases j <;> rfl
  rw [e]; rfl

def exAt (cap : NT B F) (child : Formula sig (N::B) F) : Formula sig B F :=
  .existsE N (.conj (gate cap) child)
theorem ex_read (η : Env M B F) (cap : NT B F) (p : Formula sig (N::B) F) :
    (exAt cap p).satisfies η ↔ ∃ x, le x (cap.eval η) ∧ p.satisfies (η.pushBound x) :=
  exists_congr fun x => and_congr (gate_read η cap x) Iff.rfl

private abbrev truthRead := pinnedBody "Z2BM4.Source.IntrinsicArithmeticLeaves" / "Item1IntrinsicArithmeticLeaves.truthRead"

theorem ex_guard (m : Nat) (η : Env fullModel B F) (cap : NT B F) (p : Formula sig (N::B) F)
    (ar : Arithmetic p) (hb : cap.eval η ≤ m)
    (child : ∀ x : Nat, x ≤ m → Guard m (readTy p (η.pushBound x))) :
    Guard m (readTy (exAt cap p) η) := by
  apply exists_guard
  · intro x hx
    have g : Guard m (readTy (gate cap) (η.pushBound x)) := by
      apply le_guard; rw [Term.eval_weakenBound]; exact hb
    exact ⟨⟨g,child x hx,trivial⟩,trivial⟩
  · intro x hx
    have h := (truthRead _ (show Arithmetic (.conj (gate cap) p) from ⟨⟨rfl,rfl⟩,ar⟩) (η.pushBound x)).mp hx
    exact Nat.le_trans ((standard_le _ _).mp ((gate_read η cap x).mp h.1)) hb

def cutAt (C : Pred) : Nat → {B F : SortContext sig} → NT B F → NT B F → Formula sig B F
  | 0,_,_,_,_ => .truth
  | r+1,_,_,a,b => exAt b (.conj (certAt C (lift a) last) (cutAt C r last (lift b)))

def Cut (C : Pred) : Nat → Num M → Num M → Prop
  | 0,_,_ => True
  | r+1,a,b => ∃ c, le c b ∧ Cert C a c ∧ Cut C r c b

theorem cut_read (C : Pred) (r : Nat) (a b : NT B F) (η : Env M B F) :
    (cutAt C r a b).satisfies η ↔ Cut C r (a.eval η) (b.eval η) := by
  induction r generalizing B with
  | zero => exact Iff.rfl
  | succ r ih =>
    simp only [cutAt, Cut, ex_read, Formula.satisfies, cert_read, ih, lift, Term.eval_weakenBound]
    rfl

theorem cut_arithmetic (C : Pred) (r : Nat) (a b : NT B F) : Arithmetic (cutAt C r a b) := by
  induction r generalizing B with
  | zero => trivial
  | succ r ih => exact ⟨rfl,⟨rfl,rfl⟩,C.arithmetic _,ih _ _⟩

theorem cut_guard (C : Pred) (r m : Nat) (a b : NT B F) (η : Env fullModel B F)
    (ha : a.eval η ≤ m) (hb : b.eval η ≤ m) : Guard m (readTy (cutAt C r a b) η) := by
  induction r generalizing B with
  | zero => exact ⟨trivial,trivial⟩
  | succ r ih =>
    apply ex_guard m η b (.conj (certAt C (lift a) last) (cutAt C r last (lift b))) ⟨C.arithmetic _,cut_arithmetic ..⟩ hb
    intro x hx
    have ca : Guard m (readTy (certAt C (lift a) last) (η.pushBound x)) := by
      apply C.guard
      intro j; cases j with
      | zero => change (a.weakenBound N).eval (η.pushBound x) ≤ m; rw [Term.eval_weakenBound]; exact ha
      | succ j => cases j with | zero => exact hx | succ j => exact Nat.zero_le _
    have cb := ih last (lift b) (η.pushBound x) hx (by simpa only [lift,Term.eval_weakenBound] using hb)
    exact ⟨⟨ca,cb,trivial⟩,trivial⟩

def universal (C : Pred) : Sentence sig :=
  .forallE N (.existsE N (certAt C (.bvar (.there .here)) (.bvar .here)))

theorem universal_read (C : Pred) (M : Structure.{0,0,0,0} sig) :
    (universal C).TrueIn M ↔ ∀ a : Num M, ∃ b, Cert C a b :=
  forall_congr' fun _ => exists_congr fun _ => cert_read ..

abbrev leftTerm : NT [] [N,N] := .fvar .here
abbrev rightTerm : NT [] [N,N] := .fvar (.there .here)
def edgeFormula (C : Pred) (r : Nat) : OpenFormula sig [N,N] :=
  let y := leftTerm
  let x := rightTerm
  exAt y (exAt (lift y) (let n := lift last; let j := last
    Formula.conj (.equal (lift (lift x)) (pairAt n j))
      (.conj (.equal (lift (lift y)) (pairAt n (succT j))) (.neg (cutAt C r n j)))))

def Edge (C : Pred) (r : Nat) (y x : Num M) :=
  ∃ n, le n y ∧ ∃ j, le j y ∧ x=pair n j ∧ y=pair n (succ j) ∧ ¬ Cut C r n j

theorem edge_read (C : Pred) (r : Nat) (y x : Num M) :
    (edgeFormula C r).satisfies (Item1ArithmeticRoot.Order.endpoints (N := N) M y x) ↔ Edge C r y x := by
  simp only [edgeFormula,Edge,ex_read,Formula.satisfies,cut_read,lift,Term.eval_weakenBound]
  rfl

theorem edge_arithmetic (C : Pred) (r : Nat) : Arithmetic (edgeFormula C r) :=
  ⟨rfl,⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl,rfl,cut_arithmetic ..⟩

theorem edge_guard (C : Pred) (r m y x : Nat) (hy : y≤m) :
    Guard m (readTy (edgeFormula C r) (Item1ArithmeticRoot.Order.endpoints (N := N) fullModel y x)) := by
  let η := Item1ArithmeticRoot.Order.endpoints (N := N) fullModel y x
  unfold edgeFormula
  apply ex_guard
  · exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl,cut_arithmetic ..⟩
  · exact hy
  intro n hn
  apply ex_guard
  · exact ⟨rfl,rfl,cut_arithmetic ..⟩
  · rw [lift,Term.eval_weakenBound]; exact hy
  intro j hj
  have h := cut_guard C r m (lift (last (B := []))) last
    ((η.pushBound n).pushBound j) (by rw [lift,Term.eval_weakenBound]; exact hn) hj
  exact ⟨⟨trivial,⟨⟨trivial,⟨h,trivial⟩,trivial⟩,trivial⟩,trivial⟩,trivial⟩

private abbrev comm := pinnedBody "Z2BM4.Converse.DiagramPairing" / "Z2BM4.DiagramPairing.comm"

theorem le_trans (hM : Theory.Models M Z2) {a b c : Num M} : le a b → le b c → le a c := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨add i j,(Z2BM4.DiagramPairing.add_assoc hM _ _ _).symm.trans ((congrArg (fun x => add x j) hi).trans hj)⟩

theorem cut_mono (hM : Theory.Models M Z2) (C : Pred) (r : Nat) {a b d : Num M}
    (h : le b d) : Cut C r a b → Cut C r a d := by
  induction r generalizing a with
  | zero => exact id
  | succ r ih =>
    rintro ⟨c,hc,ok,tail⟩; exact ⟨c,le_trans hM hc h,ok,ih tail⟩

theorem cut_exists (hM : Theory.Models M Z2) (C : Pred) (total : ∀ a : Num M, ∃ b, Cert C a b)
    (r : Nat) (a : Num M) : ∃ J, Cut C r a J := by
  induction r generalizing a with
  | zero => exact ⟨a,trivial⟩
  | succ r ih =>
    obtain ⟨c,ok⟩ := total a
    obtain ⟨J,hJ⟩ := ih c
    exact ⟨add c J,c,⟨J,rfl⟩,ok,cut_mono hM C r ⟨c,comm hM J c⟩ hJ⟩

def fiberFormula : OpenFormula sig [N,N,N,S] :=
  let d : NT [] [N,N,N,S] := .fvar .here
  let n : NT [] [N,N,N,S] := .fvar (.there .here)
  let j : NT [] [N,N,N,S] := .fvar (.there (.there .here))
  let X : Z2BM4.DiagramFormula.ST [] [N,N,N,S] := .fvar (.there (.there (.there .here)))
  Z2BM4.DiagramColumns.columnAt X n (addT j d)

theorem minimal (hM : Theory.Models M Z2) (C : Pred) (total : ∀ a : Num M, ∃ b, Cert C a b)
    (r : Nat) (X : Real M) (nonempty : ∃ x, member x X) :
    ∃ x, member x X ∧ ∀ y, Edge C r y x → ¬member y X := by
  classical
  apply Classical.byContradiction
  intro noMin
  have next (x) (hx : member x X) : ∃ y, Edge C r y x ∧ member y X := by
    apply Classical.byContradiction
    intro none
    exact noMin ⟨x,hx,fun y edge found => none ⟨y,edge,found⟩⟩
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨_,⟨n,_,j,_,hxj,_,_⟩,_⟩ := next x hx
  have advance (k : Num M) (hk : member (pair n k) X) :
      member (pair n (succ k)) X ∧ ¬ Cut C r n k := by
    obtain ⟨y,⟨n',_,k',_,equal,hy,notYet⟩,found⟩ := next _ hk
    obtain ⟨rfl,rfl⟩ := Z2BM4.DiagramPairing.injective hM equal
    exact ⟨hy ▸ found,notYet⟩
  let η : Env M [] [N,N,S] := ((Env.empty.pushFree X).pushFree j).pushFree n
  have every := Z2BM4.DiagramColumns.inductionOnFormula hM fiberFormula η
    (fun d => member (pair n (add j d)) X) (fun _ => Iff.rfl)
    (by have e : add j (zero M)=j := hM _ .addZero j
        rw [e,←hxj]; exact hx)
    (fun d hd => by
      have e : add j (succ d) = succ (add j d) := hM _ .addSucc j d
      rw [e]; exact (advance _ hd).1)
  obtain ⟨J,stop⟩ := cut_exists hM C total r n
  exact (advance _ (every J)).2 (cut_mono hM C r ⟨j,comm hM J j⟩ stop)

noncomputable def minimumProof (C : Pred) (r : Nat) (proof : HilbertDerivation Z2 [] (universal C)) :
    HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence (edgeFormula C r)) :=
  Z2BM4.NativeCompleteness.derive fun M hM => by
    apply (Item1CounterexampleSource.satisfies_iff_minimumSentence ..).mp
    apply (Item1CounterexampleSource.satisfies_iff_minimal ..).mpr
    have total := (universal_read C M).mp (proof.sound hM Env.empty)
    intro X hX
    obtain ⟨x,hx,minx⟩ := minimal hM C total r X hX
    exact ⟨x,hx,fun y edge => minx y ((edge_read C r y x).mp edge)⟩

#print axioms minimumProof
end LaverZ2.Search
