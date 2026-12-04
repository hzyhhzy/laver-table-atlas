import LinkedBounds
import Fidelity
import Z2BM4.Source.IntrinsicSourceRanking

namespace LaverZ2.Runtime

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicDescriptor (Code)
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicQuantified (S)
open Item1IntrinsicLinkedExecution (Linked Answer fetch Run)
open Item1IntrinsicReceiptHistory (advanceHistory EnvSeen replies)
open Item1IntrinsicSourceRanking (Descending advanceRun)
open Item1IntrinsicTokenOrigin (External)
open LaverZ2.PhysicalBounds

theorem raw_block {K a b} (path : LaverZ2.RouteBounds.RawPath K a b) :
    LaverZ2Shared.Block K a.raw b.raw := by
  induction path with
  | one a i ne hi =>
    rw [ValidArray.raw_expand,LaverZ2.Fidelity.expand_eq]
    exact LaverZ2Shared.Block.one a.raw i ne hi
  | thenDo _ _ h₁ h₂ => exact .trans h₁ h₂

def reversePrefix (a : Nat → Nat) : Nat → List Nat
  | 0 => []
  | t+1 => a t :: reversePrefix a t

private theorem previous_member {a : Nat → Nat} {v t : Nat} (h : v ∈ reversePrefix a t) :
    ∃ i < t, v = a i := by
  induction t with
  | zero => cases h
  | succ t ih =>
    rcases List.mem_cons.mp h with here | rest
    · exact ⟨t,Nat.lt_succ_self _,here⟩
    · obtain ⟨i,hi,e⟩ := ih rest
      exact ⟨i,by omega,e⟩

private theorem prefix_chain {R : Nat → Nat → Prop} {a : Nat → Nat} {L : Nat}
    (adj : ∀ i, i+1 < L → R (a (i+1)) (a i)) :
    ∀ t, t ≤ L → Descending R (reversePrefix a t)
  | 0,_ | 1,_ => True.intro
  | t+2,ht => ⟨adj t (by omega),prefix_chain adj (t+1) (by omega)⟩

private theorem logged_answer {V Γ d z} (c : Code fullModel V Γ d) (a : Answer c) (log : List Nat)
    (bound : ∀ v ∈ advanceHistory c a log, v ≤ z) : BoundedAnswer z c a := by
  cases c with
  | first => exact bound _ List.mem_cons_self
  | next => exact bound _ List.mem_cons_self
  | call | alloc | allocBatch | fresh | pack | unpack => trivial

/-- A deterministic clock update paying for an external source label, the
internal state, and one more input epoch. -/
def bump (f u : Nat → Nat) (k : Nat) := k + 1 + newSize (f k) + u (k+1)

variable {V H : Nat} {P : fullModel.Carrier S} {R : Nat → Nat → Prop}

theorem simulate_prefix (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (external : External fullSupply P) (initial : Linked fullSupply V H P R)
    (empty : EnvSeen P [] initial.state.env) (f u : Nat → Nat) (infl : ∀ m, m ≤ f m)
    (inc : ∀ {i j}, i ≤ j → u i ≤ u j) (n : Nat) (low : 4 ≤ n)
    (start : Profile f n initial.state)
    (rate : ∀ k, n ≤ k → copyIndex (f k) + bump f u k ≤ 2^k)
    (a : Nat → Nat) (L : Nat) (label : ∀ i, i < L → a i ≤ u (n+i))
    (adj : ∀ i, i+1 < L → R (a (i+1)) (a i)) :
    ∃ b y, LaverZ2Shared.Walk (initial.state.world.matrix.val.raw,n) (b,y) L := by
  have prefixRun : ∀ t, t ≤ L →
      ∃ (q : Linked fullSupply V H P R) (trace : Run wf wide external initial q) (k : Nat),
        n+t ≤ k ∧ Profile f k q.state ∧
        (∀ v ∈ replies trace [], v ∈ reversePrefix a t) ∧
        LaverZ2Shared.Walk (initial.state.world.matrix.val.raw,n) (q.state.world.matrix.val.raw,k) t := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨initial,.nil,n,Nat.le_refl _,start,fun _ h => h,.start _⟩
    | succ t ih =>
      intro ht
      obtain ⟨q,trace,k,time,small,seen,walk⟩ := ih (by omega)
      have chain : Descending R (a t :: reversePrefix a t) := prefix_chain adj (t+1) ht
      obtain ⟨ans,covered,_⟩ := advanceRun trace empty seen chain
      let z := bump f u k
      have bounded : BoundedAnswer z q.state.pc.2 ans := by
        apply logged_answer _ _ (replies trace [])
        intro v hv
        have inPast : v ∈ reversePrefix a (t+1) := covered v hv
        obtain ⟨i,hi,rfl⟩ := previous_member inPast
        have source := Nat.le_trans (label i (by omega)) (inc (show n+i ≤ k+1 by omega))
        exact Nat.le_trans source (Nat.le_add_left _ _)
      have paid : newSize (f k) ≤ z := by dsimp [z,bump]; omega
      obtain ⟨segment,next⟩ := fetch_step wf wide external q ans infl paid small bounded
      have later : k+1 ≤ z := by dsimp [z,bump]; omega
      exact ⟨_,trace.step ans,z,by omega,next,covered,
        .extend walk (raw_block segment) (by omega) (by omega) (rate k (by omega))⟩
  obtain ⟨_,_,_,_,_,_,walk⟩ := prefixRun L (Nat.le_refl _)
  exact ⟨_,_,walk⟩

#print axioms simulate_prefix

end LaverZ2.Runtime
