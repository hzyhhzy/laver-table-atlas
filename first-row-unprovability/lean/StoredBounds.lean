import CompilerBounds

namespace LaverZ2.CompilerBounds

open Item1SchemaChallenge
open Item1IntrinsicCopyNames (Renaming copyNames)
open Item1IntrinsicCode (Var Closure)
open Item1IntrinsicDescriptor (Tag Code signature)
open Item1IntrinsicStoredValue (Value)
open YesMetaZFC.BMS

variable {V : Nat}

theorem arg_weaken {a b : Nat} (le : a ≤ b) (t : Tag fullModel) (p : Item1IntrinsicDescriptor.Param t)
    (h : ArgBound a t p) : ArgBound b t p := by
  cases t with
  | marker => exact nomatch p
  | base t =>
    obtain ⟨r,t⟩ := t
    cases t with
    | mem => exact nomatch p
    | bot | kont | proc | eqv => trivial
    | all sort _ =>
      cases sort with
      | num => exact Nat.le_trans h le
      | set => exact fun j eq => Nat.le_trans (h j eq) le

theorem view_mono {m M b B Γ d} {c : Code fullModel V Γ d}
    (inputs : m ≤ M) (outputs : b ≤ B) (h : View M b c) : View m B c := by
  induction c with
  | call _ _ p _ => exact arg_weaken outputs _ p h
  | unpack => exact Nat.le_trans h outputs
  | first Y branch ih =>
    exact ⟨fun j eq => Nat.le_trans (h.1 j eq) outputs, fun y hy => ih y (h.2 y (Nat.le_trans hy inputs))⟩
  | next R x token branch ih =>
    exact ⟨fun j eq => Nat.le_trans (h.1 j eq) outputs, Nat.le_trans h.2.1 outputs,
      fun y w hy => ih y w (h.2.2 y w (Nat.le_trans hy inputs))⟩
  | pack _ n key v next ih => exact ⟨Nat.le_trans h.1 outputs, ih h.2⟩
  | @alloc Γ Δ t d e grade fits ord refs body next ih after =>
    exact ⟨fun p hp => ih p (h.1 p (arg_weaken inputs t p hp)), after h.2⟩
  | @allocBatch Γ Δ d g n grade spec layout body next ih after =>
    refine ⟨Nat.le_trans h.1 outputs, fun i p hi hp => ?_, after h.2.2⟩
    exact ih i p (h.2.1 i p (Nat.le_trans hi inputs) (arg_weaken inputs (spec i).target p hp))
  | fresh r D fits next ih =>
    obtain ⟨⟨recipe, same, rb⟩, after⟩ := h
    exact ⟨⟨recipe, same, fun v j eq => Nat.le_trans (rb v j eq) outputs⟩,
      fun Y hy => ih Y (after Y (fun j eq => Nat.le_trans (hy j eq) inputs))⟩

def From (f : Nat → Nat) (k : Nat) {Γ d} (c : Code fullModel V Γ d) : Prop :=
  ∀ m, k ≤ m → View m (f m) c

/-- A saved closure is bounded at all future calls. Bounds are hereditary
through the actual captured values. The logical saved grade is bounded as
well, since physical final call indices depend on it. -/
inductive Live (f : Nat → Nat) (k maxGrade : Nat) :
    {t : Tag fullModel} → Value fullModel V t → Prop where
  | record {t col addr caps} {kids : ∀ {b}, Var caps b → Value fullModel V b}
      {grade body paid}
      (fits : grade ≤ maxGrade)
      (calls : ∀ m, k ≤ m → ∀ p, ArgBound m t p → View m (f m) (body p).2)
      (captured : ∀ {b} (v : Var caps b), Live f k maxGrade (kids v)) :
      Live f k maxGrade (.record (t := t) col addr caps kids grade body paid)

theorem Live.weaken {f k z G t} {v : Value fullModel V t} (h : Live f k G v) (le : k ≤ z) :
    Live f z G v := by
  induction h with
  | record fits calls _ ih => exact .record fits (fun m hzm => calls m (Nat.le_trans le hzm)) ih

theorem next_call {f k G t} {v : Value fullModel V t} (h : Live f k G v)
    (p : Item1IntrinsicDescriptor.Param t) (arg : ArgBound (f k) t p)
    (growth : k ≤ f k) : From f (f k) (v.body p).2 := by
  cases h with
  | record _ calls _ =>
    intro m upper
    exact calls m (Nat.le_trans growth upper) p (arg_weaken upper t p arg)

private theorem sameView {m b d} {A B : List (Tag fullModel)} (eq : A = B)
    {old : Code fullModel V A d} {new : Code fullModel V B d} (same : HEq new old)
    (h : View m b old) : View m b new := by
  cases eq
  cases eq_of_heq same
  exact h

private theorem saved_copy (σ : Renaming fullModel) {Δ t m b}
    (c : Closure (signature fullModel V) Δ t) (hm : Preserves σ m) (hb : Preserves σ b)
    (bounded : ∀ p, ArgBound m t p → View m b (c.body p).2)
    (p : Item1IntrinsicDescriptor.Param (σ.tag t)) (hp : ArgBound m (σ.tag t) p) :
    View m b (((σ.record c).body p).2) := by
  let old := (c.body (σ.inParam t p)).2
  apply sameView (old := σ.code old) (by
    erw [List.map_append, σ.inArgs t p]; rfl)
  · exact HEq.trans (cast_heq ..) (cast_heq ..)
  · exact view_rename σ hm hb (bounded _ (arg_in σ hm t p hp))

theorem Live.rename {f k G t} {v : Value fullModel V t} (h : Live f k G v)
    (σ : Renaming fullModel) (move : Nat → Nat)
    (stable : ∀ m, k ≤ m → Preserves σ m ∧ Preserves σ (f m)) :
    Live f k G (v.rename σ move) := by
  induction h with
  | @record t col addr caps kids grade body paid fits calls _ ih =>
    let v := Value.record (t := t) col addr caps kids grade body paid
    let shell : Closure (signature fullModel V) caps t := ⟨caps, .id _, grade, body⟩
    apply Live.record fits
    · intro m le p hp
      exact saved_copy σ shell (stable m le).1 (stable m le).2 (calls m le) p hp
    · intro b x
      obtain ⟨a,j,same,idx⟩ := σ.preimage x
      subst b
      obtain rfl : σ.var j = x := Item1IntrinsicCopyNames.Renaming.varEq idx
      change Live f k G ((v.rename σ move).child (v.rename_caps σ move ▸ σ.var j))
      exact (Value.rename_child σ move v j).symm ▸ ih j

/-- This applies to the stored payload of a concrete unpack instruction,
including all levels of its captured heap. -/
theorem Live.concreteCopy {f k G t} {v : Value fullModel V t} (h : Live f k G v)
    {a : ValidArray} (c : ExpansionContext a) (infl : ∀ m, m ≤ f m)
    (upper : c.parentColumn + 1 + c.blockLength + c.blockLength ≤ k) :
    Live f k G (v.rename (copyNames Item1IntrinsicDescriptorHeap.fullSupply c)
      (Item1RankedReference.copyColumn c 1)) := by
  apply h.rename
  intro m km
  have enough := Nat.le_trans upper km
  exact ⟨copy_preserves c enough, copy_preserves c (Nat.le_trans enough (infl _))⟩

#print axioms next_call
#print axioms Live.concreteCopy

end LaverZ2.CompilerBounds
