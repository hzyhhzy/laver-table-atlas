import Z2BM4.Source.IntrinsicSourceTree

/- Quantitative predicates on the upstream descriptor machine itself. -/
namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicQuantified (N S)
open Item1IntrinsicDescriptor (Code Tag Param)
open Item1IntrinsicDescriptorHeap (fullSupply)
open Item1IntrinsicDeclarationHistory (Recipe renameFamily)
open Item1IntrinsicCopyNames (Renaming)

/-- Only the indices of heaps whose singletons actually equal X can affect
the fresh-name floor. Arbitrary nonsingletons require no space. -/
def NameBound (b : Nat) (X : fullModel.Carrier S) : Prop :=
  ∀ j, X = fullSupply.name j → j ≤ b

def ArgBound (b : Nat) : (t : Tag fullModel) → Param t → Prop
  | .marker .., p => nomatch p
  | .base ⟨_, .mem ..⟩, p => nomatch p
  | .base ⟨_, .all .num _⟩, p => (show Nat from p) ≤ b
  | .base ⟨_, .all .set _⟩, p => NameBound b p
  | .base ⟨_, .bot⟩, _ | .base ⟨_, .kont _⟩, _ |
    .base ⟨_, .proc ..⟩, _ | .base ⟨_, .eqv ..⟩, _ => True

def RecipeBound (b : Nat) (s : Recipe fullModel) : Prop :=
  ∀ v : Variable s.free S, NameBound b (s.assignment.freeVal v)

variable {V : Nat}

/-- Follow all branches whose input arguments and batch slots are at most m.
At every visited node record the data used by a physical expansion or a
future call. The source recipe at a fresh instruction is a joint witness. -/
def View (m b : Nat) : {Γ : List (Tag fullModel)} → {d : Nat} → Code fullModel V Γ d → Prop
  | _, _, @Code.call _ _ _ _ t _ _ p _ => ArgBound b t p
  | _, _, @Code.alloc _ _ _ _ t _ _ _ _ _ _ body next =>
      (∀ p, ArgBound m t p → View m b (body p)) ∧ View m b next
  | _, _, @Code.allocBatch _ _ _ _ _ _ n _ spec _ body next =>
      n ≤ b ∧ (∀ i p, i.val ≤ m → ArgBound m (spec i).target p → View m b (body i p)) ∧ View m b next
  | _, _, .fresh r D _ next =>
      (∃ s : Recipe fullModel, s.family = ⟨r, D⟩ ∧ RecipeBound b s) ∧
        ∀ Y, NameBound m Y → View m b (next Y)
  | _, _, .pack _ n _ _ next => n ≤ b ∧ View m b next
  | _, _, .unpack _ n _ _ _ => n ≤ b
  | _, _, .first Y next => NameBound b Y ∧ ∀ y, y ≤ m → View m b (next y)
  | _, _, @Code.next _ _ _ _ Y _ x _ next =>
      NameBound b Y ∧ x ≤ b ∧ ∀ y witness, y ≤ m → View m b (next y witness)

def Preserves (σ : Renaming fullModel) (b : Nat) : Prop :=
  (∀ X, NameBound b X → NameBound b (σ.setName X)) ∧
    ∀ X, NameBound b X → NameBound b (σ.undo X)

private theorem argOut (σ : Renaming fullModel) {b} (h : Preserves σ b)
    (t : Tag fullModel) (p : Param t) (bound : ArgBound b t p) :
    ArgBound b (σ.tag t) (σ.outParam t p) := by
  cases t with
  | marker => exact nomatch p
  | base a =>
    obtain ⟨r,a⟩ := a
    cases a with
    | mem => exact nomatch p
    | bot | kont | proc | eqv => trivial
    | all sort _ => cases sort with | num => exact bound | set => exact h.1 _ bound

theorem arg_in (σ : Renaming fullModel) {b} (h : Preserves σ b)
    (t : Tag fullModel) (p : Param (σ.tag t)) (bound : ArgBound b (σ.tag t) p) :
    ArgBound b t (σ.inParam t p) := by
  cases t with
  | marker => exact nomatch p
  | base a =>
    obtain ⟨r,a⟩ := a
    cases a with
    | mem => exact nomatch p
    | bot | kont | proc | eqv => trivial
    | all sort _ => cases sort with | num => exact bound | set => exact h.2 _ bound

private theorem transported {m b d} {A B : List (Tag fullModel)} (e : A = B)
    {c : Code fullModel V A d} {v : Code fullModel V B d} (same : HEq v c)
    (bound : View m b c) : View m b v := by
  cases e
  cases eq_of_heq same
  exact bound

/-- An arbitrary chain of supported renamings can use the *same* bounds.
There is no rate loss proportional to the number of past heap copies. -/
theorem view_rename (σ : Renaming fullModel) {m b Γ d} {c : Code fullModel V Γ d}
    (hm : Preserves σ m) (hb : Preserves σ b) (h : View m b c) : View m b (σ.code c) := by
  induction c with
  | call _ _ p _ => exact argOut σ hb _ p h
  | unpack => exact h
  | first Y branch ih => exact ⟨hb.1 _ h.1, fun y hy => ih y (h.2 y hy)⟩
  | next R x token branch ih => exact ⟨hb.1 _ h.1, h.2.1, fun y w hy => ih y w (h.2.2 y w hy)⟩
  | pack _ n m v next ih => exact ⟨h.1, ih h.2⟩
  | @alloc Γ Δ t d e grade fits ord refs body next ih after =>
    refine ⟨fun p hp => ?_, after h.2⟩
    apply transported (c := σ.code (body (σ.inParam t p))) (by rw [List.map_append,σ.inArgs])
    · apply cast_heq
    · exact ih _ (h.1 _ (arg_in σ hm t p hp))
  | @allocBatch Γ Δ d g n grade spec layout body next ih after =>
    refine ⟨h.1, fun i p hi hp => ?_, after h.2.2⟩
    apply transported (c := σ.code (body i (σ.inParam (spec i).target p))) (by
      erw [List.map_append, σ.inArgs (spec i).target p]; rfl)
    · exact HEq.trans (cast_heq ..) (cast_heq ..)
    · exact ih i _ (h.2.1 i _ hi (arg_in σ hm (spec i).target p hp))
  | fresh r D fits next ih =>
    obtain ⟨⟨recipe, same, bound⟩, branches⟩ := h
    refine ⟨⟨recipe.rename σ, (recipe.family_rename σ).trans (congrArg (renameFamily σ) same),
      fun v => hb.1 _ (bound v)⟩, fun Y hy => ?_⟩
    apply transported (c := σ.code (next (σ.undo Y))) (by
      change Tag.marker (σ.setName (σ.undo Y)) _ _ :: _ = _
      rw [σ.nameUndo])
    · apply cast_heq
    · exact ih _ (branches _ (hm.2 Y hy))

#print axioms view_rename

open YesMetaZFC.BMS
open Item1IntrinsicCopyNames (copyNames)

private theorem fixes_high {a : ValidArray} (c : ExpansionContext a) (j : Nat)
    (hi : c.parentColumn + 1 + c.blockLength + c.blockLength ≤ j) :
    (copyNames fullSupply c).setName (fullSupply.name j) = fullSupply.name j := by
  classical
  let start := c.parentColumn + 1
  let width := c.blockLength
  let p := fun i => if i < start then i else if i < start + width then i + width
    else if i < start + width + width then i - width else i
  have existsName : ∃ i : Nat, fullSupply.name i = fullSupply.name j := ⟨j, rfl⟩
  change (if h : ∃ i : Nat, fullSupply.name i = fullSupply.name j then
    fullSupply.name (p h.choose) else fullSupply.name j) = fullSupply.name j
  rw [dif_pos existsName, fullSupply.injective existsName.choose_spec]
  have bound : start + width + width ≤ j := hi
  simp only [p, if_neg (by omega : ¬ j < start), if_neg (by omega : ¬ j < start + width),
    if_neg (by omega : ¬ j < start + width + width)]

theorem copy_preserves {a : ValidArray} (c : ExpansionContext a) {b : Nat}
    (upper : c.parentColumn + 1 + c.blockLength + c.blockLength ≤ b) :
    Preserves (copyNames fullSupply c) b := by
  let σ := copyNames fullSupply c
  have each : ∀ X, NameBound b X → NameBound b (σ.setName X) := by
    intro X hx j equal
    by_cases within : j ≤ b
    · exact within
    have far : c.parentColumn + 1 + c.blockLength + c.blockLength ≤ j := by omega
    have old : X = fullSupply.name j := by
      calc X = σ.undo (σ.setName X) := (σ.undoName X).symm
           _ = σ.undo (fullSupply.name j) := congrArg σ.undo equal
           _ = fullSupply.name j := fixes_high c j far
    exact (within (hx j old)).elim
  exact ⟨each,each⟩

theorem view_copy {a : ValidArray} (c : ExpansionContext a) {m b Γ d} {code : Code fullModel V Γ d}
    (upper : c.parentColumn + 1 + c.blockLength + c.blockLength ≤ m)
    (le : m ≤ b) (h : View m b code) : View m b ((copyNames fullSupply c).code code) :=
  view_rename _ (copy_preserves c upper) (copy_preserves c (Nat.le_trans upper le)) h

#print axioms view_copy

end LaverZ2.CompilerBounds
