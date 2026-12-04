import PhysicalBounds
import StoredBounds

namespace LaverZ2.Runtime

open LaverZ2.CompilerBounds LaverZ2.PhysicalBounds
open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Item1IntrinsicCode (Var Vars)
open Item1IntrinsicDescriptor (Tag Code Param args row Init Layout)
open Item1IntrinsicDescriptorHeap (fullSupply Token)
open Item1IntrinsicDeclarationHistory (Prefix Directory)
open Item1IntrinsicStoredTransfers (State appendEnv)
open Item1IntrinsicStoredValue (Value Ref)
open Item1IntrinsicGeometry (World)
open Item1IntrinsicFuelAllocation (Chain Batch BatchRun Fork)

variable {V : Nat}

theorem raise_live {f k G z K t} {v : Value fullModel V t} (h : Live f k G v)
    (kz : k ≤ z) (GK : G ≤ K) : Live f z K v := by
  induction h with
  | record fits calls _ ih => exact .record (Nat.le_trans fits GK) (fun m zm => calls m (Nat.le_trans kz zm)) ih

theorem live_child {f k G t} {v : Value fullModel V t} (h : Live f k G v)
    {b} (x : Var v.caps b) : Live f k G (v.child x) := by cases h with | record _ _ hc => exact hc x

def Heap (f : Nat → Nat) (k : Nat) {tab : Directory fullModel} {w : World} {ep Γ}
    (env : Item1IntrinsicStoredValue.Env (V := V) fullSupply tab w ep Γ) :=
  ∀ {t} (x : Var Γ t), Live f k k (env x).value

theorem heap_raise {f k z} {table w ep Γ} {env : Item1IntrinsicStoredValue.Env (V := V) fullSupply table w ep Γ}
    (heap : Heap f k env) (le : k ≤ z) : Heap f z env := fun x => raise_live (heap x) le le

theorem from_raise {f k z Γ d} {c : Code fullModel V Γ d} (h : From f k c) (le : k ≤ z) : From f z c :=
  fun m zm => h m (Nat.le_trans le zm)

theorem at_fork {q : State fullSupply V} {f k H d n floor}
    (fork : Fork q.env H d n floor) (heap : Heap f k q.env) : Heap f k fork.nextEnv := by
  intro t x
  rw [fork.values x]
  exact heap x

theorem extend_heap {f k table w Γ t}
    (env : Item1IntrinsicStoredValue.Env (V := V) fullSupply table w w.active (t::Γ))
    (head : Live f k k (env Var.newest).value)
    (tail : ∀ {a} (x : Var Γ a), Live f k k (env x.weaken).value) : Heap f k env := by
  rintro a ⟨(_|j),h⟩
  · cases h; exact head
  · exact tail ⟨j,h⟩

private theorem append_heap {f k tab w ep Γ Δ}
    (l : Item1IntrinsicStoredValue.Env (V := V) fullSupply tab w ep Γ)
    (r : Item1IntrinsicStoredValue.Env (V := V) fullSupply tab w ep Δ)
    (left : Heap f k l) (right : Heap f k r) : Heap f k (appendEnv (@l) (@r)) := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro b ⟨(_|i),hit⟩
    · cases hit; exact left .newest
    · exact ih (fun x => l x.weaken) (fun x => left x.weaken) ⟨i,hit⟩

theorem call_records (wf : WellFounded GeneratedStrictDescent) (q : State fullSupply V) {t f k z}
    (target : Var q.context t) (p : Param t) (xs : Vars q.context (args t p))
    (old : Heap f k q.env) (small : ArgBound (f k) t p) (infl : k ≤ f k) (big : f k ≤ z) :
    let out := (Item1IntrinsicStoredTransfers.call wf q target p xs).out
    From f z out.pc.2 ∧ Heap f z out.env := by
  refine ⟨from_raise (next_call (old target) p small infl) big,?_⟩
  have lifted : Heap f z q.env := heap_raise old (Nat.le_trans infl big)
  apply append_heap
  · exact fun x => lifted (xs.get x)
  · exact fun x => live_child (lifted target) x

private theorem retype {f k ep a b tab w} (eq : a=b) (v : Ref (V := V) fullSupply tab w ep a)
    (h : Live f k k v.value) : Live f k k ((eq ▸ v : Ref _ _ _ _ b).value) := by cases eq; exact h

theorem unpack_records (wf : WellFounded GeneratedStrictDescent) (q : State fullSupply V) {f k z}
    {Y r D n} (wide : r+2 ≤ V) (key : Var q.context (.marker Y r D)) (token : Var q.context (Token n Y))
    (caller : Var q.context (.base (Item1IntrinsicQuantified.kont ⟨r,D n⟩)))
    (infl : ∀ m, m ≤ f m) (old : Heap f k q.env) (le : k ≤ z) (space : q.world.active+q.world.active+1 ≤ z) :
    let out := (Item1IntrinsicStoredTransfers.openToken wf q wide key token caller).out
    From f z out.pc.2 ∧ Heap f z out.env := by
  let field := Item1IntrinsicStoredLookup.read (q.env token) (q.env key).valid.shape.2 (q.env key).valid.shape.1
  have lifted : Heap f z q.env := heap_raise old le
  have payload : Live f z z field.payload.value := live_child (lifted token) _
  refine ⟨fun _ _ => True.intro,?_⟩
  rintro a ⟨(_|(_|i)),tag⟩
  · cases tag; exact lifted caller
  · cases tag
    apply retype
    apply Live.concreteCopy payload _ infl
    unfold ExpansionContext.blockLength
    rw [Item1IntrinsicUnpackGeometry.Opened.atUse]
    have before := isAncestor_lt (q.env key).edge
    rw [Item1IntrinsicUnpackGeometry.Opened.atMarker]
    omega
  · contradiction

def BatchReady (f : Nat → Nat) (z : Nat) {H g} :
    {Γ Δ : List (Tag fullModel)} → {n : Nat} → Batch fullModel V H g Γ Δ n → Prop
  | _,_,_,.done => True
  | _,_,_,@Batch.alloc _ _ _ _ _ _ t _ _ e _ _ body _ _ tail =>
    (e ≤ z ∧ ∀ m, z ≤ m → ∀ p, ArgBound m t p → View m (f m) (body p)) ∧ BatchReady f z tail

theorem checked_batch {f z tab w w' addr H g n Γ Δ}
    {env : Item1IntrinsicStoredValue.Env (V := V) fullSupply tab w w.active Γ}
    {exitEnv : Item1IntrinsicStoredValue.Env (V := V) fullSupply tab w' w'.active Δ}
    {b : Batch fullModel V H g Γ Δ n} (ran : BatchRun H g b (@env) addr (@exitEnv))
    (checks : BatchReady f z b) (old : Heap f z env) : Heap f z exitEnv := by
  induction ran with
  | done => exact old
  | @alloc _ _ _ _ _ _ _ refs _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih checks.2
    rintro a ⟨(_|j),hit⟩
    · cases hit; exact .record checks.1.1 checks.1.2 (fun x => old (refs.get x))
    · exact old ⟨j,hit⟩

open Item1IntrinsicSevenBatch (Bodies toBatch)

private theorem from_layout {f z H g n Γ Δ} {spec : Fin n → Init fullModel} (wide : V < H)
    (layout : Layout fullModel V g n spec Γ Δ) (body : Bodies V spec) (gz : g ≤ z)
    (typed : ∀ i m, z ≤ m → ∀ p, ArgBound m (spec i).target p → View m (f m) (body i p)) :
    BatchReady f z (toBatch wide layout body) := by
  induction layout with
  | nil => trivial
  | cons _ _ bound _ _ ih => exact ⟨⟨Nat.le_trans bound gz,typed 0⟩,ih _ (fun i => typed i.succ)⟩

theorem batch_records {f k z H g n} {spec : Fin n → Init fullModel} (wf : WellFounded GeneratedStrictDescent)
    (q : State fullSupply V) (chain : Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (room : g+1 ≤ q.fuel) {Δ}
    (layout : Layout fullModel V g n spec q.context Δ) (body : Bodies V spec) (after : Code fullModel V Δ g)
    (old : Heap f k q.env) (le : k ≤ z) (gz : g ≤ z)
    (typed : ∀ i m, z ≤ m → ∀ p, ArgBound m (spec i).target p → View m (f m) (body i p))
    (next : From f z after) :
    let out := (Item1IntrinsicSevenBatch.step wf q chain high rows room layout body after).out
    From f z out.pc.2 ∧ Heap f z out.env := by
  let fork := Item1IntrinsicFuelAllocation.fork wf q.env q.history (chain.take room) (Nat.zero_lt_of_lt high) rows n 0
  let run := (toBatch high layout body).execute fork.nextEnv fork.reserve q.nextAddress
  exact ⟨next,checked_batch run.trace (from_layout high layout body gz typed) (at_fork fork (heap_raise old le))⟩

#print axioms call_records
#print axioms unpack_records
#print axioms batch_records

end LaverZ2.Runtime
