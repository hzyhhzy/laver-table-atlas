import HilbertBounds

namespace LaverZ2.CompilerBounds

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

/-- A first-order object term only needs a fixed polynomial in the largest
input. Coefficients and the expression tree depend on the finite syntax. -/
inductive NatPolynomial where
  | input | lit (c : Nat)
  | add (p q : NatPolynomial) | mul (p q : NatPolynomial)

def NatPolynomial.atNat : NatPolynomial → Nat → Nat
  | .input, m => m
  | .lit c, _ => c
  | .add p q, m => p.atNat m + q.atNat m
  | .mul p q, m => p.atNat m * q.atNat m

def termPoly {F} : {s : sig.SortSymbol} → OpenTerm sig F s → NatPolynomial
  | _, .bvar v => nomatch v
  | _, .fvar _ => .input
  | _, .app Func.zero .nil => .lit 0
  | _, .app Func.succ (.cons u .nil) => .add (termPoly u) (.lit 1)
  | _, .app Func.add (.cons u (.cons v .nil)) => .add (termPoly u) (termPoly v)
  | _, .app Func.mul (.cons u (.cons v .nil)) => .mul (termPoly u) (termPoly v)

theorem term_bound {F m} {η : Env fullModel [] F} (env : AssignmentBound m η) :
    {s : sig.SortSymbol} → (u : OpenTerm sig F s) → ObjectBound ((termPoly u).atNat m) s (u.eval η)
  | _, .bvar v => nomatch v
  | _, .fvar v => env v
  | _, .app Func.zero .nil => Nat.le_refl 0
  | _, .app Func.succ (.cons u .nil) => Nat.succ_le_succ (term_bound env u)
  | _, .app Func.add (.cons u (.cons v .nil)) => Nat.add_le_add (term_bound env u) (term_bound env v)
  | _, .app Func.mul (.cons u (.cons v .nil)) => Nat.mul_le_mul (term_bound env u) (term_bound env v)

def substitutionPoly {G} : (F : SortContext sig) → VariableSubstitution sig F [] G → NatPolynomial
  | [], _ => .input
  | _ :: xs, σ => .add (termPoly (σ .here)) (substitutionPoly xs (fun v => σ (.there v)))

theorem substitution_infl {F G} (σ : VariableSubstitution sig F [] G) (m : Nat) :
    m ≤ (substitutionPoly F σ).atNat m := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons s xs ih =>
    exact Nat.le_trans (ih (fun v => σ (.there v))) (Nat.le_add_left _ _)

private theorem obj_le {m M s} {x : fullModel.Carrier s}
    (h : ObjectBound m s x) (le : m ≤ M) : ObjectBound M s x := by
  cases s with
  | num => exact Nat.le_trans h le
  | set => exact fun j eq => Nat.le_trans (h j eq) le

theorem substitution_all {F G} (σ : VariableSubstitution sig F [] G)
    {m} {η : Env fullModel [] G} (env : AssignmentBound m η) {s} (v : Variable F s) :
    ObjectBound ((substitutionPoly F σ).atNat m) s ((σ v).eval η) := by
  induction F with
  | nil => cases v
  | cons a xs ih =>
    cases v with
    | here => exact obj_le (term_bound env _) (Nat.le_add_right _ _)
    | there u => exact obj_le (ih (fun z => σ (.there z)) u) (Nat.le_add_left _ _)

theorem substitute_polynomial {F G} {a : OpenFormula sig F}
    {H : Item1IntrinsicSevenCompiler.Hypotheses fullModel F}
    (σ : VariableSubstitution sig F [] G) {p : Item1IntrinsicSevenCompiler.Open fullModel H a}
    {f} (h : OpenView p f) :
    OpenView (Item1IntrinsicSevenCompiler.substitute σ p) (fun m => f ((substitutionPoly F σ).atNat m)) := by
  apply substitute_view σ h (substitution_infl σ)
  intro m η env s v
  exact substitution_all σ env v

#print axioms substitute_polynomial

def NatPolynomial.compose (p t : NatPolynomial) : NatPolynomial :=
  match p with
  | .input => t
  | .lit c => .lit c
  | .add a b => .add (a.compose t) (b.compose t)
  | .mul a b => .mul (a.compose t) (b.compose t)

theorem NatPolynomial.compose_at (p t : NatPolynomial) (m : Nat) :
    (p.compose t).atNat m = p.atNat (t.atNat m) := by
  induction p with
  | input | lit => rfl
  | add a b ha hb | mul a b ha hb => simp only [compose, atNat, ha, hb]

theorem NatPolynomial.increasing (p : NatPolynomial) {m n} (le : m ≤ n) :
    p.atNat m ≤ p.atNat n := by
  induction p with
  | input => exact le
  | lit => exact Nat.le_refl _
  | add a b ha hb => exact Nat.add_le_add ha hb
  | mul a b ha hb => exact Nat.mul_le_mul ha hb

open YesMetaZFC.Logic
open Item1IntrinsicSevenCompiler (Open Hypotheses Leaves)

def Tame {F} {a : OpenFormula sig F} {H : Hypotheses fullModel F} (p : Open fullModel H a) : Prop :=
  ∃ poly : NatPolynomial, OpenView p poly.atNat

private theorem increase_view {F} {a : OpenFormula sig F} {H : Hypotheses fullModel F}
    {p : Open fullModel H a} {f g} (bound : OpenView p f) (le : ∀ m, f m ≤ g m) : OpenView p g := by
  intro η V d cap fuel Γ refs k m env
  exact view_mono (Nat.le_refl m) (le m) (bound η V d cap fuel Γ refs k m env)

theorem tame_mp {F} {H : Hypotheses fullModel F} {A B : OpenFormula sig F}
    {x : Open fullModel H A} {p : Open fullModel H (A.imp B)} (hx : Tame x) (hp : Tame p) :
    Tame (Item1IntrinsicSevenCompiler.mp x p) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hp
  refine ⟨.add f g, increase_view (mp_view hf hg) ?_⟩
  intro m
  change max (f.atNat m) (g.atNat m) ≤ f.atNat m + g.atNat m
  omega

theorem tame_generalize {F s} {a : OpenFormula sig (s :: F)}
    {H : Hypotheses fullModel F} {H' : Hypotheses fullModel (s::F)}
    {p : Open fullModel H' a} (same : ∀ η x, H' (η.pushFree x) = H η) (h : Tame p) :
    Tame (Item1IntrinsicSevenCompiler.generalize p same) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f, generalize_view same hf⟩

theorem tame_substitute {F G} {a : OpenFormula sig F} {H : Hypotheses fullModel F}
    (σ : VariableSubstitution sig F [] G) {p : Open fullModel H a} (h : Tame p) :
    Tame (Item1IntrinsicSevenCompiler.substitute σ p) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.compose (substitutionPoly F σ), increase_view (substitute_polynomial σ hf) ?_⟩
  intro m
  rw [NatPolynomial.compose_at]
  exact Nat.le_refl _

theorem tame_strengthen {F s} {a : OpenFormula sig F} {H : Hypotheses fullModel F}
    {H' : Hypotheses fullModel (s::F)} {p : Open fullModel H' (a.weakenFree s)}
    (same : ∀ η x, H' (η.pushFree x) = H η) (h : Tame p) :
    Tame (Item1IntrinsicSevenCompiler.strengthen p same) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨c,bound⟩ := strengthen_view same hf
  refine ⟨f.compose (.add .input (.lit c)), increase_view bound ?_⟩
  intro m
  rw [NatPolynomial.compose_at]
  apply f.increasing
  change max m c ≤ m + c
  omega

/-- A single polynomial suffices for the whole finite Hilbert tree once
its actual theory and logical axiom occurrences have polynomial emitters. -/
def TameLeaves {T : Theory sig} (locals : List (Item1IntrinsicDescriptor.Tag fullModel)) :
    {F : SortContext sig} → {a : OpenFormula sig F} → (D : HilbertDerivation T F a) →
      Leaves fullModel locals D → Prop
  | _, _, .logical_axiom _, p => Tame p
  | _, _, .theory_axiom _, p => Tame p
  | _, _, .modus_ponens x f, p => TameLeaves locals x p.1 ∧ TameLeaves locals f p.2
  | _, _, .forall_generalization p, q | _, _, .free_strengthening p, q |
    _, _, .free_substitution _ p, q => TameLeaves locals p q

theorem compile_tame {T : Theory sig} (locals : List (Item1IntrinsicDescriptor.Tag fullModel)) :
    {F : SortContext sig} → {a : OpenFormula sig F} → (D : HilbertDerivation T F a) →
    (p : Leaves fullModel locals D) → TameLeaves locals D p →
      Tame (Item1IntrinsicSevenCompiler.compile locals D p)
  | _, _, .logical_axiom _, _, h => h
  | _, _, .theory_axiom _, _, h => h
  | _, _, .modus_ponens x f, p, h =>
    tame_mp (compile_tame locals x p.1 h.1) (compile_tame locals f p.2 h.2)
  | _, _, .forall_generalization x, p, h =>
    tame_generalize _ (compile_tame locals x p h)
  | _, _, .free_strengthening x, p, h =>
    tame_strengthen _ (compile_tame locals x p h)
  | _, _, .free_substitution σ x, p, h =>
    tame_substitute σ (compile_tame locals x p h)

#print axioms compile_tame

end LaverZ2.CompilerBounds
