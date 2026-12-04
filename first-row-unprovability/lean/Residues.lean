import SearchLanguage
import SearchMath.Logic.Godel.GodelBetaFunction

namespace LaverZ2.Search
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Expr (var)
abbrev V (e : Nat → Nat) (t : Expr) : Nat := t.val (M := fullModel) e
abbrev H (e : Nat → Nat) (p : Pred) := p.holds (M := fullModel) e

def Expr.bound : Expr → Nat
  | .var i => i+1
  | .zero => 0
  | .succ a => a.bound
  | .add a b | .mul a b => max a.bound b.bound

theorem stable (e : Nat → Nat) {f : Nat} (x : Nat) (a : Expr) (h : a.bound≤f) :
    V (update e f x) a = V e a := by
  induction a with
  | var i =>
    change (if i=f then x else e i)=e i
    exact if_neg (by change i+1≤f at h; omega)
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ (ih h)
  | add a b ha hb | mul a b ha hb =>
    change max a.bound b.bound≤f at h
    obtain ⟨l,r⟩ := max_le_iff.mp h
    first | exact congrArg₂ Nat.add (ha l) (hb r) | exact congrArg₂ Nat.mul (ha l) (hb r)

def gap (cap : Nat) (a b : Expr) : Pred :=
  let f := max a.bound b.bound
  .ex f cap (.eq (.add a (.var f)) b)

theorem gap_read (e : Nat → Nat) (cap : Nat) (a b : Expr) :
    H e (gap cap a b) ↔ ∃ d≤e cap, V e a+d=V e b := by
  let f := max a.bound b.bound
  refine exists_congr fun d => and_congr (standard_le ..) ?_
  change V (update e f d) a + update e f d f = V (update e f d) b ↔ _
  rw [stable e d a (Nat.le_max_left ..),stable e d b (Nat.le_max_right ..)]
  simp [update]

def ltVar (a : Expr) (b : Nat) := gap b (.succ a) (.var b)
theorem lt_read (e : Nat → Nat) (a : Expr) (b : Nat) :
    H e (ltVar a b) ↔ V e a < e b := by
  rw [ltVar,gap_read]
  change (∃ d≤e b,V e a+1+d=e b) ↔ _
  constructor
  · rintro ⟨d,_,h⟩; omega
  · intro h; exact ⟨e b-(V e a+1),by omega,by omega⟩

def raw (b c i : Nat) := b % ((i+1)*c+1)
def modulus (c : Nat) (i : Expr) : Expr := .succ (.mul (.succ i) (.var c))
def digit (b c : Nat) (i v : Expr) : Pred :=
  let D := modulus c i
  let f := max (b+1) (max D.bound v.bound)
  .ex f b (.conj (.eq (.var b) (.add (.mul (.var f) D) v)) (.neg (gap b D v)))

theorem digit_read (e : Nat → Nat) (b c : Nat) (i v : Expr) :
    H e (digit b c i v) ↔ raw (e b) (e c) (V e i) = V e v := by
  let D := modulus c i
  let f := max (b+1) (max D.bound v.bound)
  have bd : D.bound≤f := by dsimp [f]; omega
  have bv : v.bound≤f := by dsimp [f]; omega
  have bf : b≠f := by dsimp [f]; omega
  let d := (V e i+1)*e c+1
  have pos : 0<d := by dsimp [d]; omega
  have code : H e (digit b c i v) ↔
      ∃ q≤e b, e b=q*d+V e v ∧ ¬∃ z≤e b,d+z=V e v := by
    refine exists_congr fun q => and_congr (standard_le ..) ?_
    change (update e f q b = update e f q f * V (update e f q) D + V (update e f q) v ∧
      ¬ H (update e f q) (gap b D v)) ↔ _
    rw [gap_read,stable e q D bd,stable e q v bv]
    simp only [update,if_neg bf]; rfl
  rw [code]
  change _ ↔ e b % d = V e v
  constructor
  · rintro ⟨q,_,eq,small⟩
    have vb : V e v≤e b := by omega
    have vd : V e v<d := by
      by_contra! h
      exact small ⟨V e v-d,by omega,by omega⟩
    rw [eq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt vd]
  · intro h
    have sm := Nat.mod_lt (e b) pos
    refine ⟨e b/d,Nat.div_le_self ..,?_,?_⟩
    · rw [←h,Nat.mul_comm]; exact (Nat.div_add_mod ..).symm
    · rintro ⟨z,_,eq⟩; omega

theorem raw_le (b c i : Nat) : raw b c i ≤ b := Nat.mod_le ..

theorem encode_prefix (h : Nat → Nat) (length : Nat) :
    ∃ b c, ∀ i<length, raw b c i=h i := by
  let l := List.ofFn (fun i : Fin length => h i.val)
  let w := Nat.unbeta l
  refine ⟨w.unpair.1,w.unpair.2,?_⟩
  intro i hi
  have hi' : i<l.length := by simpa [l] using hi
  have eq := Nat.beta_unbeta_coe l ⟨i,hi'⟩
  change raw w.unpair.1 w.unpair.2 i = l[i] at eq
  exact eq.trans (by dsimp only [l]; rw [List.getElem_ofFn])

end LaverZ2.Search
