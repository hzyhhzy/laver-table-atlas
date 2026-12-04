import BM4Shared

namespace LaverZ2Shared

open BMS (BMSArray)

def programSeed (V d : Nat) : BMSArray :=
  BMS.expand (BMS.seed (((V+1)+1)+1)) (d+1)

/-- No validity proof or Goucher machine type enters this common interface. -/
inductive Block (K : Nat) : BMSArray → BMSArray → Prop where
  | one (a : BMSArray) (i : Nat) : a ≠ [] → i ≤ K → Block K a (BMS.expand a i)
  | trans {a b c} : Block K a b → Block K b c → Block K a c

inductive Walk : (BMSArray × Nat) → (BMSArray × Nat) → Nat → Prop where
  | start (s) : Walk s s 0
  | extend {s a b x y K l} : Walk s (a,x) l → Block K a b → 4 ≤ x → x ≤ y → K+y ≤ 2^x →
      Walk s (b,y) (l+1)

/-- The common interface for a fixed register-code bound u. -/
def Certified (R : Nat → Nat → Prop) (u : Nat → Nat) : Prop :=
  ∃ V d C : Nat, ∀ n, C ≤ n → ∀ (a : Nat → Nat) (L : Nat),
    (∀ i, i<L → a i ≤ u (n+i)) → (∀ i, i+1<L → R (a (i+1)) (a i)) →
    ∃ b y, Walk (programSeed V d,n) (b,y) L

def LongPaths (R : Nat → Nat → Prop) (u D : Nat → Nat) : Prop :=
  ∀ n, ∃ (a : Nat → Nat) (L : Nat), D n ≤ L ∧
    (∀ i, i<L → a i ≤ u (n+i)) ∧ (∀ i, i+1<L → R (a (i+1)) (a i))

end LaverZ2Shared
