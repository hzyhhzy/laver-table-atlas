import TermBounds

namespace LaverZ2.CompilerBounds.NatPolynomial

theorem monotone (p : NatPolynomial) {i j} (le : i ≤ j) : p.atNat i ≤ p.atNat j := by
  induction p with
  | input => exact le
  | lit _ => exact Nat.le_refl _
  | add p q a b => exact Nat.add_le_add a b
  | mul p q a b => exact Nat.mul_le_mul a b

def plug : NatPolynomial → NatPolynomial → NatPolynomial
  | .input,v => v
  | .lit a,_ => .lit a
  | .add p q,v => .add (plug p v) (plug q v)
  | .mul p q,v => .mul (plug p v) (plug q v)

theorem plug_eval (p v : NatPolynomial) (k : Nat) : (p.plug v).atNat k = p.atNat (v.atNat k) := by
  induction p with
  | input | lit => rfl
  | add p q a b | mul p q a b => simp only [plug,atNat,a,b]

private theorem square (k : Nat) (large : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 4 ≤ n
    · have prev := ih hn
      have h₃ := Nat.mul_le_mul_right n (show 3 ≤ n by omega)
      rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
      omega
    · have only : n=3 := by omega
      subst n
      decide

private def Bounded (p : NatPolynomial) : Prop :=
  ∀ a b : Nat, ∃ N, ∀ k, N ≤ k → p.atNat (a*k+b) ≤ 2^k

private theorem pair {p q : NatPolynomial} (hp : Bounded p) (hq : Bounded q) (a b : Nat) :
    ∃ N, ∀ k, N ≤ k →
      p.atNat (a*k+b) ≤ 2^(k/2) ∧ q.atNat (a*k+b) ≤ 2^(k/2) ∧
      2 ≤ 2^(k/2) ∧ 2^(k/2)*2^(k/2) ≤ 2^k := by
  obtain ⟨P,hP⟩ := hp (a*2) (a+b)
  obtain ⟨Q,hQ⟩ := hq (a*2) (a+b)
  refine ⟨2*(P+Q+1),?_⟩
  intro k large
  have arg : a*k+b ≤ (a*2)*(k/2)+(a+b) := calc
    _ ≤ a*(2*(k/2)+1)+b := Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) _
    _ = _ := by simp [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  refine ⟨Nat.le_trans (p.monotone arg) (hP _ (by omega)),Nat.le_trans (q.monotone arg) (hQ _ (by omega)),?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ k/2 by omega)
  · rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)

private theorem affine (p : NatPolynomial) : Bounded p := by
  induction p with
  | input =>
    intro a b
    refine ⟨a+b+4,?_⟩
    intro k big
    change a*k+b ≤ 2^k
    have sq := square k (by omega)
    have product := Nat.mul_le_mul_right k (show a+1 ≤ k by omega)
    rw [Nat.succ_mul] at product
    omega
  | lit c =>
    intro a b
    exact ⟨c,fun k h => Nat.le_trans h (Nat.le_of_lt (Nat.lt_two_pow_self))⟩
  | add p q hp hq =>
    intro a b
    obtain ⟨N,pairBound⟩ := pair hp hq a b
    refine ⟨N,?_⟩
    intro k h
    obtain ⟨left,right,two,sq⟩ := pairBound k h
    have prod := Nat.mul_le_mul_right (2^(k/2)) two
    exact Nat.le_trans (Nat.add_le_add left right) (Nat.le_trans (by simpa [Nat.two_mul] using prod) sq)
  | mul p q hp hq =>
    intro a b
    obtain ⟨N,pairBound⟩ := pair hp hq a b
    exact ⟨N,fun k h => by
      obtain ⟨left,right,_,sq⟩ := pairBound k h
      exact Nat.le_trans (Nat.mul_le_mul left right) sq⟩

theorem eventually_exp (p : NatPolynomial) : ∃ N, ∀ k, N ≤ k → p.atNat k ≤ 2^k := by
  simpa using affine p 1 0

end LaverZ2.CompilerBounds.NatPolynomial
