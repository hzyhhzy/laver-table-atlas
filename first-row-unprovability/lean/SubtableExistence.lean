import LaverLowerBounds.FiniteTable
import Mathlib.Data.Nat.Prime.Basic

/-! Recover a table at a smaller dyadic order from the upper part of a
single larger table. No pre-existing family of finite tables is needed. -/
namespace LaverZ2.Subtable
open LaverLowerBounds

private def up (s a : Nat) := if a=0 then 0 else s+a

private theorem up_lt {N K a : Nat} (_pos : 0<K) (le : K≤N) (ha : a<K) : up (N-K) a<N := by
  unfold up; split <;> omega

private theorem period_room {N a p : Nat} (T : FiniteTable N) (ha : a<N)
    (hp : T.FirstZero a p) : a+p ≤ N := by
  have inc (b : Nat) (h : b+1<p) : a+(b+1) ≤ T.mul a (b+1) := by
    induction b with
    | zero =>
      rcases T.row_grows a 1 ha with z | hi
      · exact (hp.2.2 1 (by decide) h z).elim
      · exact hi
    | succ b ih =>
      have lo := ih (by omega)
      have hi := T.firstZero_strict hp (b := b+1) (c := b+2) (by omega) (by omega) h
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt lo hi)
  by_cases h : p≤1
  · omega
  have e : p-2+1=p-1 := by omega
  have lo := inc (p-2) (by omega)
  have hi := T.mul_lt a (p-1)
  rw [e] at lo
  omega

private def op {N : Nat} (T : FiniteTable N) (s a b : Nat) : Nat :=
  T.mul (up s a) (up s b) - s

private theorem closed {N K a b : Nat} (T : FiniteTable N) (pos : 0<K) (le : K≤N)
    (ha : a<K) (hb : b<K) : up (N-K) (op T (N-K) a b) = T.mul (up (N-K) a) (up (N-K) b) := by
  let s := N-K
  have h : T.mul (up s a) (up s b)=0 ∨ s < T.mul (up s a) (up s b) := by
    by_cases az : a=0
    · subst a
      change T.mul 0 (up s b)=0 ∨ s<T.mul 0 (up s b)
      rw [T.zero_mul,Nat.mod_eq_of_lt (up_lt pos le hb : up s b<N)]
      by_cases bz : b=0
      · subst b; exact .inl rfl
      · right; rw [show up s b=s+b from if_neg bz]; omega
    · rcases T.row_grows (up s a) (up s b) (up_lt pos le ha) with z | g
      · exact .inl z
      · exact .inr (Nat.lt_trans (show s<up s a by rw [show up s a=s+a from if_neg az]; omega) g)
  change up s (T.mul (up s a) (up s b) - s) = T.mul (up s a) (up s b)
  rcases h with z | g
  · rw [z]; simp [up]
  · rw [show up s (T.mul (up s a) (up s b)-s)=s+(T.mul (up s a) (up s b)-s) from if_neg (by omega)]
    omega

private theorem op_lt {N K : Nat} (T : FiniteTable N) (pos : 0<K) (le : K≤N) (a b : Nat) :
    op T (N-K) a b < K := by
  have := T.mul_lt (up (N-K) a) (up (N-K) b)
  unfold op; omega

private theorem shift_one {m n a : Nat} (T : FiniteTable (2^m)) (hn : n≤m)
    (big : 1 < 2^n) (ha : a<2^n) :
    op T (2^m-2^n) a 1 = (a+1) % 2^n := by
  let K := 2^n
  let N := 2^m
  let s := N-K
  have hk : K≤N := Nat.pow_le_pow_right (by decide) hn
  have kpos : 0<K := Nat.two_pow_pos n
  have h1 : up s 1=s+1 := rfl
  by_cases az : a=0
  · subst a
    change T.mul 0 (up s 1) - s = 1 % K
    rw [T.zero_mul,Nat.mod_eq_of_lt (up_lt kpos hk big),Nat.mod_eq_of_lt big,h1]; omega
  have ua : up s a = s+a := if_neg az
  have ua_lt : up s a < N := up_lt kpos hk ha
  obtain ⟨p,hp⟩ := T.exists_firstZero (up s a)
  obtain ⟨r,_,pr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (T.firstZero_dvd_size hp)
  have room := period_room T ua_lt hp
  rw [ua] at room
  have pk : p≤K := by dsimp [s] at room; omega
  have rn : r≤n := by
    by_contra! high
    have lt := Nat.pow_lt_pow_right (a := 2) (by decide) high
    rw [pr] at pk
    change 2^r ≤ 2^n at pk
    omega
  have dk : p∣K := pr ▸ Nat.pow_dvd_pow 2 rn
  have ds : p∣s := Nat.dvd_sub (T.firstZero_dvd_size hp) dk
  obtain ⟨d,hd⟩ := ds
  have first : T.mul (up s a) (s+1) = T.mul (up s a) 1 := by
    exact (congrArg (T.mul (up s a)) (congrArg (·+1) hd)).trans (T.periodic_multiple hp.2.1 d 1)
  change T.mul (up s a) (up s 1) - s = (a+1)%K
  rw [h1,first,T.mul_one,ua]
  by_cases wrap : a+1=K
  · have e : s+a+1=N := by dsimp [s]; omega
    rw [wrap,e,Nat.mod_self,Nat.mod_self]; exact Nat.zero_sub _
  · rw [Nat.mod_eq_of_lt (show s+a+1<N by dsimp [s]; omega),
      Nat.mod_eq_of_lt (show a+1<K by omega)]
    omega

def restrict {m n : Nat} (T : FiniteTable (2^m)) (hn : n≤m) : FiniteTable (2^n) where
  positive := Nat.two_pow_pos _
  op a b := ⟨op T (2^m-2^n) a.val b.val, op_lt T (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hn) ..⟩
  left_distrib a b c := by
    apply Fin.ext
    let s := 2^m-2^n
    have h {i j : Nat} (hi : i<2^n) (hj : j<2^n) :
        up s (op T s i j) = T.mul (up s i) (up s j) :=
      closed T (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) hn) hi hj
    change T.mul (up s a.val) (up s (op T s b.val c.val)) - s =
      T.mul (up s (op T s a.val b.val)) (up s (op T s a.val c.val)) - s
    rw [h b.isLt c.isLt,h a.isLt b.isLt,h a.isLt c.isLt,T.mul_distrib]
  right_one a := by
    by_cases large : 1<2^n
    · apply Fin.ext
      change op T (2^m-2^n) a.val (1%2^n) = (a.val+1)%2^n
      rw [Nat.mod_eq_of_lt large]; exact shift_one T hn large a.isLt
    · apply Fin.ext
      have pos := Nat.two_pow_pos n
      have lo := op_lt T pos (Nat.pow_le_pow_right (by decide) hn) a.val (1%2^n)
      have hi := Nat.mod_lt (a.val+1) pos
      change op T (2^m-2^n) a.val (1%2^n) = (a.val+1)%2^n
      omega

#print axioms restrict
end LaverZ2.Subtable
