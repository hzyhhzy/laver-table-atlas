import TableSyntax
import SubtableExistence
import AtlasUpper

namespace LaverZ2.PeriodCertificate
open Search TableSyntax LaverLowerBounds Item1SchemaChallenge
open FiniteTable.UniformBMS (Unbounded)

def ordinaryUnbounded := universal test
def periodsStrictlyUnbounded := universal periodTest
def periodsUnbounded := universal periodAtLeastTest

private def table {s b c : Nat} (hs : 1<s) (eqs : Laws s b c) : FiniteTable s where
  positive := by omega
  op x y := ⟨cell b c s x y,eqs.1 x x.isLt y y.isLt⟩
  left_distrib a d f := Fin.ext (eqs.2.2 a a.isLt d d.isLt f f.isLt)
  right_one a := by
    apply Fin.ext
    change cell b c s a.val (1%s)=(a.val+1)%s
    rw [Nat.mod_eq_of_lt hs]
    have h := eqs.2.1 a a.isLt
    by_cases wrap : a.val+1=s
    · rw [h.1 wrap,wrap,Nat.mod_self]
    · rw [h.2 wrap,Nat.mod_eq_of_lt (by have := a.isLt; omega)]

theorem decode {k cap : Nat} (cert : Cert (M := fullModel) test k cap) :
    2^k≤cap ∧ ∃ m<cap, k<m ∧ ∃ T : FiniteTable (2^m), T.mul 1 (2^k) ≠ 0 := by
  obtain ⟨m,_,s,ss,t,ht,pb,_,pc,_,b,_,c,_,lt,pows,laws,nz⟩ :=
    (read_certificate k cap).mp cert
  obtain ⟨es,et⟩ := powers_correct pows (by omega)
  subst s; subst t
  have ks : 2^k<2^m := Nat.pow_lt_pow_right (by decide : 1<2) lt
  have hs : 1<2^m := by have := Nat.two_pow_pos k; omega
  refine ⟨ht,m,Nat.lt_of_lt_of_le Nat.lt_two_pow_self ss,lt,table hs laws,?_⟩
  change cell b c (2^m) (1%(2^m)) ((2^k)%(2^m)) ≠ 0
  rwa [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ks]

private theorem exp_lt {k m : Nat} (T : FiniteTable (2^m)) (nz : T.mul 1 (2^k)≠0) : k<m := by
  by_contra! small
  have d : 2^m∣2^k := Nat.pow_dvd_pow 2 small
  apply nz
  rw [← T.mul_mod_right 1 (2^k),Nat.mod_eq_zero_of_dvd d,T.mul_zero]

private theorem budget (a b c d e f g : Nat) :
    let u := a+b+c+d+e+f+g
    a≤u ∧ b≤u ∧ c≤u ∧ d≤u ∧ e≤u ∧ f≤u ∧ g≤u := by
  dsimp; omega

theorem encode {k m : Nat} (T : FiniteTable (2^m)) (nz : T.mul 1 (2^k)≠0) :
    ∃ cap, Cert (M := fullModel) test k cap := by
  let s := 2^m
  let t := 2^k
  have lt := exp_lt T nz
  have ts : t<s := Nat.pow_lt_pow_right (by decide : 1<2) lt
  have os : 1<s := by have : 0<t := Nat.two_pow_pos _; omega
  obtain ⟨pb,pc,powGood⟩ := encode_prefix (fun i => 2^i) (m+1)
  obtain ⟨b,c,tableGood⟩ := encode_prefix (fun i => T.mul (i/s) (i%s)) (s*s)
  have cellGood (a d : Nat) (ha : a<s) (hd : d<s) : cell b c s a d=T.mul a d := by
    have h : a*s+d<s*s := calc
      _ < a*s+s := by omega
      _ = (a+1)*s := (Nat.succ_mul ..).symm
      _ ≤ s*s := Nat.mul_le_mul_right s (by omega)
    unfold cell
    rw [tableGood _ h]
    have hdiv : (a*s+d)/s=a := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega : 0<s),Nat.div_eq_of_lt hd,Nat.zero_add]
    have hmod : (a*s+d)%s=d := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hd]
    rw [hdiv,hmod]
  have pows : Powers k m s t pb pc := by
    refine ⟨powGood 0 (by omega),powGood m (by omega),powGood k (by omega),?_⟩
    intro i hi
    rw [powGood (i+1) (by omega),powGood i (by omega),Nat.pow_succ]; omega
  have laws : Laws s b c := by
    refine ⟨fun a ha d hd => (cellGood a d ha hd) ▸ T.mul_lt a d,?_,?_⟩
    · intro a ha
      rw [cellGood a 1 ha os,T.mul_one]
      change (a+1=s → (a+1)%s=0) ∧ (a+1≠s → (a+1)%s=a+1)
      exact ⟨fun eq => eq ▸ Nat.mod_self _, fun ne => Nat.mod_eq_of_lt (by omega)⟩
    · intro a ha d hd f hf
      rw [cellGood d f hd hf,cellGood a d ha hd,cellGood a f ha hf,
        cellGood a _ ha (T.mul_lt ..),cellGood _ _ (T.mul_lt ..) (T.mul_lt ..),T.mul_distrib]
  let cap := m+s+t+pb+pc+b+c
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := budget m s t pb pc b c
  refine ⟨cap,(read_certificate ..).mpr ⟨m,h1,s,h2,t,h3,pb,h4,pc,h5,b,h6,c,h7,lt,pows,laws,?_⟩⟩
  rw [cellGood 1 t os ts]; exact nz

/-- Correctness in the actual full model, for each ordinary binary Laver
family. Its operation is specified just by LD and the right-one equation. -/
theorem standard_iff (family : FiniteTable.BinaryFamily) :
    ordinaryUnbounded.TrueIn fullModel ↔ TableComparison.UnboundedPeriods family := by
  rw [TableComparison.periods_iff]
  apply (universal_read test fullModel).trans
  constructor
  · intro all k
    obtain ⟨cap,cert⟩ := all k
    obtain ⟨_,m,_,_,T,nz⟩ := decode cert
    exact ⟨m,fun zero => nz ((T.mul_unique (family m) ..).trans zero)⟩
  · intro U k
    obtain ⟨m,nz⟩ := U k
    exact encode (family m) nz

noncomputable def familyOfTrue (h : ordinaryUnbounded.TrueIn fullModel) : FiniteTable.BinaryFamily :=
  fun k => Classical.choice (show Nonempty (FiniteTable (2^k)) from by
    obtain ⟨cap,cert⟩ := (universal_read test fullModel).mp h k
    obtain ⟨_,m,_,high,T,_⟩ := decode cert
    exact ⟨Subtable.restrict T (Nat.le_of_lt high)⟩)

theorem thresholds {family : FiniteTable.BinaryFamily} (U : Unbounded family) {k cap : Nat}
    (cert : Cert (M := fullModel) test k cap) : 2^k≤cap ∧ TableComparison.threshold family U k<cap := by
  obtain ⟨power,m,small,_,T,nz⟩ := decode cert
  have hn : (family m).mul 1 (2^k) ≠ 0 := fun z => nz ((T.mul_unique (family m) ..).trans z)
  exact ⟨power,Nat.lt_of_le_of_lt ((TableComparison.threshold_spec family U k).2 m hn) small⟩

theorem period_to_entry {k cap : Nat} (p : Cert (M := fullModel) periodTest k cap) :
    Cert (M := fullModel) test k cap := by
  obtain ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,km,pows,laws,period,_,big,_,_,earlier⟩ :=
    (read_period_witness k cap).mp p
  have te := (powers_correct pows (Nat.le_of_lt km)).2
  have tpos : 0<t := te ▸ Nat.two_pow_pos _
  exact (read_certificate k cap).mpr
    ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,km,pows,laws,earlier t big (by omega)⟩

theorem entry_to_period {k cap : Nat} (p : Cert (M := fullModel) test k cap) :
    Cert (M := fullModel) periodTest k cap := by
  obtain ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,km,pows,laws,nz⟩ :=
    (read_certificate k cap).mp p
  obtain ⟨se,te⟩ := powers_correct pows (Nat.le_of_lt km)
  subst s; subst t
  have col : 2^k<2^m := Nat.pow_lt_pow_right (by decide : 1<2) km
  have os : 1<2^m := by have := Nat.two_pow_pos k; omega
  let T := table os laws
  have row (i : Nat) : T.mul 1 i = cell b c (2^m) 1 (i%(2^m)) := by
    change cell b c (2^m) (1%(2^m)) (i%(2^m))=_
    rw [Nat.mod_eq_of_lt os]
  have probe : T.mul 1 (2^k)≠0 := by rwa [row,Nat.mod_eq_of_lt col]
  obtain ⟨p,hp⟩ := T.exists_firstZero 1
  have div := T.firstZero_dvd_size hp
  obtain ⟨r,_,pr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
  have above : 2^k<p := by
    have kr : k<r := by
      by_contra! rk
      have dk : p∣2^k := pr ▸ Nat.pow_dvd_pow 2 rk
      exact probe ((T.firstZero_iff_mod hp _).mpr (Nat.mod_eq_zero_of_dvd dk))
    rw [pr]; exact Nat.pow_lt_pow_right (by decide) kr
  have small := Nat.le_of_dvd (Nat.two_pow_pos m) div
  refine (read_period_witness k cap).mpr ⟨m,hm,_,hs,_,ht,pb,hb,pc,hc,b,bh,c,ch,km,pows,laws,
    p,small,above,?_,?_,?_⟩
  · intro eq
    have z := hp.2.1
    rwa [row,eq,Nat.mod_self] at z
  · intro ne
    have z := hp.2.1
    rwa [row,Nat.mod_eq_of_lt (show p<2^m by omega)] at z
  · intro i ip iz
    have h := hp.2.2 i (by omega) ip
    rwa [row,Nat.mod_eq_of_lt (show i<2^m by omega)] at h

theorem strict_standard_iff (family : FiniteTable.BinaryFamily) :
    periodsStrictlyUnbounded.TrueIn fullModel ↔ TableComparison.UnboundedPeriods family := by
  rw [←standard_iff family]
  exact (universal_read periodTest fullModel).trans
    ((forall_congr' fun _ => exists_congr fun _ => ⟨period_to_entry,entry_to_period⟩).trans
      (universal_read test fullModel).symm)

theorem weaken_period {k cap : Nat} (p : Cert (M := fullModel) periodTest k cap) :
    Cert (M := fullModel) periodAtLeastTest k cap := by
  obtain ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,km,pows,laws,d,ds,td,rest⟩ :=
    (read_period_witness k cap).mp p
  exact (read_weak_period_witness k cap).mpr
    ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,by omega,
      fun i low => pows.2.2.2 i (by omega),pows,laws,d,ds,Nat.le_of_lt td,rest⟩

theorem lower_threshold {k cap : Nat} (p : Cert (M := fullModel) periodAtLeastTest (k+1) cap) :
    Cert (M := fullModel) test k cap := by
  obtain ⟨m,hm,s,hs,t,ht,pb,hb,pc,hc,b,bh,c,ch,_,extra,pows,laws,d,ds,td,_,_,earlier⟩ :=
    (read_weak_period_witness (k+1) cap).mp p
  have throughInput : Powers (k+1) (k+1) t t pb pc := ⟨pows.1,pows.2.2.1,pows.2.2.1,extra⟩
  have te := (powers_correct throughInput (Nat.le_refl _)).2
  have se : s=2^m := pows.2.1 ▸ powers_prefix pows m (Nat.le_refl _)
  have km : k<m := by
    by_contra! mk
    have low : 2^m<2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have small : 2^k < t := te ▸ Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self k)
  have prev : Powers k m s (2^k) pb pc :=
    ⟨pows.1,pows.2.1,powers_prefix pows k (by omega),pows.2.2.2⟩
  exact (read_certificate k cap).mpr
    ⟨m,hm,s,hs,2^k,by omega,pb,hb,pc,hc,b,bh,c,ch,by omega,prev,laws,
      earlier _ (Nat.lt_of_lt_of_le small td) (Nat.ne_of_gt (Nat.two_pow_pos _))⟩

theorem literal_standard_iff (family : FiniteTable.BinaryFamily) :
    periodsUnbounded.TrueIn fullModel ↔ TableComparison.UnboundedPeriods family := by
  constructor
  · intro p
    apply (standard_iff family).mp
    apply (universal_read test fullModel).mpr
    intro k
    exact ((universal_read periodAtLeastTest fullModel).mp p (k+1)).imp fun _ h => lower_threshold h
  · intro p
    apply (universal_read periodAtLeastTest fullModel).mpr
    have h := (universal_read periodTest fullModel).mp ((strict_standard_iff family).mpr p)
    exact fun k => (h k).imp fun _ found => weaken_period found

#print axioms standard_iff
#print axioms literal_standard_iff
end LaverZ2.PeriodCertificate
