import LaverLowerBounds.OriginalBMSBound

set_option autoImplicit false

namespace LaverLowerBounds.FiniteTable.UniformBMS

/-- In a binary table the first-row period is a power of two. Its value is
larger than 2^x precisely when column 2^x is nonzero. -/
def Unbounded (family : BinaryFamily) : Prop :=
  ∀ x : Nat, ∃ m : Nat, (family m).mul 1 (2 ^ x) ≠ 0

private theorem generator_lt_witness (family : BinaryFamily) (m x r : Nat)
    (hr : (family r).mul 1 (2 ^ x) ≠ 0) : act family m 1 x < r := by
  by_cases h : r ≤ m
  · exact Nat.lt_of_not_ge (fun hle => hr ((le_act_iff family m 1 x r h).mp hle))
  · have hcap := act_le family m 1 x
    omega

private theorem application_le_composition (family : BinaryFamily) (m a b x : Nat) :
    act family m ((family m).mul a b) x ≤ act family m a (act family m b x) := by
  by_cases h : x ≤ m
  · rw [← act_application]
    exact act_mono family m _ (le_act family m a x h)
  · have fixed (d : Nat) : act family m d m = m :=
      Nat.le_antisymm (act_le family m d m) (le_act family m d m (Nat.le_refl _))
    have large : m ≤ x := by omega
    have hb : act family m b x = m := by
      have hs := act_mono family m b large
      rw [fixed b] at hs
      exact Nat.le_antisymm (act_le family m b x) hs
    rw [hb, fixed a]
    exact act_le family m _ _

private theorem iter_join (f : Nat → Nat) (a b x : Nat) :
    iter f a (iter f b x) = iter f (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp only [iter_succ, Nat.succ_add, ih]

private def Bound (family : BinaryFamily) (m : Nat) (w : Nat → Nat) (actor leaves : Nat) : Prop :=
  ∀ x, act family m actor x ≤ iter w leaves x

private theorem combine {family : BinaryFamily} {m a b la lb : Nat} {w : Nat → Nat}
    (ha : Bound family m w a la) (hb : Bound family m w b lb) :
    Bound family m w ((family m).mul a b) (la + lb) := by
  intro x
  calc
    _ ≤ act family m a (act family m b x) := application_le_composition family m a b x
    _ ≤ act family m a (iter w lb x) := act_mono family m a (hb x)
    _ ≤ iter w la (iter w lb x) := ha _
    _ = _ := iter_join w la lb x

private theorem window_term_bound (family : BinaryFamily) (m : Nat)
    (hp : PeriodAtLeast32 (family m)) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0) :
    Bound family m w (fanSeed family m hp).E 92 := by
  let s := fanSeed family m hp
  have hj : Bound family m w 1 1 := fun x =>
    Nat.le_of_lt (generator_lt_witness family m x (w x) (hw x))
  have h9 : 9 ≤ m := Nat.le_of_lt (threshold_gt_nine family m hp)
  have numbered : ∀ k : Nat, k < 11 → Bound family m w (k + 1) (k + 1) := by
    intro k
    induction k with
    | zero => intro _; exact hj
    | succ k ih =>
      intro hk
      have h := combine (ih (by omega)) hj
      rw [mul_next_small family m (k + 1) h9 (by omega)] at h
      exact h
  have hK : Bound family m w s.K 11 := numbered 10 (by decide)
  have hJ : Bound family m w s.j 1 := hj
  have ha : Bound family m w s.a 22 := combine hK hK
  have hb : Bound family m w s.b 12 := combine hK hJ
  have hc : Bound family m w s.c 34 := combine ha hb
  have hd : Bound family m w s.d 45 := combine hc hK
  have hA : Bound family m w s.A 79 := combine hc hd
  have hL : Bound family m w s.L3 81 := combine hA (combine hJ hJ)
  exact combine hL hK

/-- Every length n becomes an actual (n+2)-row fan once its input and
the image of its endpoint fit inside the same table. -/
theorem line_budget (family : BinaryFamily) {m n : Nat}
    (hp : PeriodAtLeast32 (family m)) (hn : 1 ≤ n) (hx : 2 ^ n < m)
    (he : act family m (fanSeed family m hp).E (2 ^ n) < m) :
    ∃ t, PrefixDescent.Stops (fun s => ParentBMS.expand s 1)
      (ParentBMS.triple (n + 2)) t ∧
      t < act family m (fanSeed family m hp).E (2 ^ n) := by
  let s := fanSeed family m hp
  have wd := s.windowData
  have e0 : act family m s.E 0 = 2 := wd.E0
  have e1 : act family m s.E 1 = theta family m 6 := wd.E1
  have mapped := (standard_line family m n hx).map s.E he
  rw [e0, e1] at mapped
  obtain ⟨fan, hfan⟩ := line_to_fan family m hp mapped (Nat.le_refl _)
  obtain ⟨t, ht, hlt⟩ := fan.fan.counting_bound (by omega)
  exact ⟨t, ht, Nat.lt_trans hlt hfan⟩

/-- A uniform bound, for any first-row threshold witness function w.
Taking the least witnesses gives w(x)=q(x+1). -/
theorem uniform_stops (family : BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0) {n : Nat} (hn : 1 ≤ n) :
    ∃ t, PrefixDescent.Stops (fun s => ParentBMS.expand s 1)
      (ParentBMS.triple (n + 2)) t ∧ t < iter w 92 (2 ^ n) := by
  let m := max (w 4) (max (2 ^ n) (iter w 92 (2 ^ n))) + 1
  have h4 : w 4 ≤ m := by dsimp [m]; omega
  have hx : 2 ^ n < m := by dsimp [m]; omega
  have hb : iter w 92 (2 ^ n) < m := by dsimp [m]; omega
  have hp : PeriodAtLeast32 (family m) := by
    apply (periodAtLeast32_iff family m).mpr
    intro hz
    apply hw 4
    have hproj := (family m).projection (family (w 4)) (Nat.pow_dvd_pow 2 h4) 1 16
    rw [hz, Nat.zero_mod] at hproj
    exact hproj.symm
  have le := window_term_bound family m hp w hw (2 ^ n)
  obtain ⟨t, ht, hlt⟩ := line_budget family hp hn hx (Nat.lt_of_le_of_lt le hb)
  exact ⟨t, ht, Nat.lt_of_lt_of_le hlt le⟩

theorem uniform_fgh_bound (family : BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0) {x : Nat} (hx : 0 < x) :
    ∃ y, NumericBMS.LambdaEval x y ∧ 2 ^ (y + 1) < iter w 92 (2 ^ (4 * x + 2)) := by
  obtain ⟨t, ht, hb⟩ := uniform_stops family w hw (n := 4 * x + 2) (by omega)
  have enough : buffer x ≤ 4 * x + 2 + 2 := by unfold buffer; omega
  obtain ⟨y, hy, hyb⟩ := ParentBMS.triple_realizes_fgh hx enough ht
  exact ⟨y, (NumericBMS.lambdaEval_iff x y).mpr hy, Nat.lt_of_le_of_lt hyb hb⟩

theorem unbounded_implies_diagonal (family : BinaryFamily) (hu : Unbounded family)
    {x : Nat} (hx : 0 < x) : ∃ y, NumericBMS.LambdaEval x y := by
  classical
  let w (i : Nat) : Nat := Classical.choose (hu i)
  have hw (i : Nat) : (family (w i)).mul 1 (2 ^ i) ≠ 0 := Classical.choose_spec (hu i)
  obtain ⟨y, hy, _⟩ := uniform_fgh_bound family w hw hx
  exact ⟨y, hy⟩

#print axioms uniform_stops
#print axioms uniform_fgh_bound
#print axioms unbounded_implies_diagonal

end LaverLowerBounds.FiniteTable.UniformBMS

namespace LaverLowerBounds.ParentBMS.PeriodControl

open FiniteTable.UniformBMS

/-- A single [1]-descent funds both a freely chosen expansion index i and
the next clock y. This is the same binary-sprout calculation used for
the BMS Hardy hierarchy, with the two expenditures kept independent. -/
theorem spend {s : Matrix} {x i y n : Nat} (positive : PositiveTail s)
    (hl : Leftward s) (hn : Nested s) (hx : 0 < x) (hy : 0 < y)
    (room : i + y ≤ 2 ^ x)
    (ht : PrefixDescent.Stops (fun a => expand a 1) (sigma (s ++ List.replicate x [])) n) :
    ∃ k, PrefixDescent.Stops (fun a => expand a 1)
        (sigma (expand s i ++ List.replicate y [])) k ∧ k < n := by
  obtain ⟨stem, last, rfl, hlast⟩ := positive
  cases hc : last.getLast? with
  | none => exact False.elim (hlast (List.getLast?_eq_none_iff.mp hc))
  | some root =>
    have hr : root < stem.length := hl (last.length - 1) stem.length root (by
      rw [parent_last, ← List.getLast?_eq_getElem?]; exact hc)
    let f : CopyFrame := ⟨stem, last, root, hc, hr, hl, hn⟩
    have graph := append_zeros_graph hl hn x
    have cover : Cover (sprout f.sigmaFrame.stem f.sigmaFrame.last x)
        (sigma ((stem ++ [last]) ++ List.replicate x [])) := by
      have h := sigma_sprout_cover hl hn hx
      rw [sigma_append_last] at h
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at h
      exact h
    have bush := f.sigmaFrame.sprout_graph x
    obtain ⟨j, hj, hjn⟩ := cover.stops ht bush.1 bush.2
      (sigma_leftward graph.1) (sigma_nested graph.1 graph.2)
    obtain ⟨rem, hrem, hcost⟩ := f.sigmaFrame.sprout_index_budget hj
    rw [f.sigma_expand] at hrem
    have big : PrefixDescent.Stops (fun a => expand a 1)
        (sigma (expand (stem ++ [last]) (2 ^ x))) rem := by
      rw [expand_append]; exact hrem
    have width : (expand (stem ++ [last]) i).length + y ≤
        (expand (stem ++ [last]) (2 ^ x)).length := by
      simp only [expand_append]
      rw [f.expand_length, f.expand_length]
      have hmul := Nat.mul_le_mul_right f.width room
      rw [Nat.add_mul] at hmul
      have hpay : y ≤ y * f.width := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left y (Nat.succ_le_of_lt f.width_pos)
      omega
    have smallGraph := expand_graph_all hl hn i
    have bigGraph := expand_graph_all hl hn (2 ^ x)
    have padded := append_zeros_graph smallGraph.1 smallGraph.2 y
    have next := sigma_padding_cover (expand_prefix (stem ++ [last]) (show i ≤ 2 ^ x by omega))
      smallGraph.1 smallGraph.2 hy width
    obtain ⟨k, hk, hkr⟩ := next.stops big (sigma_leftward padded.1)
      (sigma_nested padded.1 padded.2) (sigma_leftward bigGraph.1)
      (sigma_nested bigGraph.1 bigGraph.2)
    have hpos : 0 < 2 ^ (x + 1) - 1 := by rw [Nat.pow_succ]; have := Nat.two_pow_pos x; omega
    exact ⟨k, hk, by omega⟩

/-- Relation oriented from a child to its parent for Acc. -/
inductive Move : (Matrix × Nat) → (Matrix × Nat) → Prop where
  | succ (stem : Matrix) (x : Nat) : Move (stem, x + 1) (stem ++ [[]], x)
  | copy {s : Matrix} {x i y : Nat} : PositiveTail s → 0 < y → i + y ≤ 2 ^ x →
      Move (expand s i, y) (s, x)

private theorem Move.source_nonempty {a b : Matrix × Nat} (step : Move a b) : b.1 ≠ [] := by
  cases step with
  | succ stem x => simp
  | copy positive _ _ => exact positive.nonempty

theorem accessible_of_budget {s : Matrix} {x n : Nat}
    (budget : PrefixDescent.Stops (fun a => expand a 1) (sigma (s ++ List.replicate x [])) n)
    (hl : Leftward s) (hn : Nested s) (hx : 0 < x) : Acc Move (s, x) := by
  induction n using Nat.strongRecOn generalizing s x with
  | ind n smaller =>
    induction width : s.length generalizing s x with
    | zero =>
      have eq : s = [] := List.eq_nil_of_length_eq_zero width
      subst s
      constructor
      intro state step
      exact False.elim (step.source_nonempty rfl)
    | succ len shorter =>
      constructor
      intro state step
      cases step with
      | succ stem x =>
        have pref : stem.IsPrefix (stem ++ [[]]) := ⟨_, rfl⟩
        rw [sigma_successor_parameter] at budget
        have lengthEq : stem.length = len := by simpa using width
        exact shorter budget (leftward_prefix pref hl) (nested_prefix pref hl hn) (by omega) lengthEq
      | @copy _ x i y positive hy room =>
        obtain ⟨k, hk, hkn⟩ := spend positive hl hn hx hy room budget
        have graph := expand_graph_all hl hn i
        exact smaller k hkn hk graph.1 graph.2 hy

/-- No global well-ordering hypothesis: unbounded periods provide the
finite budget for every initial shape and clock. -/
theorem unbounded_implies_controlled (family : FiniteTable.BinaryFamily)
    (hu : Unbounded family) {h x : Nat} {s : Matrix} (hs : Shape h 0 s)
    (hn : Nested s) (hx : 0 < x) : Acc Move (s, x) := by
  classical
  let w (i : Nat) : Nat := Classical.choose (hu i)
  have hw (i : Nat) : (family (w i)).mul 1 (2 ^ i) ≠ 0 := Classical.choose_spec (hu i)
  let z := sigma (s ++ List.replicate x [])
  let u := z.length + 1
  obtain ⟨t, ht, _⟩ := uniform_stops family w hw (n := h + u) (by dsimp [u]; omega)
  have heights : h + u + 2 = (h + 1) + u + 1 := by omega
  rw [heights] at ht
  have hl := leftward_of_shape hs
  have graph := append_zeros_graph hl hn x
  have fit : z.length ≤ 2 + 2 ^ u := by
    have power : u < 2 ^ u := Nat.lt_two_pow_self
    dsimp only [u] at power ⊢
    omega
  obtain ⟨k, hk, _⟩ := triple_compiler_envelope ht (sigma_shape (shape_append_zeros hs x))
    (sigma_nested graph.1 graph.2) fit
  exact accessible_of_budget hk hl hn hx

#print axioms unbounded_implies_controlled

/-- Here even deleting a successor may update the clock exponentially.
Adding one diagonal parent row makes every nonempty source tail positive. -/
inductive ClockStep : (Matrix × Nat) → (Matrix × Nat) → Prop where
  | expandAt {s : Matrix} {x i y : Nat} : s ≠ [] → 0 < y → i + y ≤ 2 ^ x →
      ClockStep (expand s i, y) (s, x)

/-- Finite paths counted in actual source expansions. -/
inductive Path : (Matrix × Nat) → Nat → Prop where
  | nil (a) : Path a 0
  | step {a b n} : ClockStep b a → Path b n → Path a (n + 1)

private theorem encoded_step {s : Matrix} {x i y n : Nat} (ne : s ≠ [])
    (left : Leftward s) (nested : Nested s) (hx : 0 < x) (hy : 0 < y) (room : i + y ≤ 2 ^ x)
    (budget : PrefixDescent.Stops (fun a => expand a 1)
      (sigma (sigma s ++ List.replicate x [])) n) :
    ∃ k, PrefixDescent.Stops (fun a => expand a 1)
        (sigma (sigma (expand s i) ++ List.replicate y [])) k ∧ k < n := by
  obtain ⟨stem, last, rfl⟩ := exists_last ne
  have pos : PositiveTail (sigma (stem ++ [last])) := by
    rw [sigma_append_last]
    exact ⟨_, _, rfl, by simp⟩
  by_cases empty : last = []
  · subst last
    have he : expand (sigma (stem ++ [[]])) 0 = sigma stem := by
      rw [sigma_append_last, expand_append, expandTail_zero]
    obtain ⟨k, hk, lt⟩ := spend (i := 0) pos (sigma_leftward left) (sigma_nested left nested)
      hx hy (by omega) budget
    rw [he] at hk
    exact ⟨k, by simpa only [expand_append, expandTail_empty] using hk, lt⟩
  · obtain ⟨k, hk, lt⟩ := spend pos (sigma_leftward left) (sigma_nested left nested)
      hx hy room budget
    rw [sigma_expand_nonzero empty left nested i] at hk
    exact ⟨k, hk, lt⟩

private theorem length_le_budget {a : Matrix × Nat} {l : Nat} (p : Path a l) :
    ∀ n, PrefixDescent.Stops (fun t => expand t 1)
      (sigma (sigma a.1 ++ List.replicate a.2 [])) n →
      Leftward a.1 → Nested a.1 → 0 < a.2 → l ≤ n := by
  induction p with
  | nil => intros; omega
  | step one tail ih =>
    intro n budget left nested hx
    cases one with
    | @expandAt s x i y ne hy room =>
      obtain ⟨k, hk, lt⟩ := encoded_step ne left nested hx hy room budget
      have graph := expand_graph_all left nested i
      have smaller := ih k hk graph.1 graph.2 hy
      omega

/-- A single numerical bound for *all* paths, even when the choices of index
and next clock depend on the preceding path. No use of König's lemma. -/
theorem uniform_path_bound (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0) {h x : Nat} {s : Matrix}
    (hs : Shape h 0 s) (hn : Nested s) (hx : 0 < x) :
    ∀ {l}, Path (s, x) l → l < iter w 92 (2 ^ (h + (s.length + x) + 1)) := by
  let u := s.length + x
  let z := sigma (sigma s ++ List.replicate x [])
  have left := leftward_of_shape hs
  have inner := append_zeros_graph (sigma_leftward left) (sigma_nested left hn) x
  have shaped : Shape (h + 2) 0 z := sigma_shape (shape_append_zeros (sigma_shape hs) x)
  have nested : Nested z := sigma_nested inner.1 inner.2
  have fit : z.length ≤ 2 + 2 ^ u := by
    have pow : u < 2 ^ u := Nat.lt_two_pow_self
    simp only [z, sigma_length, List.length_append, List.length_replicate]
    dsimp only [u] at pow ⊢
    omega
  obtain ⟨t, ht, htw⟩ := uniform_stops family w hw (n := h + u + 1) (by omega)
  have heights : h + u + 1 + 2 = h + 2 + u + 1 := by omega
  rw [heights] at ht
  obtain ⟨k, hk, hkt⟩ := triple_compiler_envelope ht shaped nested fit
  intro l path
  exact Nat.lt_trans (Nat.lt_of_le_of_lt (length_le_budget path k hk left hn hx) hkt) htw

#print axioms uniform_path_bound

/-- Control at an arbitrary rate. A path counts one unit per source expansion. -/
inductive Scheduled (g : Nat → Nat) : (Matrix × Nat) → Nat → Prop where
  | stop (s x) : Scheduled g (s, x) 0
  | more {s : Matrix} {x i y l : Nat} : s ≠ [] → 4 ≤ x → 4 ≤ y → i + y ≤ g x →
      Scheduled g (expand s i, y) l → Scheduled g (s, x) (l + 1)

structure Rate (g : Nat → Nat) : Prop where
  mono : ∀ {x y}, x ≤ y → g x ≤ g y
  infl : ∀ x, x ≤ g x
  large : ∀ x, 4 ≤ x → 4 * x ≤ g x

private theorem iter_shift (g : Nat → Nat) (n x : Nat) :
    iter g (n+1) x = iter g n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg g ih

private theorem iter_input {g : Nat → Nat} (rate : Rate g) (n : Nat) {a b : Nat} (le : a ≤ b) :
    iter g n a ≤ iter g n b := by
  induction n with
  | zero => exact le
  | succ n ih => exact rate.mono ih

private theorem iter_more {g : Nat → Nat} (rate : Rate g) (x : Nat) {a b : Nat} (le : a ≤ b) :
    iter g a x ≤ iter g b x := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (rate.infl _)

private def boost (g : Nat → Nat) (x : Nat) : Nat := iter g (x + 1) x

private theorem boostRate {g : Nat → Nat} (rate : Rate g) : Rate (boost g) where
  mono := fun {x y} le => Nat.le_trans (iter_input rate (x + 1) le)
    (iter_more rate y (Nat.succ_le_succ le))
  infl := fun x => iter_more rate x (show 0 ≤ x + 1 by omega)
  large := fun x hx => Nat.le_trans (rate.large x hx) (iter_more rate x (show 1 ≤ x + 1 by omega))

/-- Each extra copy contributes at least one actual column, available for
zero-index truncations. This works for every valid positive parent tail. -/
private theorem extra_width {a : Matrix} (pos : PositiveTail a) (left : Leftward a)
    (nested : Nested a) (j k : Nat) :
    (expand a j).length + k ≤ (expand a (j + k)).length := by
  obtain ⟨stem, last, rfl, ne⟩ := pos
  cases hc : last.getLast? with
  | none => exact False.elim (ne (List.getLast?_eq_none_iff.mp hc))
  | some root =>
    have hr : root < stem.length := left (last.length - 1) stem.length root (by
      rw [parent_last, ← List.getLast?_eq_getElem?]; exact hc)
    let f : CopyFrame := ⟨stem, last, root, hc, hr, left, nested⟩
    simp only [expand_append]
    rw [f.expand_length, f.expand_length, Nat.add_mul]
    have pay : k ≤ k * f.width := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left k f.width_pos
    omega

private theorem sigma_copies {s : Matrix} (ne : s ≠ []) (left : Leftward s) (nested : Nested s)
    (i spare : Nat) : ∃ j tail, j ≤ i ∧ spare ≤ tail.length ∧
      expand (sigma s) (j + spare) = sigma (expand s i) ++ tail := by
  obtain ⟨stem, last, rfl⟩ := exists_last ne
  have pos : PositiveTail (sigma (stem ++ [last])) :=
    ⟨_, _, sigma_append_last _ _, by simp⟩
  have real : ∃ j, j ≤ i ∧ expand (sigma (stem ++ [last])) j = sigma (expand (stem ++ [last]) i) := by
    by_cases h : last = []
    · subst last
      exact ⟨0, by omega, by simp only [sigma_append_last, expand_append, expandTail_zero, expandTail_empty]⟩
    · exact ⟨i, Nat.le_refl _, sigma_expand_nonzero h left nested i⟩
  obtain ⟨j, ji, sim⟩ := real
  obtain ⟨tail, ht⟩ := expand_prefix (sigma (stem ++ [last])) (Nat.le_add_right j spare)
  have width := extra_width pos (sigma_leftward left) (sigma_nested left nested) j spare
  rw [← ht, List.length_append] at width
  exact ⟨j, tail, ji, by omega, by rw [← ht, sim]⟩

private theorem strip_tail {g : Nat → Nat} (rate : Rate g) (s r : Matrix) (x : Nat) (hx : 4 ≤ x)
    {l : Nat} (tail : Scheduled g (s, iter g r.length x) l) :
    Scheduled g (s ++ r.reverse, x) (l + r.length) := by
  induction r generalizing x with
  | nil => simpa using tail
  | cons c r ih =>
    rw [List.length_cons, iter_shift] at tail
    have hnext := ih (g x) (Nat.le_trans hx (rate.infl _)) tail
    have source : s ++ (c :: r).reverse = (s ++ r.reverse) ++ [c] := by simp
    rw [source, List.length_cons, Nat.add_succ]
    apply Scheduled.more (i := 0) (y := g x) (by simp) hx (Nat.le_trans hx (rate.infl _)) (by simp)
    simpa only [expand_append, expandTail_zero] using hnext

/-- An extra diagonal row compiles one full iteration level of clock growth.
The spare copies are removed one at a time, so their clock updates all count. -/
private theorem lower_schedule {g : Nat → Nat} (rate : Rate g) {a : Matrix × Nat} {l : Nat}
    (path : Scheduled (boost g) a l) : ∀ X, boost g a.2 ≤ X → 4 ≤ a.2 →
      Leftward a.1 → Nested a.1 → ∃ m, l ≤ m ∧ Scheduled g (sigma a.1, X) m := by
  induction path with
  | stop s x => intro X _ _ _ _; exact ⟨0, Nat.le_refl _, .stop _ _⟩
  | @more s x i y l ne hx hy room tail ih =>
    intro X big _ left nested
    let C := boost g x
    have cx : x ≤ C := (boostRate rate).infl x
    have cX : C ≤ X := big
    have high : 4 ≤ X := by omega
    have budget : i + y ≤ C := room
    obtain ⟨j, rem, ji, len, eq⟩ := sigma_copies ne left nested i (C + 1)
    have pay : j + (C + 1) + X ≤ g X := by have := rate.large X high; omega
    have funded : boost g y ≤ iter g rem.length X :=
      Nat.le_trans (iter_input rate (y + 1) (by omega)) (iter_more rate X (by omega))
    have graph := expand_graph_all left nested i
    obtain ⟨m, lm, follow⟩ := ih _ funded hy graph.1 graph.2
    have stripped := strip_tail rate (sigma (expand s i)) rem.reverse X high
      (by simpa only [List.length_reverse] using follow)
    simp only [List.reverse_reverse, List.length_reverse] at stripped
    have lifted : Scheduled g (sigma s, X) (m + rem.length + 1) := by
      apply Scheduled.more (i := j + (C + 1)) (y := X) (by simp [sigma]) high high pay
      rwa [eq]
    exact ⟨_, by omega, lifted⟩

private theorem expRate : Rate (fun x => 2 ^ x) where
  mono := fun {x y} le => Nat.pow_le_pow_right (by decide) le
  infl := fun x => Nat.le_of_lt Nat.lt_two_pow_self
  large := by
    intro x hx
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.add_succ, Nat.pow_succ]
      omega

theorem rateAt (r : Nat) : Rate (level (fun x => 2 ^ x) r) := by
  induction r with
  | zero => exact expRate
  | succ r ih => exact boostRate ih

private theorem base_path {a : Matrix × Nat} {l : Nat} (path : Scheduled (fun x => 2 ^ x) a l) :
    Path a l := by
  induction path with
  | stop => exact .nil _
  | more ne _ hy budget _ ih => exact .step (.expandAt ne (by omega) budget) ih

/-- Starting clock after translating r successive rate levels. -/
def compiledClock : Nat → Nat → Nat
  | 0, x => x
  | r + 1, x => compiledClock r (level (fun z => 2 ^ z) (r + 1) x)

/-- All finite levels above exponentiation are covered. The initial height
and width each increase by one per level, independently of the run length. -/
theorem primitive_level_path_bound (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0) (r : Nat) {s : Matrix} {h x l : Nat}
    (hs : Shape h 0 s) (hn : Nested s) (hx : 4 ≤ x)
    (path : Scheduled (level (fun z => 2 ^ z) r) (s, x) l) :
    l < iter w 92 (2 ^ (h + s.length + 2 * r + compiledClock r x + 1)) := by
  induction r generalizing s h x l with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero, compiledClock, Nat.add_assoc] using
      uniform_path_bound family w hw hs hn (by omega) (base_path path)
  | succ r ih =>
    let X := level (fun z => 2 ^ z) (r+1) x
    have high : 4 ≤ X := Nat.le_trans hx ((rateAt (r+1)).infl x)
    obtain ⟨m, le, lifted⟩ := lower_schedule (rateAt r) path X (Nat.le_refl _) hx (leftward_of_shape hs) hn
    have bound := ih (sigma_shape hs) (sigma_nested (leftward_of_shape hs) hn) high lifted
    have arithmetic : h + 1 + (sigma s).length + 2 * r + compiledClock r X + 1 =
        h + s.length + 2 * (r+1) + compiledClock (r+1) x + 1 := by
      simp only [sigma_length, compiledClock, X]
      omega
    rw [arithmetic] at bound
    exact Nat.lt_of_le_of_lt le bound

#print axioms primitive_level_path_bound

private theorem compiled_input (r : Nat) {x y : Nat} (le : x ≤ y) :
    compiledClock r x ≤ compiledClock r y := by
  induction r generalizing x y with
  | zero => exact le
  | succ r ih => exact ih ((rateAt _).mono le)

private theorem compiled_level (x : Nat) {a b : Nat} (le : a ≤ b) :
    compiledClock a x ≤ compiledClock b x := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step b _ ih => exact Nat.le_trans ih (compiled_input b ((rateAt (b+1)).infl x))

/-- The direct diagonal uses only rates on Nat and 92 calls to the least
period-threshold function. -/
def initialAllowance (n : Nat) : Nat := level (fun z => 2 ^ z) n (n + 4)

def diagonalBound (w : Nat → Nat) (n : Nat) : Nat :=
  iter w 92 (2 ^ (4 * n + compiledClock n (initialAllowance n) + 1))

/-- A single numerical bound defeats all schedules in the finite resource
box, including schedules whose rate level varies with n up to n. -/
theorem box_path_bound (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2 ^ x) ≠ 0)
    (mono : ∀ {a b}, a ≤ b → w a ≤ w b) {n h r x l : Nat} {s : Matrix}
    (hs : Shape h 0 s) (hn : Nested s) (hx : 4 ≤ x)
    (height : h ≤ n) (width : s.length ≤ n) (rate : r ≤ n) (clock : x ≤ initialAllowance n)
    (path : Scheduled (level (fun z => 2 ^ z) r) (s, x) l) : l < diagonalBound w n := by
  have bound := primitive_level_path_bound family w hw r hs hn hx path
  have costs := Nat.le_trans (compiled_input r clock) (compiled_level (initialAllowance n) rate)
  have exponents : h + s.length + 2 * r + compiledClock r x + 1 ≤
      4 * n + compiledClock n (initialAllowance n) + 1 := by omega
  apply Nat.lt_of_lt_of_le bound
  unfold diagonalBound
  have powers : 2 ^ (h + s.length + 2 * r + compiledClock r x + 1) ≤
      2 ^ (4 * n + compiledClock n (initialAllowance n) + 1) :=
    Nat.pow_le_pow_right (by decide) exponents
  generalize (92 : Nat) = count
  induction count with
  | zero => exact powers
  | succ _ ih => exact mono ih

#print axioms box_path_bound

end LaverLowerBounds.ParentBMS.PeriodControl

namespace LaverLowerBounds.NumericBMS.PeriodControl

open AtlasBMS.BMS
open ParentBMS.PeriodControl (Scheduled initialAllowance diagonalBound)

theorem numeric_shape (a : BMSArray) : ParentBMS.Shape (trimHeight a) 0 (encode a) := by
  intro i c hc
  have ci : i < a.length := by simpa using (List.getElem?_eq_some_iff.mp hc).1
  rw [encode_get _ ci] at hc
  cases Option.some.inj hc
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have has := List.getElem?_eq_getElem lt
    rw [parents_get,parent_none_above_support a (Nat.le_refl _) i] at has
    contradiction
  · intro p hp
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    rw [parents_get] at hj
    simpa only [Nat.zero_add] using parent_some_lt hj

private theorem native_ancestor {a : BMSArray} {r p i : Nat} (h : isAncestor a r p i = true) :
    ParentBMS.Ancestor (encode a) r p i := by
  have full := isAncestor_iff_strictAncestor.mp h
  clear h
  induction full with
  | single edge => exact .direct ((encode_parent a r _).trans edge)
  | tail _ edge ih => exact (ParentBMS.Ancestor.direct ((encode_parent a r _).trans edge)).trans ih

theorem numeric_nested (a : BMSArray) : ParentBMS.Nested (encode a) := by
  intro r i p edge
  rw [encode_parent] at edge
  exact native_ancestor (isAncestor_of_lt_row (Nat.lt_succ_self _) (direct_parent_isAncestor edge))

/-- A nonempty block of native (number-entry) BM4 expansions, with no bound
on how many internal steps the implementation takes. -/
inductive Block (K : Nat) : ValidArray → ValidArray → Prop where
  | one (a : ValidArray) (i : Nat) : a.raw ≠ [] → i ≤ K → Block K a (a.expand i)
  | trans {a b c} : Block K a b → Block K b c → Block K a c

private theorem prepend_block {K : Nat} {a b : ValidArray} (steps : Block K a b)
    {g : Nat → Nat} (inc : ∀ {x y}, x ≤ y → g x ≤ g y) {x y l : Nat}
    (hx : 4 ≤ x) (xy : x ≤ y) (budget : K+y ≤ g x)
    (rest : Scheduled g (encode b.raw,y) l) :
    ∃ L, l < L ∧ Scheduled g (encode a.raw,x) L := by
  induction steps generalizing x l with
  | one a i ne le =>
    have nonempty : encode a.raw ≠ [] := by
      intro eq
      exact ne (List.length_eq_zero_iff.mp (by simpa using congrArg List.length eq))
    rw [encode_expand] at rest
    exact ⟨_,Nat.lt_succ_self _,.more nonempty hx (Nat.le_trans hx xy) (by omega) rest⟩
  | trans _ _ left right =>
    obtain ⟨L,hL,tail⟩ := right (Nat.le_trans hx xy) (Nat.le_refl y) (Nat.le_trans budget (inc xy)) rest
    obtain ⟨M,hM,all⟩ := left hx xy budget tail
    exact ⟨M,Nat.lt_trans hL hM,all⟩

/-- Number of source steps. Each step may use any nonempty block of native
expansions. The clock is updated only once per source step. -/
inductive Macro (g : Nat → Nat) : (ValidArray × Nat) → Nat → Prop where
  | done (a x) : Macro g (a,x) 0
  | more {a b : ValidArray} {x y K l : Nat} : Block K a b → 4 ≤ x → x ≤ y → K+y ≤ g x →
      Macro g (b,y) l → Macro g (a,x) (l+1)

private theorem Macro.scheduled {g : Nat → Nat} (inc : ∀ {x y}, x ≤ y → g x ≤ g y)
    {s : ValidArray × Nat} {l : Nat} (run : Macro g s l) :
    ∃ L, l ≤ L ∧ Scheduled g (encode s.1.raw,s.2) L := by
  induction run with
  | done a x => exact ⟨0,Nat.le_refl _,.stop _ _⟩
  | more block low xy budget _ ih =>
    obtain ⟨L,le,tail⟩ := ih
    obtain ⟨M,lt,whole⟩ := prepend_block block inc low xy budget tail
    exact ⟨M,by omega,whole⟩

theorem numeric_macro_bound (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2^x) ≠ 0) (mono : ∀ {a b}, a ≤ b → w a ≤ w b)
    {a : ValidArray} {n r x l : Nat} (dim : trimHeight a.raw ≤ n) (width : a.raw.length ≤ n)
    (rate : r ≤ n) (hx : 4 ≤ x) (clock : x ≤ initialAllowance n)
    (run : Macro (level (fun x => 2^x) r) (a,x) l) : l < diagonalBound w n := by
  obtain ⟨L,le,path⟩ := run.scheduled (ParentBMS.PeriodControl.rateAt r).mono
  exact Nat.lt_of_le_of_lt le (ParentBMS.PeriodControl.box_path_bound family w hw mono
    (numeric_shape a.raw) (numeric_nested a.raw) hx dim (by simpa using width) rate clock path)

#print axioms numeric_macro_bound

/-- For polynomial local overhead the initial clock n itself suffices.
Only the constant height and width of the fixed input program are charged. -/
theorem numeric_macro_bound_exp (family : FiniteTable.BinaryFamily) (w : Nat → Nat)
    (hw : ∀ x, (family (w x)).mul 1 (2^x) ≠ 0) {a : ValidArray} {n l : Nat} (lo : 4 ≤ n)
    (run : Macro (fun x => 2^x) (a,n) l) :
    l < iter w 92 (2^(trimHeight a.raw + a.raw.length + n + 1)) := by
  obtain ⟨L,le,path⟩ := run.scheduled (fun h => Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have upper := ParentBMS.PeriodControl.primitive_level_path_bound family w hw 0 (numeric_shape a.raw)
    (numeric_nested a.raw) lo path
  simpa only [Nat.mul_zero,Nat.add_zero,ParentBMS.PeriodControl.compiledClock,encode_length] using Nat.lt_of_le_of_lt le upper

#print axioms numeric_macro_bound_exp

end LaverLowerBounds.NumericBMS.PeriodControl
