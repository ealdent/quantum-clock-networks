import Anyroom

/- **What counters find.** Take a state of a field, and count quanta at any places and times. If there are as many quanta in each wave as are counted, the chance of all these counts is the average over classical waves that move. So a state that never changes looks to counters like a moving wave picked at random. -/
namespace Counters
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Stored Waveclocks Allwaves Frequent Overtones Travels ContinuousLinearMap Anyroom

section counters
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem take_full (q : κ →₀ ℕ) : take (W := W) q * adjoint (take q) = 1 := lower_full _

omit [CompleteSpace W] in
theorem take_less (q : κ →₀ ℕ) : ‖take (W := W) q‖ ≤ 1 := lower_small _

theorem hand_less (k : κ) : ‖hand (W := W) k‖ ≤ 1 := swap_small _ _

theorem back_less (k : κ) : ‖adjoint (hand (W := W) k)‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact hand_less k

theorem hands_com (j k : κ) : Commute (hand (W := W) j) (hand k) := by
  rw [hand_take, hand_take]
  exact take_com _ _

theorem backs_com (j k : κ) : Commute (adjoint (hand (W := W) j)) (adjoint (hand k)) := by
  rw [hand_take, hand_take]
  exact put_com _ _

theorem put_put (p q : κ →₀ ℕ) (v : Field κ W) : adjoint (take (W := W) p) (adjoint (take (W := W) q) v) = adjoint (take (W := W) q) (adjoint (take (W := W) p) v) := by
  have e := (put_com (W := W) p q).eq
  rw [← ContinuousLinearMap.mul_apply, e, ContinuousLinearMap.mul_apply]

/-- A hand takes out what was just put in. -/
theorem again (k : κ) (v : Field κ W) : hand (W := W) k (adjoint (take (W := W) (Finsupp.single k 1)) v) = v := by
  rw [← hand_take, ← ContinuousLinearMap.mul_apply, hand_full, ContinuousLinearMap.one_apply]

theorem put_parts (p q : κ →₀ ℕ) : adjoint (take (W := W) (p + q)) = adjoint (take q) * adjoint (take p) := by
  rw [← take_add]
  exact reverse _ _

attribute [local irreducible] Waveclocks.take Waveclocks.hand

/-- **A counter takes one quantum out of the field**, at the place `c.1` and at the time `c.2`. It cannot tell from which wave the quantum comes. -/
noncomputable def count (f : κ → ℝ) (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) : Field κ W →L[ℂ] Field κ W := ∑ k ∈ s, (c.1 (u k) * turn (-f k * c.2)) • hand k

/-- What a list of counts does to a state. The square of the length of what is left is the chance of all these counts together, up to the efficiency of the counters. -/
noncomputable def counts (f : κ → ℝ) (u : κ → E) (s : Finset κ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → (Field κ W →L[ℂ] Field κ W)
  | [] => 1
  | c :: l => count f u s c * counts f u s l

/-- The value of a classical wave at the places and times of the list, multiplied. -/
noncomputable def values (f : κ → ℝ) (u : κ → E) (s : Finset κ) (w : κ → ℂ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ℂ
  | [] => 1
  | c :: l => c.1 (picture u (fun k => -f k) w s c.2) * values f u s w l

/-- The largest value that a wave with these strengths can have, multiplied over the list. -/
noncomputable def sizes (u : κ → E) (s : Finset κ) : List ((E →ₗ[ℂ] ℂ) × ℝ) → ℝ
  | [] => 1
  | c :: l => (∑ k ∈ s, ‖c.1 (u k)‖) * sizes u s l

omit [Countable κ] in
theorem sizes_nonneg (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : 0 ≤ sizes u s l := by
  induction l with
  | nil => exact zero_le_one
  | cons c l ih => exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ih

theorem count_com (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (k : κ) : Commute (count (W := W) f u s c) (hand k) := by
  exact Commute.sum_left _ _ _ fun i _ => Commute.smul_left (hands_com i k) _

theorem counts_com (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (k : κ) : Commute (counts (W := W) f u s l) (hand k) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons c l ih => exact (count_com u s c k).mul_left ih

theorem count_small (u : κ → E) (s : Finset κ) (c : (E →ₗ[ℂ] ℂ) × ℝ) (v : Field κ W) : ‖count f u s c v‖ ≤ (∑ k ∈ s, ‖c.1 (u k)‖) * ‖v‖ := by
  rw [count, ContinuousLinearMap.sum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, norm_mul, turn_norm, mul_one]
  exact mul_le_mul_of_nonneg_left (Anyclocks.below (hand_less _) v) (norm_nonneg _)

theorem counts_small (u : κ → E) (s : Finset κ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (v : Field κ W) : ‖counts f u s l v‖ ≤ sizes u s l * ‖v‖ := by
  induction l with
  | nil => simp [counts, sizes]
  | cons c l ih =>
    refine (count_small u s c _).trans ?_
    rw [sizes, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [Countable κ] in
theorem values_small (u : κ → E) (s : Finset κ) {w : κ → ℂ} (w1 : ∀ k, ‖w k‖ = 1) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ‖values f u s w l‖ ≤ sizes u s l := by
  induction l with
  | nil => simp [values, sizes]
  | cons c l ih =>
    rw [values, sizes, norm_mul]
    refine mul_le_mul ?_ ih (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [picture, map_sum]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [map_smul, smul_eq_mul, norm_mul, norm_mul, w1, turn_norm, one_mul, one_mul]

/-- If the hands point nearly at the positions `w`, then the counts find nearly the values of the classical wave with these positions. This holds for finitely many states together, in the mean square. -/
theorem counts_goes {J : Type} [Fintype J] (u : κ → E) {s : Finset κ} {w : J → κ → ℂ} (w1 : ∀ j k, ‖w j k‖ = 1) {y : ℝ} (y0 : 0 ≤ y) {ψ : J → Field κ W} (goes : ∀ k ∈ s, ∑ j, ‖hand k (ψ j) - w j k • ψ j‖ ^ 2 ≤ y ^ 2) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ∑ j, ‖counts f u s l (ψ j) - values f u s (w j) l • ψ j‖ ^ 2 ≤ (l.length * sizes u s l * y) ^ 2 := by
  induction l with
  | nil => simp [counts, values]
  | cons c l ih =>
    have C0 : 0 ≤ ∑ k ∈ s, ‖c.1 (u k)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have S0 := sizes_nonneg u s l
    have one : ∑ j, ‖count f u s c (ψ j) - c.1 (picture u (fun k => -f k) (w j) s c.2) • ψ j‖ ^ 2 ≤ ((∑ k ∈ s, ‖c.1 (u k)‖) * y) ^ 2 := by
      refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (?_ : _ ≤ ∑ k ∈ s, ‖c.1 (u k)‖ * ‖hand k (ψ j) - w j k • ψ j‖) 2).trans (minks y0 (fun k => norm_nonneg _) (fun k j => norm_nonneg _) s goes)
      rw [count, picture, map_sum, ContinuousLinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun k hk => le_of_eq ?_
      have e : ((c.1 (u k) * turn (-f k * c.2)) • hand k) (ψ j) - c.1 ((w j k * turn (-f k * c.2)) • u k) • ψ j = (c.1 (u k) * turn (-f k * c.2)) • (hand k (ψ j) - w j k • ψ j) := by
        rw [map_smul, smul_eq_mul, ContinuousLinearMap.smul_apply, smul_sub, smul_smul]
        congr 2
        ring
      rw [e, norm_smul, norm_mul, turn_norm, mul_one]
    have e : ∀ j, counts f u s (c :: l) (ψ j) - values f u s (w j) (c :: l) • ψ j = count f u s c (counts f u s l (ψ j) - values f u s (w j) l • ψ j) + values f u s (w j) l • (count f u s c (ψ j) - c.1 (picture u (fun k => -f k) (w j) s c.2) • ψ j) := fun j => by
      rw [counts, values, ContinuousLinearMap.mul_apply, map_sub, map_smul, smul_sub, smul_smul, mul_comm (values f u s (w j) l)]
      abel
    have m := mink (p := fun j => (∑ k ∈ s, ‖c.1 (u k)‖) * ‖counts f u s l (ψ j) - values f u s (w j) l • ψ j‖) (q := fun j => sizes u s l * ‖count f u s c (ψ j) - c.1 (picture u (fun k => -f k) (w j) s c.2) • ψ j‖) (r := fun j => ‖counts f u s (c :: l) (ψ j) - values f u s (w j) (c :: l) • ψ j‖) (A := (∑ k ∈ s, ‖c.1 (u k)‖) * (l.length * sizes u s l * y)) (B := sizes u s l * ((∑ k ∈ s, ‖c.1 (u k)‖) * y)) (by positivity) (by positivity) (fun _ => norm_nonneg _) (fun j => by
        beta_reduce
        rw [e j]
        refine (norm_add_le _ _).trans (add_le_add (count_small u s c _) ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (values_small u s (w1 j) l) (norm_nonneg _)) (by
        simp only [mul_pow] at ih ⊢
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by
        simp only [mul_pow] at one ⊢
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left one (sq_nonneg _))
    refine m.trans_eq ?_
    rw [sizes, List.length_cons]
    push_cast
    ring

/-- What is missing: the part of a state with too few quanta. -/
noncomputable def poor (q : κ →₀ ℕ) : Field κ W →L[ℂ] Field κ W := 1 - adjoint (take (W := W) q) * take (W := W) q

theorem poor_sub (q : κ →₀ ℕ) (v : Field κ W) : poor (W := W) q v = v - adjoint (take (W := W) q) (take (W := W) q v) := by
  rw [poor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply]

theorem poor_norm (q : κ →₀ ℕ) (v : Field κ W) : ‖poor q v‖ ^ 2 = ‖v‖ ^ 2 - ‖take q v‖ ^ 2 := by
  have n : ‖adjoint (take q) (take q v)‖ = ‖take q v‖ := put_norm q _
  have x : RCLike.re ⟪v, adjoint (take q) (take q v)⟫_ℂ = ‖take q v‖ ^ 2 := by rw [adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast
  have := @norm_sub_sq ℂ _ _ _ _ v (adjoint (take q) (take q v))
  rw [x, n] at this
  show ‖v - adjoint (take q) (take q v)‖ ^ 2 = _
  rw [this]
  ring

/-- After a count, `q` quanta are missing at most as often as `q` and the counted one were missing before. -/
theorem poor_hand (q : κ →₀ ℕ) (k : κ) (v : Field κ W) : ‖poor q (hand k v)‖ ≤ ‖poor (q + Finsupp.single k 1) v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [poor_norm, poor_norm, hand_take, ← ContinuousLinearMap.mul_apply, take_add]
  exact sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) (take_small _ v) 2) _

omit [Countable κ] in
theorem all_more {s : Finset κ} {k : κ} (hk : k ∈ s) (m : ℕ) : Finsupp.single k 1 + all s m ≤ all s (m + 1) := by
  classical
  have : all s (m + 1) = ∑ i ∈ s, Finsupp.single i 1 + all s m := by
    rw [all, all, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finsupp.single_add, add_comm]
  rw [this]
  exact add_le_add_right (Finset.single_le_sum (f := fun i => (Finsupp.single i 1 : κ →₀ ℕ)) (fun _ _ => zero_le _) hk) _

theorem poor_counts (u : κ → E) {s : Finset κ} {Φ : Field κ W} {η : ℝ} (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) : ∀ q : κ →₀ ℕ, (∀ q' ≤ q + all s l.length, ‖poor q' Φ‖ ≤ η) → ‖poor q (counts f u s l Φ)‖ ≤ sizes u s l * η := by
  induction l with
  | nil => intro q h; simpa [counts, sizes, all] using h q (by simp [all])
  | cons c l ih =>
    intro q h
    rw [counts, ContinuousLinearMap.mul_apply, count, ContinuousLinearMap.sum_apply, map_sum, sizes, mul_assoc, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [ContinuousLinearMap.smul_apply, map_smul, norm_smul, norm_mul, turn_norm, mul_one]
    refine mul_le_mul_of_nonneg_left ((poor_hand q k _).trans (ih _ fun q' hq' => h q' (hq'.trans ?_))) (norm_nonneg _)
    rw [add_assoc, List.length_cons]
    exact add_le_add_left (all_more hk _) q

theorem poor_none {q q' : κ →₀ ℕ} (h : q' ≤ q) (v : Field κ W) : poor (W := W) q' (adjoint (take (W := W) q) v) = 0 := by
  obtain ⟨p, rfl⟩ := exists_add_of_le h
  have f : ∀ z : Field κ W, take (W := W) q' (adjoint (take (W := W) q') z) = z := fun z => by
    rw [← ContinuousLinearMap.mul_apply, take_full, ContinuousLinearMap.one_apply]
  rw [add_comm q' p, put_parts, ContinuousLinearMap.mul_apply, poor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, f, sub_self]

theorem whole (k : κ) {z : Field κ W} (h : poor (W := W) (Finsupp.single k 1) z = 0) : z = adjoint (hand (W := W) k) (hand (W := W) k z) := by
  rw [poor_sub, ← hand_take k] at h
  exact eq_of_sub_eq_zero h

theorem slips (p : κ →₀ ℕ) (k : κ) {z : Field κ W} (h : z = adjoint (hand (W := W) k) (hand (W := W) k z)) : hand (W := W) k (adjoint (take (W := W) p) z) = adjoint (take (W := W) p) (hand (W := W) k z) := by
  generalize hy : hand (W := W) k z = y at h ⊢
  rw [h, hand_take k, put_put p (Finsupp.single k 1) y, ← hand_take k]
  have := again (W := W) k (adjoint (take (W := W) p) y)
  rwa [← hand_take k] at this

/-- **Counts do not notice quanta that are put in**, as long as there are as many quanta as counts. -/
theorem passes (u : κ → E) {s : Finset κ} {N : ℕ} {v : Field κ W} (rich : ∀ q ≤ all s N, poor q v = 0) (p : κ →₀ ℕ) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)) (hl : l.length ≤ N) : counts f u s l (adjoint (take p) v) = adjoint (take p) (counts f u s l v) := by
  classical
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.length_cons] at hl
    rw [counts, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih (Nat.le_of_succ_le hl), count, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
    congr 1
    set z := counts f u s l v
    have none : poor (Finsupp.single k 1) z = 0 := by
      have := poor_counts (f := f) u (s := s) (Φ := v) (η := 0) l (Finsupp.single k 1) fun q' hq' => by
        rw [rich q' (hq'.trans ((all_more hk _).trans (Finset.sum_le_sum fun i _ => Finsupp.single_le_single.mpr hl))), norm_zero]
      rw [mul_zero] at this
      exact norm_le_zero_iff.mp this
    exact slips p k (whole k none)

/-- **What counters find is a classical wave that moves, picked at random.** There is one finite family of classical waves with weights that belongs to `Φ`. Take any list of at most `N` counts, at any places and times, for any shapes `u` of the waves. The chance of all these counts together is the average, over the family, of the product of the squared values of the wave at these places and times, up to `e` in units of the largest value. -/
def Seen (E : Type*) [AddCommGroup E] [Module ℂ E] (f : κ → ℝ) (s : Finset κ) (N : ℕ) (Φ : Field κ W) (e : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (w : J → κ → ℂ), (∀ j, 0 ≤ c j) ∧ (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, c j = 1 ∧
    ∀ (u : κ → E) (l : List ((E →ₗ[ℂ] ℂ) × ℝ)), l.length ≤ N → |‖counts f u s l Φ‖ ^ 2 - ∑ j, c j * ‖values f u s (w j) l‖ ^ 2| ≤ e * sizes u s l ^ 2

/-- **The comparison for a field.** A state of a field is a mixture of finitely many states in which the hands of the waves in `s` have sharp values, up to `y` in the mean square. The mixture shows what `Φ` shows, for everything that does not notice quanta that are put in. -/
theorem mix [DecidableEq κ] (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) {y : ℝ} (y0 : 0 < y) : ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ), (∀ j k, ‖w j k‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧ (∀ k ∈ s, ∑ j, ‖hand (W := W) k (χ j) - w j k • χ j‖ ^ 2 ≤ y ^ 2) ∧
    ∀ (A : Field κ W →L[ℂ] Field κ W) (a r : ℝ), (∀ p, |‖A (adjoint (take (W := W) p) Φ)‖ ^ 2 - a| ≤ r) → |∑ j, ‖A (χ j)‖ ^ 2 - a| ≤ r := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 / y) ^ 2)
  have L0 : (0 : ℝ) < L := lt_of_le_of_lt (sq_nonneg _) hL
  have L1 : L ≠ 0 := by rintro rfl; simp at L0
  have few : 4 / (L : ℝ) ≤ y ^ 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hL
    rw [div_le_iff₀ L0]
    linarith
  obtain ⟨J, i, χ, z, z1, -, -, near, seen⟩ := compared (p := fun _ => (1 : Field κ W →L[ℂ] Field κ W)) (q := fun k => adjoint (hand (W := W) k)) (fun k => Anyclocks.single (back_less k)) (fun j k => by
    rw [Anyclocks.alone, Anyclocks.alone]
    exact backs_com j k) L1 Φ s
  simp only [Anyclocks.alone, one, one_pow, mul_one] at near seen
  have re : ∀ (A : Field κ W →L[ℂ] Field κ W) v, ⟪A v, A v⟫_ℂ = ((‖A v‖ ^ 2 : ℝ) : ℂ) := fun A v => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have shows : ∀ (A : Field κ W →L[ℂ] Field κ W) (a r : ℝ), (∀ p, |‖A (adjoint (take (W := W) p) Φ)‖ ^ 2 - a| ≤ r) → |∑ j, ‖A (χ j)‖ ^ 2 - a| ≤ r := fun A a r h => by
    have := seen A A a r fun Y hY => by
      obtain ⟨p, rfl⟩ := steps_back hY
      rw [re, ← Complex.ofReal_sub, Complex.norm_real]
      exact h p
    simp only [re] at this
    rwa [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real] at this
  refine ⟨J, i, χ, fun j k => conj (z j k), fun j k => by rw [RCLike.norm_conj, z1], ?_, fun k hk => ?_, shows⟩
  · have := shows 1 1 0 fun p => by rw [ContinuousLinearMap.one_apply, put_norm, one]; simp
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · have m : ∀ j, ‖hand (W := W) k (χ j) - conj (z j k) • χ j‖ ≤ ‖adjoint (hand (W := W) k) (χ j) - z j k • χ j‖ := fun j => mirror (V := Field κ W) (a := hand (W := W) k) (hand_less k) (hand_full k) (χ j) (z1 j k)
    exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (m j) 2).trans ((near k hk).trans few)

/-- Quanta that are put in change the chance of a list of counts by at most `4 ε`, if there are as many quanta as counts except with a chance of at most `ε ^ 2`. -/
theorem unnoticed (u : κ → E) {s : Finset κ} {Φ : Field κ W} (one : ‖Φ‖ = 1) {N : ℕ} {ε : ℝ} (e0 : 0 ≤ ε) (quanta : 1 - ε ^ 2 ≤ ‖take (W := W) (all s N) Φ‖ ^ 2) {l : List ((E →ₗ[ℂ] ℂ) × ℝ)} (hl : l.length ≤ N) (p : κ →₀ ℕ) : |‖counts f u s l (adjoint (take (W := W) p) Φ)‖ ^ 2 - ‖counts f u s l Φ‖ ^ 2| ≤ 4 * ε * sizes u s l ^ 2 := by
  have XC := counts_small (W := W) (f := f) u s l
  have C0 := sizes_nonneg u s l
  -- the part with enough quanta
  obtain ⟨v, hv⟩ : ∃ v, v = adjoint (take (W := W) (all s N)) (take (W := W) (all s N) Φ) := ⟨_, rfl⟩
  have pass := passes (f := f) u (s := s) (N := N) (v := v) (fun q hq => by rw [hv]; exact poor_none hq _) p l hl
  have near : ‖Φ - v‖ ≤ ε := by
    refine le_of_sq_le_sq ?_ e0
    have := poor_norm (all s N) Φ
    rw [one, poor_sub, ← hv] at this
    rw [this]
    linarith
  have n1 := XC (adjoint (take (W := W) p) Φ)
  have n2 := XC Φ
  have a := XC (adjoint (take (W := W) p) (Φ - v))
  rw [put_norm, map_sub, map_sub, pass] at a
  have b := XC (Φ - v)
  rw [map_sub] at b
  have a' := ((abs_norm_sub_norm_le _ _).trans a).trans (mul_le_mul_of_nonneg_left near C0)
  have b' := ((abs_norm_sub_norm_le _ _).trans b).trans (mul_le_mul_of_nonneg_left near C0)
  rw [put_norm] at a'
  rw [put_norm, one, mul_one] at n1
  rw [one, mul_one] at n2
  generalize hA : ‖counts f u s l (adjoint (take (W := W) p) Φ)‖ = A at *
  generalize h : ‖counts f u s l Φ‖ = B at *
  have B0 : 0 ≤ B := h ▸ norm_nonneg _
  have d : |A - B| ≤ 2 * (sizes u s l * ε) := by
    rw [abs_le] at a' b' ⊢
    constructor <;> linarith [a'.1, a'.2, b'.1, b'.2]
  have A0 : 0 ≤ A := hA ▸ norm_nonneg _
  have C0' : 0 ≤ sizes u s l * ε := mul_nonneg C0 e0
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg A0 B0)]
  calc _ ≤ (sizes u s l + sizes u s l) * (2 * (sizes u s l * ε)) := mul_le_mul (add_le_add n1 n2) d (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Values that are nearly shown in each part give the chances nearly. -/
theorem valued {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J : Type} [Fintype J] {χ : J → V} (sum : ∑ j, ‖χ j‖ ^ 2 = 1) (X : V →L[ℂ] V) {C D : ℝ} (C0 : 0 ≤ C) (D0 : 0 ≤ D) (XC : ∀ v, ‖X v‖ ≤ C * ‖v‖) (v : J → ℂ) (vC : ∀ j, ‖v j‖ ≤ C) (g : ∑ j, ‖X (χ j) - v j • χ j‖ ^ 2 ≤ D ^ 2) : |∑ j, ‖X (χ j)‖ ^ 2 - ∑ j, ‖χ j‖ ^ 2 * ‖v j‖ ^ 2| ≤ 2 * C * D := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ j, |‖X (χ j)‖ ^ 2 - ‖χ j‖ ^ 2 * ‖v j‖ ^ 2| ≤ 2 * C * (‖χ j‖ * ‖X (χ j) - v j • χ j‖) := fun j => by
    have h1 := abs_norm_sub_norm_le (X (χ j)) (v j • χ j)
    have h2 := XC (χ j)
    have h3 := mul_le_mul_of_nonneg_right (vC j) (norm_nonneg (χ j))
    rw [norm_smul] at h1
    rw [← mul_pow, mul_comm ‖χ j‖ ‖v j‖, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X (χ j)‖ + ‖v j‖ * ‖χ j‖)]
    calc _ ≤ (C * ‖χ j‖ + C * ‖χ j‖) * _ := mul_le_mul (add_le_add h2 h3) h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  rw [← Finset.mul_sum]
  have c := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖χ j‖) fun j => ‖X (χ j) - v j • χ j‖
  rw [sum, Real.sqrt_one, one_mul] at c
  have d := Real.sqrt_le_sqrt g
  rw [Real.sqrt_sq D0] at d
  exact mul_le_mul_of_nonneg_left (c.trans d) (by positivity)

/-- **For counters of quanta, every state of a field is a classical wave that moves, picked at random, if there are enough quanta.** Enough means: in each wave of `s` there are as many quanta as are counted, except with a chance of at most `ε ^ 2`. The error is `x + 4 ε`, where `x` can be as small as one likes. So counts at two places and times are connected in the way in which a moving wave connects them. This holds for every state, and so also for a state that never changes. -/
theorem counters [DecidableEq κ] (E : Type*) [AddCommGroup E] [Module ℂ E] (f : κ → ℝ) (s : Finset κ) {Φ : Field κ W} (one : ‖Φ‖ = 1) (N : ℕ) {ε : ℝ} (e0 : 0 ≤ ε) (quanta : 1 - ε ^ 2 ≤ ‖take (all s N) Φ‖ ^ 2) {x : ℝ} (x0 : 0 < x) : Seen E f s N Φ (x + 4 * ε) := by
  have y0 : 0 < x / (2 * N + 1) := by positivity
  have yx : 2 * N * (x / (2 * N + 1)) ≤ x := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  generalize x / (2 * N + 1) = y at y0 yx
  obtain ⟨J, i, χ, w, w1, sum, goes, shows⟩ := mix (W := W) s one y0
  refine ⟨J, i, fun j => ‖χ j‖ ^ 2, w, fun j => sq_nonneg _, w1, sum, fun u l hl => ?_⟩
  have C0 := sizes_nonneg u s l
  have a := shows (counts f u s l) _ _ (unnoticed (f := f) u one e0 quanta hl)
  have lN : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have g := (counts_goes (f := f) u w1 y0.le goes l).trans (pow_le_pow_left₀ (by positivity) (by gcongr : l.length * sizes u s l * y ≤ N * sizes u s l * y) 2)
  have b := valued sum (counts f u s l) C0 (by positivity) (counts_small u s l) (fun j => values f u s (w j) l) (fun j => values_small u s (w1 j) l) g
  have tri := abs_sub_le (‖counts f u s l Φ‖ ^ 2) (∑ j, ‖counts f u s l (χ j)‖ ^ 2) (∑ j, ‖χ j‖ ^ 2 * ‖values f u s (w j) l‖ ^ 2)
  rw [abs_sub_comm] at a
  have := mul_le_mul_of_nonneg_right yx (sq_nonneg (sizes u s l))
  refine tri.trans ((add_le_add a b).trans ?_)
  linarith

/-- **The share of the exceptions.** Look at all states of length one with the energy `e`. The share of them in which counters do not find a randomly chosen moving wave, up to the error `x + 4 ε`, is at most `(1 - r) / ε ^ 2`. Here `r` is the number of independent states with the energy `e` less the energy of `N` quanta in each wave of `s`, divided by the number of states with the energy `e`. -/
theorem exceptions [DecidableEq κ] (E : Type*) [AddCommGroup E] [Module ℂ E] (R : ℝ → W ≃ₗᵢ[ℂ] W) (s : Finset κ) {e : ℝ} [FiniteDimensional ℂ (shell (law (W := W) f R) e)] {Ψ : shell (law (W := W) f R) e} (one : ‖Ψ‖ = 1) (N : ℕ) {ε : ℝ} (e0 : 0 < ε) {x : ℝ} (x0 : 0 < x) :
    share Ψ (fun v => ¬ Seen (W := W) E f s N v (x + 4 * ε)) ≤ (1 - states (law (W := W) f R) (e - N * ∑ k ∈ s, f k) / states (law (W := W) f R) e) / ε ^ 2 := by
  have n := nearly_all (c := take (W := W) (all s N)) (ω := -energy f (all s N)) (take_less _) (take_full _) (take_ticks R _) one (pow_pos e0 2) (P := fun v => Seen (W := W) E f s N v (x + 4 * ε)) fun v _ v1 hh =>
    counters E f s v1 N e0.le hh x0
  rwa [all_energy, ← sub_eq_add_neg] at n

end counters

#print axioms take_full
#print axioms take_less
#print axioms hand_less
#print axioms back_less
#print axioms hands_com
#print axioms backs_com
#print axioms put_put
#print axioms again
#print axioms put_parts
#print axioms sizes_nonneg
#print axioms count_com
#print axioms counts_com
#print axioms count_small
#print axioms counts_small
#print axioms values_small
#print axioms counts_goes
#print axioms poor_sub
#print axioms poor_norm
#print axioms poor_hand
#print axioms all_more
#print axioms poor_counts
#print axioms poor_none
#print axioms whole
#print axioms slips
#print axioms passes
#print axioms mix
#print axioms unnoticed
#print axioms valued
#print axioms counters
#print axioms exceptions
end Counters
