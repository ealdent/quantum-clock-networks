import Residue

/- Where the states of heavy fields in a growing universe live, and how long they are. What dies out faster than every power of the time as a function also does so as a state. -/
namespace Extent
open Kasner MeasureTheory Filter Metric Typical Bare Beats Flight Founded Drift Hubble Rescale Tame Mass Heavy Residue Solved Generate
open scoped Topology InnerProductSpace ComplexConjugate

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (a : K → I → ℝ)

/-! ### Where the states live -/

/-- The places the state does not reach at the time `t`. -/
def Far (r : ℝ) (d : I → ℝ) (t : ℝ) (y : I ⊕ K → ℝ) : Prop := (∃ i, r < |y (Sum.inl i) - t * d i|) ∨ ∃ k, t < |y (Sum.inr k)|

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem near_of {r t : ℝ} {d : I → ℝ} {y : I ⊕ K → ℝ} (h : ¬Far r d t y) : Near r t (y - t • lift d) := by
  unfold Far at h
  push_neg at h
  exact ⟨fun i => h.1 i, fun k => by
    show |y (Sum.inr k) - t * 0| ≤ t
    rw [mul_zero, sub_zero]; exact h.2 k⟩

omit [DecidableEq I] [DecidableEq K] in
theorem far_of {r t : ℝ} {d : I → ℝ} (r0 : 0 ≤ r) (t0 : 0 ≤ t) {y : I ⊕ K → ℝ} (h : r + t * ‖d‖ + t < ‖y‖) : Far r d t y := by
  by_contra n
  unfold Far at n
  push_neg at n
  refine h.not_ge ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_)
  rcases b with i | k
  · have := n.1 i
    have q := norm_le_pi_norm d i
    rw [Real.norm_eq_abs] at q ⊢
    have p := abs_sub_abs_le_abs_sub (y (Sum.inl i)) (t * d i)
    rw [abs_mul, abs_of_nonneg t0] at p
    have := mul_le_mul_of_nonneg_left q t0
    linarith
  · have := n.2 k
    rw [Real.norm_eq_abs]
    have : 0 ≤ t * ‖d‖ := by positivity
    linarith

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem far_open (r : ℝ) (d : I → ℝ) (t : ℝ) : IsOpen {y : I ⊕ K → ℝ | Far r d t y} := by
  unfold Far
  simp only [Set.setOf_or, Set.setOf_exists]
  exact (isOpen_iUnion fun i => isOpen_lt continuous_const (by fun_prop)).union (isOpen_iUnion fun k => isOpen_lt continuous_const (by fun_prop))

omit [DecidableEq I] [DecidableEq K] in
/-- A function that is zero there has compact support. -/
theorem out {F : (I ⊕ K → ℝ) → ℂ} {r t : ℝ} {d : I → ℝ} (r0 : 0 ≤ r) (t0 : 0 ≤ t) (h : ∀ y, Far r d t y → F y = 0) : HasCompactSupport F :=
  HasCompactSupport.intro (isCompact_closedBall 0 (r + t * ‖d‖ + t)) fun y hy => h y (far_of r0 t0 (by rwa [mem_closedBall, dist_zero_right, not_le] at hy))

/-- The length of the flat state grows at most as a power of its size. -/
theorem flat_norm {B : Type*} [Fintype B] {t : ℝ} (t1 : 1 ≤ t) : ‖Tracks.flat (volume : Measure (B → ℝ)) t‖ ≤ (4 * t) ^ Fintype.card B := by
  have q : (1 : ℝ) ≤ (4 * t) ^ Fintype.card B := one_le_pow₀ (by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  have m : MeasurableSet (closedBall (0 : B → ℝ) (t + 1)) := measurableSet_closedBall
  have f : volume (closedBall (0 : B → ℝ) (t + 1)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  calc ‖Tracks.flat (volume : Measure (B → ℝ)) t‖ ^ 2 = ∫ x, ‖Tracks.flat (volume : Measure (B → ℝ)) t x‖ ^ 2 := Kasner.sq _
    _ ≤ ∫ x, (closedBall (0 : B → ℝ) (t + 1)).indicator (fun _ => (1 : ℝ)) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((integrable_indicator_iff m).mpr (integrableOn_const f)) (Eventually.of_forall fun x => ?_)
      show ‖((max 0 (min 1 (t + 1 - ‖x‖)) : ℝ) : ℂ)‖ ^ 2 ≤ _
      have a0 : 0 ≤ max 0 (min 1 (t + 1 - ‖x‖)) := le_max_left _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a0]
      by_cases h : x ∈ closedBall (0 : B → ℝ) (t + 1)
      · rw [Set.indicator_of_mem h]
        exact pow_le_one₀ a0 (max_le zero_le_one (min_le_left _ _))
      · rw [Set.indicator_of_notMem h]
        rw [mem_closedBall, dist_zero_right, not_le] at h
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]; norm_num
    _ = (2 * (t + 1)) ^ Fintype.card B := by
      rw [integral_indicator m, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_pi_closedBall _ (by linarith), ENNReal.toReal_ofReal (by positivity)]
    _ ≤ (4 * t) ^ Fintype.card B := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ ((4 * t) ^ Fintype.card B) ^ 2 := by nlinarith

omit [DecidableEq I] [DecidableEq K] in
/-- **What dies out faster than every power of the time also does so as a state.** -/
theorem swift {F : ℝ → (I ⊕ K → ℝ) → ℂ} {r : ℝ} {d : I → ℝ} (h : Fast r d F) : ∃ T B : ℝ, 1 ≤ T ∧ 0 ≤ B ∧ ∀ t, T ≤ t → ∀ e : State (volume : Measure (I ⊕ K → ℝ)), (∀ y, Far r d t y → e y = 0) → (∀ y, ‖e y‖ = ‖F t y‖) → ‖e‖ ≤ B / t ^ 2 := by
  obtain ⟨C, C0, b⟩ := h (Fintype.card (I ⊕ K) + 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp b
  refine ⟨max (max T 1) r, C * 4 ^ Fintype.card (I ⊕ K), (le_max_right T 1).trans (le_max_left _ _), by positivity, fun t ht e far he => ?_⟩
  have t1 : 1 ≤ t := ((le_max_right T 1).trans (le_max_left _ _)).trans ht
  have t0 : 0 < t := by linarith
  have tr : r ≤ t := (le_max_right _ _).trans ht
  have c0 : 0 ≤ C / t ^ (Fintype.card (I ⊕ K) + 2) := by positivity
  rw [← put_norm (-(t • lift d)) e]
  refine (Tracks.small (c := C / t ^ (Fintype.card (I ⊕ K) + 2)) (R := t) c0 (fun y => ?_) fun y hy => ?_).trans ?_
  · show ‖e (y - -(t • lift d))‖ ≤ _
    rw [sub_neg_eq_add]
    by_cases q : Far r d t (y + t • lift d)
    · rw [far _ q, norm_zero]; exact c0
    · have n := near_of q
      rw [add_sub_cancel_right] at n
      rw [he]; exact hT t (((le_max_left T 1).trans (le_max_left _ _)).trans ht) y n
  · show e (y - -(t • lift d)) = 0
    rw [sub_neg_eq_add]
    refine far _ ?_
    obtain ⟨b, hb⟩ : ∃ b, t < ‖y b‖ := by
      by_contra n; push_neg at n
      exact hy.not_ge ((pi_norm_le_iff_of_nonneg t0.le).mpr n)
    rw [Real.norm_eq_abs] at hb
    rcases b with i | k
    · exact Or.inl ⟨i, by show r < |y (Sum.inl i) + t * d i - t * d i|; rw [add_sub_cancel_right]; linarith⟩
    · exact Or.inr ⟨k, by show t < |y (Sum.inr k) + t * 0|; rwa [mul_zero, add_zero]⟩
  · refine (mul_le_mul_of_nonneg_left (flat_norm t1) c0).trans (le_of_eq ?_)
    rw [mul_pow, pow_add]; field_simp

/-! ### The constraint does not reach beyond the state -/

omit [Fintype I] in
theorem slope_null {f : (I → ℝ) → ℂ} {y : I → ℝ} (h : f =ᶠ[𝓝 y] 0) (b : I) : slope b f =ᶠ[𝓝 y] 0 := by
  filter_upwards [h.eventually_nhds] with z hz
  have l : Tendsto (fun s : ℝ => z + s • dir b) (𝓝 0) (𝓝 z) := by
    have : Continuous fun s : ℝ => z + s • dir b := by fun_prop
    simpa using this.tendsto 0
  have : (fun s : ℝ => f (z + s • dir b)) =ᶠ[𝓝 0] fun _ => 0 := l.eventually hz
  exact this.deriv_eq.trans (deriv_const _ _)

omit [Fintype I] in
theorem way_null {f : (I ⊕ K → ℝ) → ℂ} {y : I ⊕ K → ℝ} (h : f =ᶠ[𝓝 y] 0) (i : I) : way a i f =ᶠ[𝓝 y] 0 := by
  filter_upwards [slope_null h (Sum.inl i), h, eventually_all.mpr fun k => slope_null h (Sum.inr k)] with z h₁ h₂ h₃
  unfold way
  rw [h₁, h₂]
  simp only [h₃]; simp

theorem law_null {P : I → I → (I → ℝ) → ℝ} {W : (I ⊕ K → ℝ) → ℝ} {f : (I ⊕ K → ℝ) → ℂ} {y : I ⊕ K → ℝ} (h : f =ᶠ[𝓝 y] 0) : law a P W f y = 0 := by
  have w : ∀ i, way a i (fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y) y = 0 := fun i => (way_null a (f := fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y) (by
    filter_upwards [eventually_all.mpr fun j => way_null a h j] with z hz
    simp only [hz]; simp) i).eq_of_nhds
  unfold Rescale.law
  rw [Finset.sum_congr rfl fun i _ => w i, Finset.sum_congr rfl fun k _ => (slope_null (slope_null h (Sum.inr k)) (Sum.inr k)).eq_of_nhds, h.eq_of_nhds]
  simp

theorem law_cont {P : I → I → (I → ℝ) → ℝ} (sP : ∀ i j, ContDiff ℝ 1 (P i j)) {W : (I ⊕ K → ℝ) → ℝ} (cW : Continuous W) {f : (I ⊕ K → ℝ) → ℂ} (h : ContDiff ℝ 2 f) : Continuous (law a P W f) := by
  have s₁ : ∀ i, Continuous (way a i fun y => ∑ j, (P i j (low y) : ℂ) * way a j f y) := fun i => (way_smooth a (m := 0) (ContDiff.sum fun j _ => (coe_smooth ((sP i j).comp low_smooth)).mul (way_smooth a (m := 1) h j)) i).continuous
  have s₂ : ∀ k, Continuous (slope (Sum.inr k) (slope (Sum.inr k) f)) := fun k => (slope_smooth (m := 0) (slope_smooth (m := 1) h _) _).continuous
  exact ((continuous_finset_sum _ fun i _ => s₁ i).sub (continuous_const.mul (continuous_finset_sum _ fun k _ => s₂ k))).add ((Complex.continuous_ofReal.comp cW).mul h.continuous)

/-! ### Products of states -/

omit [DecidableEq I] [DecidableEq K] in
theorem low_cont : Continuous (low : (I ⊕ K → ℝ) → I → ℝ) := (low_smooth (m := 0)).continuous

omit [DecidableEq I] [DecidableEq K] in
theorem high_cont : Continuous (high : (I ⊕ K → ℝ) → K → ℝ) := (high_smooth (n := 0)).continuous

/-- A state of the sizes and a state of the fields, together, with a phase. -/
noncomputable def both {S : (I → ℝ) → ℝ} (cS : Continuous S) (f : State (volume : Measure (I → ℝ))) (q : State (volume : Measure (K → ℝ))) : State (volume : Measure (I ⊕ K → ℝ)) :=
  ⟨fun y => f (low y) * q (high y) * turned S y, ((f.2.1.comp low_cont).mul (q.2.1.comp high_cont)).mul (phase_cont.comp (cS.comp low_cont).neg), by
    refine HasCompactSupport.mul_right ?_
    refine HasCompactSupport.intro ((f.2.2.isCompact.prod q.2.2.isCompact).image (Homeomorph.sumPiEquivProdPi I K fun _ => ℝ).symm.continuous) fun y hy => ?_
    by_contra n
    refine hy ⟨(low y, high y), ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩, funext fun b => ?_⟩
    rcases b with i | k <;> rfl⟩

omit [DecidableEq I] [DecidableEq K] in
theorem both_norm {S : (I → ℝ) → ℝ} (cS : Continuous S) (f : State (volume : Measure (I → ℝ))) (q : State (volume : Measure (K → ℝ))) : ‖both cS f q‖ = ‖f‖ * ‖q‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Kasner.sq, Kasner.sq, Kasner.sq]
  let e := (MeasurableEquiv.sumPiEquivProdPi fun _ : I ⊕ K => ℝ).symm
  have m : MeasurePreserving e volume volume := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : I ⊕ K => ℝ
  rw [← m.integral_comp e.measurableEmbedding, ← integral_prod_mul, ← Measure.volume_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ‖f x.1 * q x.2 * phase (-S x.1)‖ ^ 2 = ‖f x.1‖ ^ 2 * ‖q x.2‖ ^ 2
  rw [norm_mul, phase_norm, mul_one, norm_mul, mul_pow]

variable {ζ : K → ℂ}

/-- The state of the fields at rest, cut off at the size `max t 1`. -/
noncomputable def calm (ζ : K → ℂ) (t : ℝ) : State (volume : Measure (K → ℝ)) := ⟨fun z => table ((max t 1)⁻¹ • z) * Complex.exp (-(1 / 2) * ∑ k, ζ k * (z k : ℂ) ^ 2), by
  have : Continuous (table (K := K)) := table_smooth.continuous
  fun_prop, by
  have : (max t 1)⁻¹ ≠ 0 := (inv_pos.mpr (lt_of_lt_of_le one_pos (le_max_right t 1))).ne'
  exact HasCompactSupport.mul_right (table_out.comp_smul this)⟩

omit [DecidableEq K] in
/-- The cut only takes away less and less. -/
theorem calm_norm (ζ : K → ℂ) (t : ℝ) : ‖calm ζ 1‖ ≤ ‖calm ζ t‖ := by
  classical
  have := Kasner.bound (x := calm ζ 1) (y := calm ζ t) zero_le_one fun z => by
    rw [one_mul]
    show ‖table ((max 1 1)⁻¹ • z) * _‖ ≤ ‖table ((max t 1)⁻¹ • z) * _‖
    rw [norm_mul, norm_mul, max_self, inv_one, one_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold table
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => plateau_pos _), abs_of_nonneg (Finset.prod_nonneg fun _ _ => plateau_pos _)]
    refine Finset.prod_le_prod (fun _ _ => plateau_pos _) fun k _ => plateau_anti ?_
    have : 0 < max t 1 := lt_of_lt_of_le one_pos (le_max_right t 1)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr this)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (le_max_right t 1))
  rwa [one_mul] at this

omit [DecidableEq K] in
theorem calm_pos (ζ : K → ℂ) : 0 < ‖calm ζ 1‖ := norm_pos_iff.mpr fun h => by
  have q : calm ζ 1 (0 : K → ℝ) = 0 := by rw [h]; rfl
  have : table ((max (1 : ℝ) 1)⁻¹ • (0 : K → ℝ)) * Complex.exp (-(1 / 2) * ∑ k, ζ k * (((0 : K → ℝ) k : ℝ) : ℂ) ^ 2) = 0 := q
  rcases mul_eq_zero.mp this with h | h
  · unfold table at h
    rw [smul_zero, Complex.ofReal_eq_zero, Finset.prod_eq_zero_iff] at h
    obtain ⟨k, -, hk⟩ := h
    rw [plateau_one (by simp)] at hk
    exact one_ne_zero hk
  · exact Complex.exp_ne_zero _ h

#print axioms swift
#print axioms law_null
#print axioms both_norm
#print axioms calm_pos
end Extent
