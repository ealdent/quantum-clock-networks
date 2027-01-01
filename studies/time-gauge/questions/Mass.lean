import Tame

/- The state of the fields with mass. In a universe that grows evenly, a field with a mass that is large enough comes to rest: times the square root of the volume it is a bell curve that does not change. Here is such a state, cut off at a distance that grows with the time. -/
namespace Mass
open Kasner MeasureTheory Filter Metric Flight Founded Drift Hubble Rescale Tame Origin
open scoped Topology

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

/-- One up to `1 / 2`, zero from `1` on, and smooth. -/
noncomputable def plateau (s : ℝ) : ℝ := cube (1 - cube (4 * s ^ 2 - 1))

theorem plateau_smooth : ContDiff ℝ 2 plateau := cube_smooth.comp (contDiff_const.sub (cube_smooth.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)))

theorem cube_zero {s : ℝ} (h : s ≤ 0) : cube s = 0 := by unfold cube; rw [max_eq_left h]; norm_num

theorem cube_mono {s t : ℝ} (h : s ≤ t) : cube s ≤ cube t := pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h) 3

theorem cube_pos (s : ℝ) : 0 ≤ cube s := pow_nonneg (le_max_left _ _) 3

theorem plateau_one {s : ℝ} (h : |s| ≤ 1 / 2) : plateau s = 1 := by
  have : s ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  unfold plateau
  rw [cube_zero (by linarith : 4 * s ^ 2 - 1 ≤ 0), sub_zero]; unfold cube; norm_num

theorem plateau_zero {s : ℝ} (h : 1 ≤ |s|) : plateau s = 0 := by
  have : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith
  refine cube_zero ?_
  have := cube_mono (by linarith : (1 : ℝ) ≤ 4 * s ^ 2 - 1)
  have o : cube 1 = 1 := by unfold cube; norm_num
  linarith

theorem plateau_pos (s : ℝ) : 0 ≤ plateau s := cube_pos _

theorem plateau_anti {s t : ℝ} (h : |s| ≤ |t|) : plateau t ≤ plateau s := by
  have := sq_le_sq.mpr h
  exact cube_mono (by linarith [cube_mono (by linarith : 4 * s ^ 2 - 1 ≤ 4 * t ^ 2 - 1)])

/-- The same for all fields. -/
noncomputable def table (z : K → ℝ) : ℂ := ((∏ k, plateau (z k) : ℝ) : ℂ)

omit [DecidableEq K] in
theorem table_smooth : ContDiff ℝ 2 (table (K := K)) := coe_smooth (contDiff_prod fun k _ => plateau_smooth.comp (contDiff_apply ℝ ℝ k))

omit [DecidableEq K] in
theorem table_zero {z : K → ℝ} {k : K} (h : 1 ≤ |z k|) : table z = 0 := by
  unfold table; rw [Finset.prod_eq_zero (Finset.mem_univ k) (plateau_zero h), Complex.ofReal_zero]

omit [DecidableEq K] in
theorem table_out : HasCompactSupport (table (K := K)) := HasCompactSupport.intro (isCompact_closedBall 0 1) fun z h => by
  by_contra q
  refine h ?_
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  by_contra r
  exact q (table_zero (not_le.mp r).le)

/-- Where a field is small the table is flat. -/
theorem table_flat {z : K → ℝ} {k : K} (h : |z k| < 1 / 2) : slope k table z = 0 := by
  have c : Continuous fun s : ℝ => |z k + s| := (continuous_const.add continuous_id).abs
  have e : ∀ᶠ s : ℝ in 𝓝 0, |z k + s| < 1 / 2 := c.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  refine slope_of ((hasDerivAt_const (0 : ℝ) (table z)).congr_of_eventuallyEq ?_)
  filter_upwards [e] with s hs
  unfold table
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  show plateau (z l + s * dir k l) = _
  by_cases q : l = k
  · subst q; rw [dir_at, if_pos rfl, mul_one, plateau_one hs.le, plateau_one h.le]
  · rw [dir_at, if_neg q, mul_zero, add_zero]

/-- The same for the slopes of the slope. -/
theorem table_flat' {z : K → ℝ} {k : K} (h : |z k| < 1 / 2) (l : K) : slope l (slope k table) z = 0 := by
  have c : Continuous fun s : ℝ => |(z + s • dir l) k| := ((continuous_apply k).comp (by fun_prop : Continuous fun s : ℝ => z + s • dir l)).abs
  have e : ∀ᶠ s : ℝ in 𝓝 0, |(z + s • dir l) k| < 1 / 2 := c.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  refine slope_of ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [e] with s hs
  exact table_flat hs

/-- The fields. -/
def high (y : I ⊕ K → ℝ) : K → ℝ := fun k => y (Sum.inr k)

omit [Fintype I] [Fintype K] in
theorem low_step (i : I) (y : I ⊕ K → ℝ) (s : ℝ) : low (y + s • dir (Sum.inl i)) = low y + s • dir i := funext fun j => by
  show y (Sum.inl j) + s * dir (Sum.inl i : I ⊕ K) (Sum.inl j) = y (Sum.inl j) + s * dir i j
  simp [dir_at]

omit [Fintype I] [Fintype K] in
theorem low_stay (k : K) (y : I ⊕ K → ℝ) (s : ℝ) : low (y + s • dir (Sum.inr k)) = low y := funext fun j => by
  show y (Sum.inl j) + s * dir (Sum.inr k : I ⊕ K) (Sum.inl j) = y (Sum.inl j)
  simp [dir_at]

omit [Fintype I] [Fintype K] in
theorem high_step (k : K) (y : I ⊕ K → ℝ) (s : ℝ) : high (y + s • dir (Sum.inr k)) = high y + s • dir k := funext fun j => by
  show y (Sum.inr j) + s * dir (Sum.inr k : I ⊕ K) (Sum.inr j) = y (Sum.inr j) + s * dir k j
  simp [dir_at]

omit [Fintype I] [Fintype K] in
theorem high_stay (i : I) (y : I ⊕ K → ℝ) (s : ℝ) : high (y + s • dir (Sum.inl i)) = high y := funext fun j => by
  show y (Sum.inr j) + s * dir (Sum.inl i : I ⊕ K) (Sum.inr j) = y (Sum.inr j)
  simp [dir_at]

omit [Fintype I] [Fintype K] in
theorem slope_low (i : I) (F : (I → ℝ) → ℂ) (y : I ⊕ K → ℝ) : slope (Sum.inl i) (fun y => F (low y)) y = slope i F (low y) := by unfold Flight.slope; simp only [low_step]

omit [Fintype I] [Fintype K] in
theorem slope_low' (k : K) (F : (I → ℝ) → ℂ) (y : I ⊕ K → ℝ) : slope (Sum.inr k) (fun y => F (low y)) y = 0 := by unfold Flight.slope; simp only [low_stay]; exact deriv_const _ _

omit [Fintype I] [Fintype K] in
theorem slope_high (k : K) (F : (K → ℝ) → ℂ) (y : I ⊕ K → ℝ) : slope (Sum.inr k) (fun y => F (high y)) y = slope k F (high y) := by unfold Flight.slope; simp only [high_step]

omit [Fintype I] [Fintype K] in
theorem slope_high' (i : I) (F : (K → ℝ) → ℂ) (y : I ⊕ K → ℝ) : slope (Sum.inl i) (fun y => F (high y)) y = 0 := by unfold Flight.slope; simp only [high_stay]; exact deriv_const _ _

omit [Fintype I] in
theorem slope_shift (i : I) (g : (I → ℝ) → ℂ) (z x : I → ℝ) : slope i (fun x => g (x - z)) x = slope i g (x - z) := by
  unfold Flight.slope; congr 1; funext s; show g (x + s • dir i - z) = _; rw [add_sub_right_comm]

omit [Fintype K] in
theorem slope_scale {g : (K → ℝ) → ℂ} {k : K} {b : ℝ} {z : K → ℝ} (h : HasDerivAt (fun s : ℝ => g (b • z + s • dir k)) (slope k g (b • z)) 0) : slope k (fun z => g (b • z)) z = b * slope k g (b • z) := by
  have l : HasDerivAt (fun s : ℝ => b * s) b 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
  have h' : HasDerivAt (fun s : ℝ => g (b • z + s • dir k)) (slope k g (b • z)) (b * 0) := by rwa [mul_zero]
  have := h'.scomp (0 : ℝ) l
  rw [Complex.real_smul] at this
  refine slope_of (this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  show g _ = g _
  rw [smul_add, smul_smul]

variable {r : ℝ} {d : I → ℝ}

/-- A smooth state of the sizes, carried along. -/
theorem part_mild : ∀ (n : ℕ) {g : (I → ℝ) → ℂ}, ContDiff ℝ n g → HasCompactSupport g → Mild r d n fun t (y : I ⊕ K → ℝ) => g (low y - t • d) := by
  have b : ∀ {g : (I → ℝ) → ℂ}, Continuous g → HasCompactSupport g → Slow r d fun t (y : I ⊕ K → ℝ) => g (low y - t • d) := fun c s => by
    obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
    exact Slow.of C (Eventually.of_forall fun t y _ => hC _)
  intro n
  induction n with
  | zero => exact fun h s => b h.continuous s
  | succ n ih =>
    intro g h s
    push_cast at h
    have h1 : ContDiff ℝ 1 g := h.of_le le_add_self
    refine ⟨b h.continuous s, fun t => (h1.differentiable le_rfl).comp ((low_smooth (m := 1)).differentiable le_rfl |>.sub_const _), fun q => ?_⟩
    rcases q with i | k
    · rw [show (fun t => slope (Sum.inl i) fun y : I ⊕ K → ℝ => g (low y - t • d)) = fun t y => slope i g (low y - t • d) from funext fun t => funext fun y => by rw [slope_low i fun x => g (x - t • d), slope_shift]]
      exact ih (slope_smooth h i) (slope_out h1 s i)
    · rw [show (fun t => slope (Sum.inr k) fun y : I ⊕ K → ℝ => g (low y - t • d)) = fun _ _ => 0 from funext fun t => funext fun y => slope_low' k (fun x => g (x - t • d)) y]
      exact Mild.const n 0

theorem inv_mild : ∀ n : ℕ, Mild r d n fun t (_ : I ⊕ K → ℝ) => ((t⁻¹ : ℝ) : ℂ) := by
  have b : Slow r d fun t (_ : I ⊕ K → ℝ) => ((t⁻¹ : ℝ) : ℂ) := Slow.of 1 (by
    filter_upwards [eventually_ge_atTop 1] with t t1 y _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ t1)
  intro n
  cases n with
  | zero => exact b
  | succ n =>
    refine ⟨b, fun _ => differentiable_const _, fun q => ?_⟩
    rw [show (fun t => slope q fun _ : I ⊕ K → ℝ => ((t⁻¹ : ℝ) : ℂ)) = fun _ _ => 0 from funext fun _ => funext fun _ => deriv_const _ _]
    exact Mild.const n 0

/-- The cut that grows with the time. -/
theorem cut_mild : ∀ (n : ℕ) {g : (K → ℝ) → ℂ}, ContDiff ℝ n g → HasCompactSupport g → Mild r d n fun t (y : I ⊕ K → ℝ) => g (t⁻¹ • high y) := by
  have b : ∀ {g : (K → ℝ) → ℂ}, Continuous g → HasCompactSupport g → Slow r d fun t (y : I ⊕ K → ℝ) => g (t⁻¹ • high y) := fun c s => by
    obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
    exact Slow.of C (Eventually.of_forall fun t y _ => hC _)
  intro n
  induction n with
  | zero => exact fun h s => b h.continuous s
  | succ n ih =>
    intro g h s
    push_cast at h
    have h1 : ContDiff ℝ 1 g := h.of_le le_add_self
    have hs : ∀ t : ℝ, Differentiable ℝ fun y : I ⊕ K → ℝ => t⁻¹ • high y := fun t => (differentiable_pi.mpr fun k => differentiable_apply _ : Differentiable ℝ (high : (I ⊕ K → ℝ) → K → ℝ)).const_smul t⁻¹
    refine ⟨b h.continuous s, fun t => (h1.differentiable le_rfl).comp (hs t), fun q => ?_⟩
    rcases q with i | k
    · rw [show (fun t => slope (Sum.inl i) fun y : I ⊕ K → ℝ => g (t⁻¹ • high y)) = fun _ _ => 0 from funext fun t => funext fun y => slope_high' i (fun z => g (t⁻¹ • z)) y]
      exact Mild.const n 0
    · rw [show (fun t => slope (Sum.inr k) fun y : I ⊕ K → ℝ => g (t⁻¹ • high y)) = fun t y => ((t⁻¹ : ℝ) : ℂ) * slope k g (t⁻¹ • high y) from funext fun t => funext fun y => by
        rw [slope_high k fun z => g (t⁻¹ • z), slope_scale (slopes (h1.differentiable le_rfl) k _)]]
      exact (inv_mild n).mul (ih (slope_smooth h k) (slope_out h1 s k))

/-- The state of the fields at rest. -/
noncomputable def bell (ζ : K → ℂ) (y : I ⊕ K → ℝ) : ℂ := Complex.exp (-(1 / 2) * ∑ k, ζ k * (y (Sum.inr k) : ℂ) ^ 2)

variable {ζ : K → ℂ}

omit [DecidableEq I] [DecidableEq K] in
theorem bell_smooth {m : WithTop ℕ∞} : ContDiff ℝ m (bell (I := I) ζ) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun _ _ => contDiff_const.mul ((coe_smooth (contDiff_apply ℝ ℝ _)).pow 2)))

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem bell_norm (y : I ⊕ K → ℝ) : ‖bell ζ y‖ = Real.exp (-(1 / 2) * ∑ k, (ζ k).re * y (Sum.inr k) ^ 2) := by
  unfold bell
  rw [Complex.norm_exp]
  congr 1
  rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

omit [Fintype I] in
theorem bell_slope (k : K) (y : I ⊕ K → ℝ) : slope (Sum.inr k) (bell ζ) y = -(ζ k) * y (Sum.inr k) * bell ζ y := by
  have := ((HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (((coord (Sum.inr l) (Sum.inr k : I ⊕ K) y).ofReal_comp).fun_pow 2).const_mul (ζ l)).const_mul (-(1 / 2))).cexp
  refine (slope_of this).trans ?_
  simp only [zero_smul, add_zero, dir_at, Sum.inr.injEq]
  have e : ∑ l, ζ l * ((2 : ℕ) * (y (Sum.inr l) : ℂ) ^ (2 - 1) * ((if l = k then 1 else 0 : ℝ) : ℂ)) = 2 * ζ k * y (Sum.inr k) := by
    rw [Finset.sum_eq_single k (fun l _ n => by rw [if_neg n]; simp) (fun n => absurd (Finset.mem_univ k) n), if_pos rfl]; push_cast; ring
  rw [e]
  unfold bell; ring

omit [Fintype I] in
theorem bell_slope' (i : I) (y : I ⊕ K → ℝ) : slope (Sum.inl i) (bell ζ) y = 0 := slope_high' i (fun z => Complex.exp (-(1 / 2) * ∑ k, ζ k * (z k : ℂ) ^ 2)) y

theorem bell_mild (pos : ∀ k, 0 < (ζ k).re) : ∀ n : ℕ, Mild r d n fun _ : ℝ => bell (I := I) ζ := by
  have b : Slow r d fun _ : ℝ => bell (I := I) ζ := Slow.of 1 (Eventually.of_forall fun t y _ => by
    rw [bell_norm, Real.exp_le_one_iff]
    have : 0 ≤ ∑ k, (ζ k).re * (y + t • (lift d : I ⊕ K → ℝ)) (Sum.inr k) ^ 2 := Finset.sum_nonneg fun k _ => mul_nonneg (pos k).le (sq_nonneg _)
    linarith)
  intro n
  induction n with
  | zero => exact b
  | succ n ih =>
    refine ⟨b, fun _ => (bell_smooth : ContDiff ℝ 1 _).differentiable le_rfl, fun q => ?_⟩
    rcases q with i | k
    · rw [show (fun _ : ℝ => slope (Sum.inl i) (bell ζ)) = fun _ _ => 0 from funext fun _ => funext fun y => bell_slope' i y]
      exact Mild.const n 0
    · rw [show (fun _ : ℝ => slope (Sum.inr k) (bell (I := I) ζ)) = fun _ y => -(ζ k) * y (Sum.inr k) * bell ζ y from funext fun _ => funext fun y => bell_slope k y]
      exact ((Mild.const n _).mul (Mild.field k n)).mul ih

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
/-- **Where the cut is not flat, the bell curve is very small.** -/
theorem edge (pos : ∀ k, 0 < (ζ k).re) {g : (K → ℝ) → ℂ} (c : Continuous g) (s : HasCompactSupport g) {k : K} (flat : ∀ z, |z k| < 1 / 2 → g z = 0) : Fast r d fun t (y : I ⊕ K → ℝ) => g (t⁻¹ • high y) * bell ζ y := by
  obtain ⟨C, hC⟩ := c.bounded_above_of_compact_support s
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine Fast.of (C := C) (c := (ζ k).re / 8) (by linarith [pos k]) ?_
  filter_upwards [eventually_ge_atTop 1] with t t1 y hy
  have t0 : 0 < t := by linarith
  generalize y + t • lift d = z
  by_cases q : |(t⁻¹ • high z) k| < 1 / 2
  · rw [flat _ q, zero_mul, norm_zero]; positivity
  rw [norm_mul]
  refine mul_le_mul (hC _) ?_ (norm_nonneg _) C0
  rw [bell_norm, Real.exp_le_exp]
  have a : t / 2 ≤ |z (Sum.inr k)| := by
    have q := not_lt.mp q
    rw [show (t⁻¹ • high z) k = t⁻¹ * z (Sum.inr k) from rfl, abs_mul, abs_of_pos (inv_pos.mpr t0), le_inv_mul_iff₀ t0] at q
    linarith
  have b : (ζ k).re * z (Sum.inr k) ^ 2 ≤ ∑ k, (ζ k).re * z (Sum.inr k) ^ 2 := Finset.single_le_sum (f := fun k => (ζ k).re * z (Sum.inr k) ^ 2) (fun l _ => mul_nonneg (pos l).le (sq_nonneg _)) (Finset.mem_univ k)
  have e : t / 4 ≤ z (Sum.inr k) ^ 2 := by rw [← sq_abs]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e (pos k).le]

#print axioms part_mild
#print axioms cut_mild
#print axioms bell_mild
#print axioms edge
end Mass
