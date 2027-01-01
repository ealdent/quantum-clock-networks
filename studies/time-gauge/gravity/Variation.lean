import VariationBasic

/-!
# Inverse volume and first variation under the mean

The compact-cell estimate controls the difference quotient of the mean
directly. No interchange rule for formal variations is assumed.
-/

noncomputable section
namespace TorusSpace.Variation
open Filter Set
open scoped Topology

variable {F G : ℝ → R} {f : R}

private theorem root_zero {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (-1 / 2 : ℝ) * (Real.sqrt a)⁻¹ ^ 3 * d =
      -d / (Real.sqrt a * Real.sqrt a * (Real.sqrt a + Real.sqrt a)) := by
  have hs := Real.sqrt_pos.mpr ha
  field_simp
  ring

private theorem root_step {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0) :
    ((Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹) / t =
      -((a-b) / t) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
  have u := Real.sqrt_pos.mpr ha
  have v := Real.sqrt_pos.mpr hb
  field_simp
  nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- The curve need only agree with the inverse square root near zero.
    Positivity on the central slice suffices for all denominators. -/
theorem invSqrt (h : Variation F f) (p : ∀ x, 0 < eval x (F 0))
    (e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, eval x (G t) = (Real.sqrt (eval x (F t)))⁻¹) :
    Variation G (((-1 / 2 : ℝ) • (G 0 ^ 3)) * f) := by
  intro x
  let u := fun y : ℝ × Point => Real.sqrt (eval y.2 (F y.1))
  let v := fun y : ℝ × Point => Real.sqrt (eval y.2 (F 0))
  have hu : ContinuousAt u (0,x) := Real.continuous_sqrt.continuousAt.comp (h.joint x)
  have hv : ContinuousAt v (0,x) := Real.continuous_sqrt.continuousAt.comp (fixed (F 0) x)
  have nz : u (0,x) * v (0,x) * (u (0,x) + v (0,x)) ≠ 0 := by
    dsimp [u,v]
    have q := Real.sqrt_pos.mpr (p x)
    positivity
  refine ((h x).neg.div ((hu.mul hv).mul (hu.add hv)) nz).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually e,
    continuousAt_fst.tendsto.eventually (h.positive p)] with y he hp
  dsimp [u,v]
  by_cases hy : y.1 = 0
  · rw [hy, secant_zero, secant_zero, map_mul, map_smul, smul_eq_mul, map_pow,
      e.self_of_nhds]
    exact root_zero (p _) _
  · rw [secant_eval _ _ _ hy, secant_eval _ _ _ hy, he, e.self_of_nhds]
    exact root_step (hp _) (p _) hy

private theorem linear_derivative (F : ℝ → R) (f : R) (L : R →ₗ[ℝ] ℝ)
    (h : Tendsto (fun t => L (secant F f t)) (𝓝 0) (𝓝 (L f))) :
    HasDerivAt (fun t => L (F t)) (L f) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add, secant, if_neg (show t ≠ 0 from ht), map_smul, map_sub]

theorem pointwise (h : Variation F f) (x : Point) :
    HasDerivAt (fun t => eval x (F t)) (eval x f) 0 := by
  apply linear_derivative F f (eval x).toLinearMap
  have c : ContinuousAt (fun t => (t, x)) (0 : ℝ) := by fun_prop
  simpa [Function.comp_def] using ((h x).comp (f := fun t : ℝ => (t, x)) c).tendsto

/-- A uniform estimate over the entire cover, using periodicity. -/
theorem uniform (h : Variation F f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |eval x (secant F f t - f)| < ε := by
  apply uniform_cell (fun t => secant F f t - f) (fun v => |v| < ε)
  intro x
  have c : ContinuousAt (fun y : ℝ × Point => |eval y.2 (secant F f y.1 - f)|) (0,x) := by
    simpa only [map_sub] using ((h x).sub (fixed f x)).abs
  exact c.tendsto.eventually (gt_mem_nhds (by simp [he]))

private theorem bound (a : R) {ε : ℝ} (h : ∀ x, |eval x a| < ε) : |avg a| < ε := by
  have l := avg_pos (ε • (1:R) + a) (fun x => by
    rw [map_add, map_smul, map_one, smul_eq_mul, mul_one]
    linarith [(abs_lt.mp (h x)).1])
  have u := avg_pos (ε • (1:R) - a) (fun x => by
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add, map_smul, avg_one, smul_eq_mul, mul_one] at l
  rw [map_sub, map_smul, avg_one, smul_eq_mul, mul_one] at u
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Genuine derivative of the normalized integral. -/
theorem average (h : Variation F f) : HasDerivAt (fun t => avg (F t)) (avg f) 0 := by
  apply linear_derivative F f avg
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.uniform he] with t ht
  rw [Real.dist_eq, ← map_sub]
  exact bound _ ht

#print axioms invSqrt
#print axioms pointwise
#print axioms uniform
#print axioms average
end TorusSpace.Variation
