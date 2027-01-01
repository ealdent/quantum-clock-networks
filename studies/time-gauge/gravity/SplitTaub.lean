import SplitTaubExpansion

/-! # A second-order constraint on tangents at a stationary zero -/
noncomputable section
namespace ADM.Split.Taub
open Finset Filter Repeat
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 620000
set_option maxRecDepth 2600

variable {ι : Type} {P : Block ι} {z v : ι → ℝ}

theorem quadratic_limit (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    {u : ℝ → ι → ℝ} (hu : Tendsto u (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun t => P.eval (line z (u t) t) / t^2) (𝓝[≠] 0)
      (𝓝 ((FlatPair.degree z 2 P).eval v)) :=
  degree_limit (stationary h₀ h₁) (t := id) tendsto_id hu

/-- A nonvanishing quadratic term excludes all nearby directions uniformly.
The inequality also holds at t = 0, where both sides vanish. -/
theorem cone_lower (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hv : (FlatPair.degree z 2 P).eval v ≠ 0) :
    ∀ᶠ p : ℝ × (ι → ℝ) in 𝓝 (0, v),
      p.1^2 * (|(FlatPair.degree z 2 P).eval v| / 2) ≤ |P.eval (line z p.2 p.1)| := by
  have h : Tendsto (fun p : ℝ × (ι → ℝ) => |remainder P z 2 p.1 p.2|) (𝓝 (0, v))
      (𝓝 |remainder P z 2 0 v|) := ((remainder_continuous P z 2).tendsto (0, v)).abs
  rw [remainder_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hv)))] with p hp
  rw [factor (stationary h₀ h₁), abs_mul, abs_of_nonneg (sq_nonneg p.1)]
  exact mul_le_mul_of_nonneg_left hp.le (sq_nonneg _)

/-- Constraint zeros accumulating at the point suffice, even when the
family is only specified along a refining sequence. -/
theorem tangent_zero_of_filter (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    {τ : Type*} {l : Filter τ} {t : τ → ℝ} {u : τ → ι → ℝ}
    (ht : Tendsto t l (𝓝[≠] 0)) (hu : Tendsto u l (𝓝 v))
    (h : ∃ᶠ i in l, P.eval (line z (u i) (t i)) = 0) :
    (FlatPair.degree z 2 P).eval v = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (degree_limit (stationary h₀ h₁) ht hu)
    tendsto_const_nhds
  exact h.mono fun i hi => by rw [hi, zero_div]

theorem tangent_zero (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    {u : ℝ → ι → ℝ} (hu : Tendsto u (𝓝[≠] 0) (𝓝 v))
    (h : ∃ᶠ t in 𝓝[≠] 0, P.eval (line z (u t) t) = 0) :
    (FlatPair.degree z 2 P).eval v = 0 :=
  tangent_zero_of_filter h₀ h₁ (t := id) tendsto_id hu h

variable {y : ℝ → ι → ℝ}

/-- Only the secant convergence is used. No second derivative of y enters. -/
theorem secant_limit (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hu : Tendsto (fun t : ℝ => t⁻¹ • (y t - z)) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun t => P.eval (y t) / t^2) (𝓝[≠] 0)
      (𝓝 ((FlatPair.degree z 2 P).eval v)) := by
  refine (quadratic_limit h₀ h₁ hu).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have he : line z (t⁻¹ • (y t - z)) t = y t := by
    funext a
    simp only [line, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_inv_cancel_left₀ (show t ≠ 0 from ht), add_sub_cancel]
  rw [he]

theorem curve_limit_apply (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hy : y 0 = z) (hd : ∀ a, HasDerivAt (fun t => y t a) (v a) 0) :
    Tendsto (fun t => P.eval (y t) / t^2) (𝓝[≠] 0)
      (𝓝 ((FlatPair.degree z 2 P).eval v)) := by
  apply secant_limit h₀ h₁
  apply tendsto_pi_nhds.mpr
  intro a
  simpa only [zero_add, hy, Pi.smul_apply, Pi.sub_apply] using (hd a).tendsto_slope_zero

theorem curve_zero_apply (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hy : y 0 = z) (hd : ∀ a, HasDerivAt (fun t => y t a) (v a) 0)
    (h : ∃ᶠ t in 𝓝[≠] 0, P.eval (y t) = 0) :
    (FlatPair.degree z 2 P).eval v = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (curve_limit_apply h₀ h₁ hy hd)
    tendsto_const_nhds
  exact h.mono fun t ht => by rw [ht, zero_div]

variable [Fintype ι]

theorem curve_limit (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hy : y 0 = z) (hd : HasDerivAt y v 0) :
    Tendsto (fun t => P.eval (y t) / t^2) (𝓝[≠] 0)
      (𝓝 ((FlatPair.degree z 2 P).eval v)) := by
  apply secant_limit h₀ h₁
  simpa only [zero_add, hy] using hd.tendsto_slope_zero

theorem curve_zero (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0)
    (hy : y 0 = z) (hd : HasDerivAt y v 0)
    (h : ∃ᶠ t in 𝓝[≠] 0, P.eval (y t) = 0) :
    (FlatPair.degree z 2 P).eval v = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq (curve_limit h₀ h₁ hy hd)
    tendsto_const_nhds
  exact h.mono fun t ht => by rw [ht, zero_div]

#print axioms quadratic_limit
#print axioms cone_lower
#print axioms tangent_zero_of_filter
#print axioms tangent_zero
#print axioms secant_limit
#print axioms curve_limit_apply
#print axioms curve_zero_apply
#print axioms curve_limit
#print axioms curve_zero

end ADM.Split.Taub
