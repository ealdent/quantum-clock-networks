import GowdyOrbitLimitBase

/-! # The exact common-angle Gram formula in the infinite vacuum sector -/
noncomputable section
namespace ADM.Gowdy.OrbitLimit
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
open Real (sin cos exp)
open Beam (circumference circumference_pos)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

def term (X Y X' Y' : ℕ → ℝ) (θ : ℝ) (i : ℕ) : ℝ :=
  (X i - (cos (freq i * θ) * X' i + sin (freq i * θ) * Y' i))^2 +
  (Y i - (-sin (freq i * θ) * X' i + cos (freq i * θ) * Y' i))^2

def distanceSq (X Y X' Y' : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑' i, term X Y X' Y' θ i

private theorem circle_bound (x y u v φ : ℝ) :
    (x - (cos φ * u + sin φ * v))^2 + (y - (-sin φ * u + cos φ * v))^2 ≤
      2 * ((x^2+y^2) + (u^2+v^2)) := by
  have h : (cos φ * u + sin φ * v)^2 + (-sin φ * u + cos φ * v)^2 = u^2+v^2 := by
    linear_combination (u^2+v^2) * Real.sin_sq_add_cos_sq φ
  nlinarith only [h, sq_nonneg (x + (cos φ * u + sin φ * v)),
    sq_nonneg (y + (-sin φ * u + cos φ * v))]

variable {X Y X' Y' : ℕ → ℝ}

theorem term_summable (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (θ : ℝ) :
    Summable (term X Y X' Y' θ) := by
  refine Summable.of_nonneg_of_le (fun i => by unfold term; positivity) ?_ ((hs.add ht).mul_left 2)
  intro i
  exact circle_bound _ _ _ _ _

theorem distance_tendsto (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (θ : ℝ) :
    Tendsto (fun n => OrbitPack.distanceSq (Finset.range n) X Y X' Y' θ) atTop
      (𝓝 (distanceSq X Y X' Y' θ)) :=
  (term_summable hs ht θ).hasSum.tendsto_sum_nat

theorem gram (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (r θ : ℝ) :
    ⟪input X Y r,shift θ (input X' Y' r)⟫_ℂ =
      (exp (-r^2 / 4 * distanceSq X Y X' Y' θ) : ℂ) := by
  have hi := input_tendsto hs r
  have hj := ((shift θ).continuous.tendsto _).comp (input_tendsto ht r)
  apply tendsto_nhds_unique (hi.inner (𝕜 := ℂ) hj)
  have h := (Real.continuous_exp.tendsto _).comp ((distance_tendsto hs ht θ).const_mul (-r^2/4))
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun n => ?_
  exact (OrbitPack.gram (Finset.range n) X Y X' Y' r θ).symm

theorem integrand_cont (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (r : ℝ) :
    Continuous (fun θ => exp (-r^2 / 4 * distanceSq X Y X' Y' θ)) := by
  have h : (fun θ => exp (-r^2 / 4 * distanceSq X Y X' Y' θ)) =
      (fun θ => (⟪input X Y r,shift θ (input X' Y' r)⟫_ℂ).re) := by
    funext θ
    rw [gram hs ht, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (continuous_const.inner (shift_continuous _))

theorem projection_eq (X Y : ℕ → ℝ) (r : ℝ) :
    projection X Y r = (circumference:ℂ)⁻¹ • avgMap (input X Y r) := by
  symm
  apply ext_inner_left ℂ
  intro v
  rw [projection, inner_smul_right, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  have h : ⟪v,avgMap (input X Y r)⟫_ℂ = (circumference:ℂ) * ⟪v.val,input X Y r⟫_ℂ :=
    inner_projected _ _
  rw [h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr circumference_pos.ne')]

theorem cross (hs : Summable (fun i => X i ^ 2 + Y i ^ 2))
    (ht : Summable (fun i => X' i ^ 2 + Y' i ^ 2)) (r : ℝ) :
    ⟪projection X Y r, projection X' Y' r⟫_ℂ =
      (((∫ θ in (0:ℝ)..circumference,
        exp (-r^2 / 4 * distanceSq X Y X' Y' θ)) / circumference : ℝ) : ℂ) := by
  have h : ⟪input X Y r, Operator.average (input X' Y' r)⟫_ℂ =
      ((∫ θ in (0:ℝ)..circumference,
        exp (-r^2 / 4 * distanceSq X Y X' Y' θ) : ℝ) : ℂ) := by
    let L := innerSL ℂ (input X Y r)
    change L (∫ θ in (0:ℝ)..circumference, shift θ (input X' Y' r)) = _
    rw [← L.intervalIntegral_comp_comm ((shift_continuous _).intervalIntegrable _ _),
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr (fun θ _ => gram hs ht r θ)
  rw [projection_eq X' Y' r, projection, Submodule.inner_orthogonalProjection_eq_of_mem_right]
  change ⟪input X Y r, (circumference:ℂ)⁻¹ • Operator.average (input X' Y' r)⟫_ℂ = _
  rw [inner_smul_right, h, Complex.ofReal_div, div_eq_inv_mul _ (circumference:ℂ)]

theorem weight_sq (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    weight X Y r ^ 2 = (∫ θ in (0:ℝ)..circumference,
      exp (-r^2 / 4 * distanceSq X Y X Y θ)) / circumference := by
  have h := cross hs hs r
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  simpa only [weight, Complex.ofReal_pow] using h

theorem weight_pos (hs : Summable (fun i => X i ^ 2 + Y i ^ 2)) (r : ℝ) :
    0 < weight X Y r := by
  have h : 0 < weight X Y r ^ 2 := by
    rw [weight_sq hs]
    exact div_pos (intervalIntegral.integral_pos circumference_pos
      (integrand_cont hs hs r).continuousOn (fun _ _ => (Real.exp_pos _).le)
      ⟨0, Set.left_mem_Icc.mpr circumference_pos.le, Real.exp_pos _⟩) circumference_pos
  exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt sq_eq_zero_iff.mpr h.ne'))

#print axioms term
#print axioms distanceSq
#print axioms term_summable
#print axioms distance_tendsto
#print axioms gram
#print axioms integrand_cont
#print axioms projection_eq
#print axioms cross
#print axioms weight_sq
#print axioms weight_pos
end ADM.Gowdy.OrbitLimit
