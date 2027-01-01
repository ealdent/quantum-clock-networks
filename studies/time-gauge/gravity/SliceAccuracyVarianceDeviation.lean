import SliceAccuracyVarianceBase

/-! # A centered estimate for each component of the finite variance -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {P : ι → Op E} {i j : ι}
open LaunchJensen (deviation)

/-- Second moment minus the square of the first moment. -/
def dispersion (P : ι → Op E) (r : ι → ℝ) : Op E :=
  weighted Finset.univ P (fun k => (r k)^2) -
    weighted Finset.univ P r * weighted Finset.univ P r

omit [CompleteSpace E] in
theorem centered (ht : ∑ i, P i = 1) (r : ι → ℝ) (x : E) :
    ∑ k, P k (deviation P r k x) = 0 := by
  have h : ∑ k, P k * deviation P r k = 0 := by
    simp only [deviation,mul_sub,mul_smul_comm,mul_one,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,ht,one_mul,LaunchJensen.average,sub_self]
  have he := congrArg (fun M : Op E => M x) h
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.zero_apply] using he

/-- A state-dependent estimate before taking operator norms. -/
theorem deviation_sq (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i : ι) (x : E) :
    (2 * ‖P i (deviation P r i x)‖)^2 ≤ (⟪x,dispersion P r x⟫_ℂ).re := by
  refine (centered_square ha hp ht (fun k => deviation P r k x) (centered ht r x) i).trans_eq ?_
  rw [dispersion,← variance_sum ht r,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  exact congrArg Complex.re ((LaunchJensen.deviation_self ha r k).isSymmetric _ _)

theorem deviation_norm (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i : ι) :
    ‖P i * deviation P r i‖ ≤ Real.sqrt ‖dispersion P r‖ / 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [ContinuousLinearMap.mul_apply,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<2),
    mul_comm _ (2:ℝ)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  refine (deviation_sq ha hp ht r i x).trans ?_
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
  calc
    _ ≤ ‖⟪x,dispersion P r x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖dispersion P r x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖dispersion P r‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((dispersion P r).le_opNorm x) (norm_nonneg _)
    _ = ‖dispersion P r‖ * ‖x‖^2 := by ring

theorem deviation_norm_left (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i : ι) :
    ‖deviation P r i * P i‖ ≤ Real.sqrt ‖dispersion P r‖ / 2 := by
  have h := deviation_norm ha hp ht r i
  rwa [← norm_star (P i * deviation P r i),star_mul,(ha i).star_eq,
    (LaunchJensen.deviation_self ha r i).star_eq] at h

#print axioms centered
#print axioms deviation_sq
#print axioms deviation_norm
#print axioms deviation_norm_left
end ADM.Slice.Accuracy
