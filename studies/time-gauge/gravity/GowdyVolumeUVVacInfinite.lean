import GowdyVolumeUVVacQuadratic

/-! # Divergence of the quadratic loss coefficient at infinite second moment -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


theorem field2_integrable (s A : ℝ) (p : Weyl.H) (h : ℝ) :
    Integrable (field2 s A p h) volume := by
  exact ((ArealEnergy.integrable_norm_sq (reject (orbit s A (tensor p Ω) (A+h)))).div_const
    |h|).congr ((field2_eq s A p h).mono fun _ he => he.symm)

theorem field2_integral (s A : ℝ) (p : Weyl.H) (h : ℝ) :
    (∫ k : ℝ, field2 s A p h k) / |h| = lost (inFrame (fun t => s*t)) p A h / h^2 := by
  rw [integral_congr_ae (field2_eq s A p h),integral_div,ArealEnergy.integral_norm_sq,
    lost,orbit,← sq_abs h]
  ring

theorem weight2_iff (p : Weyl.H) (A : ℝ) :
    Integrable (fun k : ℝ => ‖(k:ℂ)*p k‖^2 * ‖tangent A‖^2) volume ↔ Second p := by
  have hm : AEStronglyMeasurable (fun k : ℝ => (k:ℂ)*p k) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p)
  rw [Second,memLp_two_iff_integrable_sq_norm hm]
  refine ⟨fun h => ?_,fun h => h.mul_const _⟩
  have hc := pow_ne_zero 2 (norm_ne_zero_iff.mpr (tangent_ne A))
  refine (h.mul_const (‖tangent A‖^2)⁻¹).congr (Eventually.of_forall fun k => ?_)
  dsimp
  rw [mul_assoc,mul_inv_cancel₀ hc,mul_one]

theorem quadratic_loss_infinite (s A : ℝ) {p : Weyl.H} (hp : ¬Second p) :
    Tendsto (fun h => lost (inFrame (fun t => s*t)) p A h / h^2) (𝓝[≠] 0) atTop := by
  have hm : AEStronglyMeasurable (fun k : ℝ => (k:ℂ)*p k) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p)
  refine (VolumeUVFullLaw.infinite (field2_integrable s A p) ?_ ?_ ?_ ?_
    (mt (weight2_iff p A).mp hp)).congr (field2_integral s A p)
  · exact fun _ => Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (abs_nonneg _)
  · exact Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact (hm.norm.pow 2).mul aestronglyMeasurable_const
  · exact k_nonzero.mono fun _ hk => field2_slope s A p hk

#print axioms field2_integrable
#print axioms field2_integral
#print axioms weight2_iff
#print axioms quadratic_loss_infinite

end ADM.Gowdy.VolumeUV
