import GowdyFockCriterion

/-! # The actual one-mode position distribution after evolution -/
noncomputable section
namespace ADM.Gowdy.Fock
open Weyl Product Position UV MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology NNReal Real
set_option maxHeartbeats 950000

theorem born_phase {X : Type} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ)
    {z : ℂ} (hz : ‖z‖ = 1) : born (z • f) = born f := by
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_smul z f] with x hx
  simp only [hx,Pi.smul_apply,norm_smul,hz,one_mul]

theorem born_gaussian {u : ℝ} (hu : 0 < u) (r : ℝ) :
    born (gaussian u r hu) = gaussianReal 0 ⟨1/(2*u),by positivity⟩ := by
  have hn : (⟨1/(2*u),by positivity⟩:ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (by simp only [NNReal.coe_mk]; positivity)
  rw [gaussianReal_of_var_ne_zero _ hn]
  apply withDensity_congr_ae
  filter_upwards [gaussian_ae u r hu] with x hx
  simp only [hx,shape_norm_sq,gaussianPDF,gaussianPDFReal,NNReal.coe_mk,sub_zero]
  have ht : prefactor u ^ 2 = √(u / π) := by
    rw [← prefactor_fourth hu,show 4 = 2*2 by rfl,pow_mul,Real.sqrt_sq (sq_nonneg _)]
  rw [ht,← Real.sqrt_inv,
    show (2 * π * (1/(2*u)))⁻¹ = u / π by field_simp,
    show -(x^2) / (2 * (1 / (2*u))) = -u * x^2 by field_simp]

theorem born_step (M : Step) (hm : M.det = 1) :
    born (U M hm vacuum) =
    gaussianReal 0 ⟨M.position/2,by unfold Step.position; positivity⟩ := by
  rw [U_vacuum,chosen,born_phase _ (adjustment_norm M hm),squeezed,
    born_gaussian (Weyl.width_pos M hm)]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mk,Weyl.width,Step.position]
  have hp := row_pos _ hm
  field_simp

theorem born_step_phase (M : Step) (hm : M.det = 1) (V : Op H)
    (hv : Weyl.Implements M V) : born (V vacuum) = born (U M hm vacuum) := by
  obtain ⟨z,hz,he⟩ := unique_phase M hm V hv
  rw [he,born_phase _ hz]

#print axioms born_phase
#print axioms born_gaussian
#print axioms born_step
#print axioms born_step_phase
end ADM.Gowdy.Fock
