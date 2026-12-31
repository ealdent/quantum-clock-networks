import SliceHardyEnergyApprox
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.DiffContOnCl

/-! # The survival amplitude on the closed right half-plane -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory GroupLaw Set
open Gowdy.Weyl (fourier)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1200000

variable (x : ↥(domain flow))

/-- Positive-frequency density of the given state with respect to Lebesgue measure. -/
def spectralMass (x : ↥(domain flow)) (r : ℝ) : ℝ := ‖fourier (embed x.val) r‖^2

theorem spectralMass_integral :
    Integrable (spectralMass x) volume ∧ (∫ r, spectralMass x r) = ‖x.val‖^2 :=
  fourier_mass x.val

theorem spectralMass_energy :
    Integrable (fun r : ℝ => r * spectralMass x r) volume ∧
    (⟪x.val,energy flow x⟫_ℂ).re = ∫ r : ℝ, r * spectralMass x r := by
  have hd : HasDerivAt (fun t => flow t x.val) (GroupLaw.velocity flow x) 0 := domain_deriv x
  obtain ⟨hi,he⟩ := energy_formula (velocity_embed hd)
  rw [embed.inner_map_map] at he
  rw [energy_eq,inner_smul_right,Complex.I_mul_re]
  exact ⟨hi,he⟩

def laplaceKernel (x : ↥(domain flow)) (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-z*r) * (spectralMass x r : ℂ)

/-- The integral is used only for nonnegative real part. -/
def laplace (x : ↥(domain flow)) (z : ℂ) : ℂ := ∫ r : ℝ, laplaceKernel x z r

private theorem kernel_measurable (z : ℂ) : AEStronglyMeasurable (laplaceKernel x z) volume :=
  (show Continuous (fun r : ℝ => Complex.exp (-z*r)) by fun_prop).aestronglyMeasurable.mul
    (spectralMass_integral x).1.ofReal.aestronglyMeasurable

/-- One null set works for every point of the half-plane. -/
private theorem kernel_bounds : ∀ᵐ r : ℝ ∂volume, ∀ z : ℂ, 0 ≤ z.re →
    ‖laplaceKernel x z r‖ ≤ spectralMass x r ∧
    ‖laplaceKernel x z r * (-r : ℂ)‖ ≤ r * spectralMass x r := by
  filter_upwards [(mem_iff (embed x.val)).mp x.val.property] with r hp z hz
  rcases lt_or_ge r 0 with hr|hr
  · simp only [laplaceKernel,spectralMass,hp hr]
    simp
  have he : ‖Complex.exp (-z * r)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hr
  have hn : 0 ≤ spectralMass x r := sq_nonneg _
  have h : ‖laplaceKernel x z r‖ ≤ spectralMass x r := by
    rw [laplaceKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_of_le_one_left hn he
  refine ⟨h,?_⟩
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_comm r]
  exact mul_le_mul_of_nonneg_right h hr

theorem laplace_integrable {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (laplaceKernel x z) volume :=
  (spectralMass_integral x).1.mono' (kernel_measurable x z)
    ((kernel_bounds x).mono fun _ h => (h z hz).1)

theorem laplace_norm (hn : ‖x.val‖ = 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplace x z‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le (spectralMass_integral x).1
    ((kernel_bounds x).mono fun _ h => (h z hz).1)).trans_eq ?_
  rw [(spectralMass_integral x).2,hn,one_pow]

theorem laplace_diff : DiffContOnCl ℂ (laplace x) {z | 0 < z.re} := by
  constructor
  · intro z hz
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const
      Complex.continuous_re) z hz
    have hd (r : ℝ) (y : ℂ) : HasDerivAt (fun w => laplaceKernel x w r)
        (laplaceKernel x y r * (-r:ℂ)) y := by
      apply ((((hasDerivAt_id' y).neg.mul_const (r:ℂ)).cexp).mul_const
        (spectralMass x r:ℂ)).congr_deriv
      simp only [laplaceKernel,Pi.neg_apply]
      ring
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := laplaceKernel x) (F' := fun y r => laplaceKernel x y r * (-r:ℂ))
      (bound := fun r => r * spectralMass x r) (μ := (volume : Measure ℝ)) (x₀ := z) hε
      (Eventually.of_forall (kernel_measurable x)) (laplace_integrable x (le_of_lt hz))
      ((kernel_measurable x z).mul (show Continuous (fun r : ℝ => (-r:ℂ)) by
        fun_prop).aestronglyMeasurable)
      ((kernel_bounds x).mono fun _ hr y hy => (hr y (le_of_lt (hb hy))).2)
      (spectralMass_energy x).1 (Eventually.of_forall fun r y _ => hd r y)
    exact h.2.differentiableAt.differentiableWithinAt
  · have hc : ContinuousOn (laplace x) {z : ℂ | 0 ≤ z.re} := by
      refine continuousOn_of_dominated (F := laplaceKernel x)
        (fun z _ => kernel_measurable x z)
        (fun z hz => (kernel_bounds x).mono fun _ h => (h z hz).1)
        (spectralMass_integral x).1 (Eventually.of_forall fun r => ?_)
      exact (show Continuous (fun z => laplaceKernel x z r) by
        unfold laplaceKernel; fun_prop).continuousOn
    exact hc.mono (closure_minimal (fun z h => show 0 ≤ z.re from le_of_lt h)
      (isClosed_le continuous_const Complex.continuous_re))

theorem laplace_boundary (t : ℝ) :
    laplace x (t*Complex.I) = ⟪x.val,flow t x.val⟫_ℂ := by
  rw [← embed.inner_map_map,← fourier.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_flow t x.val] with r h
  rw [h,← smul_eq_mul (Gowdy.Weyl.phase _) (fourier (embed x.val) r),inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp only [laplaceKernel,spectralMass,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Gowdy.Weyl.phase,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [show -((t:ℂ)*Complex.I)*r = -t*r*Complex.I by ring]

#print axioms spectralMass_energy
#print axioms laplace_integrable
#print axioms laplace_norm
#print axioms laplace_diff
#print axioms laplace_boundary
end ADM.Slice.Hardy
