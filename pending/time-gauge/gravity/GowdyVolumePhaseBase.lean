import GowdyVolumeSubtractPhase

/-! # Mean action and fluctuation at a fixed signed scale

The mean is taken in the state transported at the reference scale.
The phase uses the positive imaginary exponential.
-/
noncomputable section
namespace ADM.Gowdy.VolumePhase
open Filter Set VolumeProp
open ADM.Quantum.TorusUnitary
attribute [local instance] Path.realE
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E) (v : E)


def μ (s t : ℝ) : ℝ :=
  (⟪U A s 0 t v,A.C t (U A s 0 t v)⟫_ℂ).re / s^2

def action (s t : ℝ) : ℝ := ∫ r in (0:ℝ)..t, μ A v s r

def residual (s t : ℝ) : ℝ :=
  ‖(s^2)⁻¹ • A.C t (U A s 0 t v) - μ A v s t • U A s 0 t v‖

theorem μ_nonneg (s t : ℝ) : 0 ≤ μ A v s t :=
  div_nonneg (A.C_pos _ _) (sq_nonneg s)

theorem μ_continuous (s : ℝ) : Continuous (μ A v s) := by
  have hu : Continuous (fun t => U A s 0 t v) :=
    continuous_iff_continuousAt.mpr fun t => (VolumeProp.derivative A s 0 t v).continuousAt
  exact (Complex.continuous_re.comp (hu.inner (A.C_cont.clm_apply hu))).div_const (s^2)

theorem residual_continuous (s : ℝ) : Continuous (residual A v s) := by
  have hu : Continuous (fun t => U A s 0 t v) :=
    continuous_iff_continuousAt.mpr fun t => (VolumeProp.derivative A s 0 t v).continuousAt
  exact ((continuous_const.smul (A.C_cont.clm_apply hu)).sub
    ((μ_continuous A v s).smul hu)).norm

theorem action_zero (s : ℝ) : action A v s 0 = 0 := intervalIntegral.integral_same

theorem action_deriv (s t : ℝ) : HasDerivAt (action A v s) (μ A v s t) t := by
  have hc := μ_continuous A v s
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem action_continuous (s : ℝ) : Continuous (action A v s) :=
  continuous_iff_continuousAt.mpr fun t => (action_deriv A v s t).continuousAt

theorem action_bound {s t H : ℝ} (h : ∀ r ∈ uIcc 0 t, μ A v s r ≤ H) :
    |action A v s t| ≤ H * |t| := by
  have hi : ‖∫ r in (0:ℝ)..t, μ A v s r‖ ≤ H * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (μ_nonneg A v s r)]
    exact h r (uIoc_subset_uIcc hr)
  simpa only [Real.norm_eq_abs,sub_zero,action] using hi

theorem phase_lipschitz (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  have hd (r : ℝ) : HasDerivAt phase (phase r * Complex.I) r := by
    simpa only [Complex.ofReal_one,one_mul] using
      VolumeSubtract.phase_deriv (hasDerivAt_id' r)
  have hb (r : ℝ) (_ : r ∈ uIcc y x) : ‖deriv phase r‖ ≤ 1 := by
    rw [(hd r).deriv,norm_mul,Weyl.phase_norm,Complex.norm_I,one_mul]
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_uIcc y x).norm_image_sub_le_of_norm_deriv_le
      (fun r _ => (hd r).differentiableAt) hb left_mem_uIcc right_mem_uIcc

#print axioms μ
#print axioms action
#print axioms residual
#print axioms μ_nonneg
#print axioms μ_continuous
#print axioms residual_continuous
#print axioms action_zero
#print axioms action_deriv
#print axioms action_continuous
#print axioms action_bound
#print axioms phase_lipschitz

end ADM.Gowdy.VolumePhase
