import TensorCubicPulse

/-! # The real part of a single time-ordered square -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


def primitive (s : ℝ) (u : ℝ → ℂ) (r : ℝ) := ∫ v in s..r, u v

def ordered (s t : ℝ) (u v : ℝ → ℂ) := ∫ r in s..t, conj (u r) * primitive s v r

theorem primitive_deriv (s : ℝ) {u : ℝ → ℂ} (hu : Continuous u) (r : ℝ) :
    HasDerivAt (primitive s u) (u r) r :=
  intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable s r)
    hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt

theorem primitive_cont (s : ℝ) {u : ℝ → ℂ} (hu : Continuous u) :
    Continuous (primitive s u) :=
  continuous_iff_continuousAt.mpr fun r => (primitive_deriv s hu r).continuousAt

theorem ordered_cont (s : ℝ) {u v : ℝ → ℂ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun r => conj (u r) * primitive s v r) :=
  (continuous_star.comp hu).mul (primitive_cont s hv)

theorem ordered_re (s t : ℝ) {u : ℝ → ℂ} (hu : Continuous u) :
    2 * (ordered s t u u).re = ‖primitive s u t‖^2 := by
  let g := fun r => conj (u r) * primitive s u r
  have hi := (ordered_cont s hu hu).intervalIntegrable s t (μ := MeasureTheory.volume)
  have he : (ordered s t u u).re = ∫ r in s..t, (g r).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  have hm : Continuous (fun r => 2 * (g r).re) :=
    continuous_const.mul (Complex.continuous_re.comp (ordered_cont s hu hu))
  have hd (r : ℝ) : HasDerivAt (fun r => ‖primitive s u r‖^2) (2 * (g r).re) r := by
    convert (primitive_deriv s hu r).norm_sq using 1
    rw [real_inner_comm,real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm (primitive s u r)]
    rfl
  rw [he,← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (hm.intervalIntegrable _ _)]
  simp [primitive]

theorem ordered_scale (s t : ℝ) (z : ℂ) (u v : ℝ → ℂ) :
    ordered s t (fun r => z * u r) (fun r => z * v r) =
      (‖z‖^2:ℝ) * ordered s t u v := by
  simp only [ordered,primitive,intervalIntegral.integral_const_mul,map_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ => by ring

#print axioms ordered_re
#print axioms ordered_scale
end ADM.Quantum.HJ.TensorCubic.Loop
