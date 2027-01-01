import GowdyVolumePhaseBase
import GowdyVolumeAccelBase

/-! # Comoving comparison at different signed scales

After the exact phase correction, the derivative is unitarily
equivalent to the centered interaction times the scale difference.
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


def deviation (s t : ℝ) : E :=
  (s^2)⁻¹ • A.C t (U A s 0 t v) - μ A v s t • U A s 0 t v

theorem deviation_norm (s t : ℝ) : ‖deviation A v s t‖ = residual A v s t := rfl

theorem deviation_continuous (s : ℝ) : Continuous (deviation A v s) := by
  have hu : Continuous (fun t => U A s 0 t v) :=
    continuous_iff_continuousAt.mpr fun t => (VolumeProp.derivative A s 0 t v).continuousAt
  exact (continuous_const.smul (A.C_cont.clm_apply hu)).sub
    ((μ_continuous A v s).smul hu)

theorem relative_derivative (s k t : ℝ) :
    HasDerivAt (fun r => U A k r 0 (U A s 0 r v))
      ((-Complex.I) • U A k t 0 ((s⁻¹-k⁻¹) • A.C t (U A s 0 t v))) t := by
  have h := VolumeAccel.operator_derivative ((path A k⁻¹).U_reverse_derivative 1 t 0)
    (VolumeProp.derivative A s 0 t v)
  refine h.congr_deriv ?_
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,Path.generator_apply,
    Complex.ofReal_one,mul_one,neg_add_eq_sub,← map_sub,← smul_sub,map_smul]
  have he (x : E) : ham A s t x - (path A k⁻¹).H t x = (s⁻¹-k⁻¹) • A.C t x := by
    change ham A s t x - ham A k t x = _
    rw [ham,ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      add_sub_add_left_eq_sub,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      sub_smul]
  rw [he]
  rfl

omit [CompleteSpace E] in
private theorem phase_chain (q m : ℝ) (z : ℂ) (x y : E) :
    z • ((-Complex.I) • (q • y)) + (z * (((q * m : ℝ):ℂ) * Complex.I)) • x =
      (z * -Complex.I) • (q • (y - m • x)) := by
  rw [smul_sub,smul_sub,smul_smul z,smul_smul q m,← Complex.coe_smul (q*m),
    smul_smul,mul_neg,neg_mul,neg_smul ((z * Complex.I) * ((q*m:ℝ):ℂ)),sub_neg_eq_add,
    show z * (((q*m:ℝ):ℂ)*Complex.I) = z*Complex.I*((q*m:ℝ):ℂ) by ring]

/-- Relative evolution after removing the phase of the mean interaction. -/
def frame (s p t : ℝ) : E :=
  phase (s*p/(s+p) * action A v s t) • U A (s+p) t 0 (U A s 0 t v)

def tangent (s p t : ℝ) : E :=
  (phase (s*p/(s+p) * action A v s t) * -Complex.I) •
    ((s*p/(s+p)) • U A (s+p) t 0 (deviation A v s t))

private theorem U_real (k t c : ℝ) (x : E) :
    U A k t 0 (c • x) = c • U A k t 0 x := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem frame_deriv {s p : ℝ} (hs : s ≠ 0) (hp : s+p ≠ 0) (t : ℝ) :
    HasDerivAt (frame A v s p) (tangent A v s p t) t := by
  have h := (VolumeSubtract.phase_deriv ((action_deriv A v s t).const_mul (s*p/(s+p)))).smul
    (relative_derivative A v s (s+p) t)
  refine h.congr_deriv ?_
  have hr : s⁻¹ - (s+p)⁻¹ = s*p/(s+p) * (s^2)⁻¹ := by field_simp; ring
  rw [hr,mul_smul,U_real,phase_chain,tangent,deviation,map_sub,U_real A (s+p) t (μ A v s t)]

theorem tangent_norm (s p t : ℝ) :
    ‖tangent A v s p t‖ = |s*p/(s+p)| * residual A v s t := by
  rw [tangent,norm_smul,norm_mul,Weyl.phase_norm,norm_neg,Complex.norm_I,
    one_mul,one_mul,norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map,deviation_norm]

theorem tangent_continuous (s p : ℝ) : Continuous (tangent A v s p) := by
  have hu : Continuous (fun t => U A (s+p) t 0 (deviation A v s t)) :=
    ((path A (s+p)⁻¹).U_reverse_continuous 1 0).clm_apply (deviation_continuous A v s)
  exact ((Weyl.phase_cont.comp (continuous_const.mul (action_continuous A v s))).mul
    continuous_const).smul (continuous_const.smul hu)

#print axioms deviation
#print axioms deviation_norm
#print axioms deviation_continuous
#print axioms relative_derivative
#print axioms frame
#print axioms tangent
#print axioms frame_deriv
#print axioms tangent_norm
#print axioms tangent_continuous

end ADM.Gowdy.VolumePhase
