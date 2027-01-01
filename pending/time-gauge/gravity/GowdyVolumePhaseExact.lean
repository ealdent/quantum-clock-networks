import GowdyVolumePhaseFrame

/-! # Exact phase concentration from an integrated fluctuation

The phase coefficient s p / (s+p) is the exact reciprocal-scale
difference multiplied by the reference scale squared. There is no
linearization error in this estimate.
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


theorem frame_zero (s p : ℝ) : frame A v s p 0 = v := by
  rw [frame,action_zero,mul_zero,Weyl.phase_zero,one_smul,VolumeProp.self,VolumeProp.self]

theorem error_identity {s p : ℝ} (hs : s ≠ 0) (hp : s+p ≠ 0) (t : ℝ) :
    ‖U A (s+p) 0 t v - phase (s*p/(s+p) * action A v s t) • U A s 0 t v‖ =
      ‖∫ r in (0:ℝ)..t, tangent A v s p r‖ := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := frame A v s p) (f' := tangent A v s p)
    (fun r _ => frame_deriv A v hs hp r) ((tangent_continuous A v s p).intervalIntegrable 0 t)
  rw [hi,frame_zero,norm_sub_rev,← (U A (s+p) t 0).norm_map,map_sub,map_smul,
    VolumeProp.comp,VolumeProp.self]
  rfl

theorem concentration_integral {s p t : ℝ} (hs : s ≠ 0) (hp : s+p ≠ 0) :
    ‖U A (s+p) 0 t v - phase (s*p/(s+p) * action A v s t) • U A s 0 t v‖ ≤
      |s*p/(s+p)| * |∫ r in (0:ℝ)..t, residual A v s r| := by
  rw [error_identity A v hs hp]
  refine intervalIntegral.norm_integral_le_abs_integral_norm.trans_eq ?_
  simp only [tangent_norm,intervalIntegral.integral_const_mul,abs_mul,abs_abs]

theorem concentration_exact {s p t ε : ℝ} (hs : s ≠ 0) (hp : s+p ≠ 0)
    (he : ∀ r ∈ uIcc 0 t, residual A v s r ≤ ε) :
    ‖U A (s+p) 0 t v - phase (s*p/(s+p) * action A v s t) • U A s 0 t v‖ ≤
      |t| * |s*p/(s+p)| * ε := by
  rw [error_identity A v hs hp]
  have hi : ‖∫ r in (0:ℝ)..t, tangent A v s p r‖ ≤ |s*p/(s+p)| * ε * |t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [tangent_norm]
    exact mul_le_mul_of_nonneg_left (he r (uIoc_subset_uIcc hr)) (abs_nonneg _)
  rw [sub_zero,mul_comm _ |t|,← mul_assoc] at hi
  exact hi

theorem angle_error {s t : ℝ} (hv : ‖v‖ = 1) (x y : ℝ) :
    ‖phase (x * action A v s t) • U A s 0 t v -
      phase (y * action A v s t) • U A s 0 t v‖ ≤ |x-y| * |action A v s t| := by
  rw [← sub_smul,norm_smul,LinearIsometryEquiv.norm_map,hv,mul_one,← abs_mul,sub_mul]
  exact phase_lipschitz _ _

/-- Any choice of phase coefficient incurs only the mismatch in mean
action, in addition to the integrated fluctuation term. -/
theorem concentration_angle {s p t : ℝ} (hs : s ≠ 0) (hp : s+p ≠ 0)
    (hv : ‖v‖ = 1) (q : ℝ) :
    ‖U A (s+p) 0 t v - phase (q * action A v s t) • U A s 0 t v‖ ≤
      |s*p/(s+p)| * |∫ r in (0:ℝ)..t, residual A v s r| +
        |s*p/(s+p)-q| * |action A v s t| :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (concentration_integral A v hs hp) (angle_error A v hv _ _))

#print axioms frame_zero
#print axioms error_identity
#print axioms concentration_integral
#print axioms concentration_exact
#print axioms angle_error
#print axioms concentration_angle

end ADM.Gowdy.VolumePhase
