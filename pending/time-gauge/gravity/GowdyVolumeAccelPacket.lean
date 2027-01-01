import GowdyVolumeAccelLattice
import GowdyVolumeFlowGenerator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating the velocity on the full signed-scale space

The singular part of each fibre Hamiltonian drops out before
integration, so a single square-integrable reciprocal suffices.
The formula applies to entangled wavefunctions and both signs of k.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model E)

theorem fibre_rate (k a b : ℝ) (x : E) (hc : DifferentiableAt ℝ A.C b) :
    HasDerivAt (fun s => mean (A.C s) (U A k a s x))
      (mean (numerator A b) (U A k a b x)) b := by
  have hu := VolumeProp.derivative A k a b x
  rw [ham,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] at hu
  exact mean_derivative (A.P_sa b) (A.C_sa b) hc.hasDerivAt hu
    (by rw [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal])

omit [CompleteSpace E] in
theorem mean_bound (T : E →L[ℂ] E) (x : E) {D : ℝ} (hD : ‖T‖ ≤ D) :
    ‖mean T x‖ ≤ D * ‖x‖^2 := by
  rw [mean,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hD x) (norm_nonneg _)).trans_eq (by ring)

theorem direct_mean_ae (a b : ℝ) (z : Kin E) (T : E →L[ℂ] E) :
    (fun k => (⟪(history A).U a b z k,Lift T ((history A).U a b z) k⟫_ℂ).re) =ᵐ[volume]
      fun k => mean T (U A k a b (z k)) := by
  change (fun k => (⟪total A a b z k,Lift T (total A a b z) k⟫_ℂ).re) =ᵐ[volume] _
  filter_upwards [lift_ae T (total A a b z),total_ae A a b z] with k ht hu
  rw [ht]
  change mean T (total A a b z k) = _
  rw [hu,mean_smul,Weyl.phase_norm,one_pow,one_mul]

theorem direct_mean_integrable (a b : ℝ) (z : Kin E) (T : E →L[ℂ] E) :
    Integrable (fun k => mean T (U A k a b (z k))) (volume : Measure ℝ) :=
  (L2.integrable_inner (𝕜 := ℂ) ((history A).U a b z) (Lift T ((history A).U a b z))).re.congr
    (direct_mean_ae A a b z T)

theorem direct_mean (a b : ℝ) (z : Kin E) (T : E →L[ℂ] E) :
    mean (Lift T) ((history A).U a b z) = ∫ k, mean T (U A k a b (z k)) := by
  rw [mean,L2.inner_def]
  refine (integral_re (𝕜 := ℂ)
    (L2.integrable_inner (𝕜 := ℂ) ((history A).U a b z) (Lift T ((history A).U a b z)))).symm.trans ?_
  exact integral_congr_ae (direct_mean_ae A a b z T)

def packetVelocity (a : ℝ) (x z : Kin E) (b : ℝ) :=
  3/4 * ‖x‖^2 + mean (Lift (A.C b)) ((history A).U a b z)

def packetAcceleration (a : ℝ) (z : Kin E) (b : ℝ) :=
  mean (Lift (numerator A b)) ((history A).U a b z)

theorem packet_lower (a b : ℝ) (x z : Kin E) :
    3/4 * ‖x‖^2 ≤ packetVelocity A a x z b := by
  rw [packetVelocity,direct_mean]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => A.C_pos _ _)

variable {A}

theorem numerator_continuous (S : Expansion A) : Continuous (numerator A) := by
  rw [funext S.numerator_eq]
  exact continuous_const.add ((Real.continuous_exp.pow 2).smul continuous_const)

theorem packet_derivative (S : Expansion A) (a b : ℝ) (x z : Kin E) :
    HasDerivAt (packetVelocity A a x z) (packetAcceleration A a z b) b := by
  let F (t k : ℝ) := mean (A.C t) (U A k a t (z k))
  let G (t k : ℝ) := mean (numerator A t) (U A k a t (z k))
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := b-1) (b := b+1)).exists_bound_of_continuousOn
    (numerator_continuous S).continuousOn
  have hb : ∀ᵐ k : ℝ ∂volume, ∀ t ∈ Metric.ball b 1, ‖G t k‖ ≤ D * ‖z k‖^2 := by
    refine ae_of_all _ fun k t ht => ?_
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
    exact (mean_bound _ _ (hD t ⟨by linarith [ht.1],by linarith [ht.2]⟩)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])
  have hi := ((memLp_two_iff_integrable_sq_norm (Lp.memLp z).1).mp (Lp.memLp z)).const_mul D
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := b) one_pos
    (Eventually.of_forall fun t => (direct_mean_integrable A a t z (A.C t)).1)
    (direct_mean_integrable A a b z (A.C b))
    (direct_mean_integrable A a b z (numerator A b)).1 hb hi
    (ae_of_all _ fun k t _ => fibre_rate A k a t (z k) (S.derivative t).differentiableAt)).2
  have he : packetVelocity A a x z = fun t => 3/4 * ‖x‖^2 + ∫ k, F t k := by
    funext t
    rw [packetVelocity,direct_mean]
  rw [he,packetAcceleration,direct_mean]
  exact hd.const_add _

#print axioms fibre_rate
#print axioms mean_bound
#print axioms direct_mean_ae
#print axioms direct_mean_integrable
#print axioms direct_mean
#print axioms packetVelocity
#print axioms packetAcceleration
#print axioms packet_lower
#print axioms numerator_continuous
#print axioms packet_derivative
end ADM.Gowdy.VolumeAccel
