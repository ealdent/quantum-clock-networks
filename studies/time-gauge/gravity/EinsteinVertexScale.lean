import EinsteinVertexTaylor
import HJHomogeneous

/-! Matching to the unit-lapse Hamiltonian and the spatial scale factor.
The scalar and its self-interaction are set to zero. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open HJ

theorem zero_scalar (η : ℝ → Tensor R) (t : ℝ) : phi (curve η t) = 0 := by
  unfold curve
  split <;> rfl

theorem curvature_sign (z : Q) (hz : phi z = 0) :
    (HJ.curvature 1).val z = -action z := by
  have e : outer (0 : Vec R) 0 = 0 := by funext i j; simp [outer]
  have d : grad chart 0 = 0 := by funext i; simp [grad]
  rw [HJ.curvature,ofLabel_eval,HJ.U,value_potential]
  simp only [Metric.potential,Metric.H,Metric.energy,Metric.kinetic,Metric.tau,
    Metric.normGrad,minimal,State.rest,Interaction.state,Interaction.const,hz,
    d,e,ADM.pair_zero,ADM.zero_pair]
  simp [constR, action, integral]
  rw [← map_neg]
  exact congrArg avg (_root_.mul_neg (g z).v (g z).ric)

/-- The logarithmic length is s, so the metric multiplier is exp(2s). -/
theorem action_scale (z : Q) (hz : phi z = 0) (s : ℝ) :
    action (rescale (2*s) z) = Real.exp s * action z := by
  have h := finite_weight (2*s) z (scale_curvature 1)
  rw [curvature_sign _ hz,curvature_sign _ (show phi (rescale (2*s) z) = 0 from hz),
    show (1/2:ℝ) * (2*s) = s by ring,mul_neg] at h
  exact neg_injective h

theorem ExpJet.scaled_limit {h : Tensor R} {η : ℝ → Tensor R} (j : ExpJet h η) (s : ℝ) :
    Tendsto (fun t : ℝ =>
      (action (rescale (2*s) (curve η t)) - t^2 * (Real.exp s * quadratic h)) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp s * cubic h)) := by
  refine (j.cubic_limit.const_mul (Real.exp s)).congr (fun t => ?_)
  rw [action_scale _ (zero_scalar η t)]
  ring

#print axioms curvature_sign
#print axioms action_scale
#print axioms ExpJet.scaled_limit
end ADM.Quantum.EinsteinVertex
