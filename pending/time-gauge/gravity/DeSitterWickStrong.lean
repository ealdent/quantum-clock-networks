import DeSitterWickSingle

/-! # Strong derivatives of the real Weyl orbit on every circular state -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

open Weyl Operator
open Triad (Side)

theorem displaced_coordinates (b : Side) (q p t : ℝ) (n : Level) (z : Weyl.Label) :
    ⟪displace b q p t (Circular.state n),coherent z⟫_ℂ =
      power n.1 (pos z - (t:ℂ) * (direction b true * label q p)) *
      power n.2 (neg z - (t:ℂ) * (direction b false * label q p)) *
        ⟪displace b q p t vacuum₂,coherent z⟫_ℂ := by
  rw [displace_inner,circular_coordinates,moved_pos,moved_neg,displace_inner]
  ring

theorem local_strong (b : Side) (q p : ℝ) (n : Level) :
    HasDerivAt (fun t => displace b q p t (Circular.state n))
      (Complex.I • single b (-Complex.I * Triad.delta q p) n) 0 := by
  refine strong_of_coherent b q p (fun z => ?_)
  have hv : HasDerivAt (fun t => displace b q p t vacuum₂) (Triad.delta q p • b.mode) 0 := by
    refine (Triad.strong b q p).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact W₂_vacuum (along b q p r)
  have d := ((power_deriv n.1 (pos z) (direction b true * label q p)).mul
    (power_deriv n.2 (neg z) (direction b false * label q p))).mul
    (hv.inner ℂ (hasDerivAt_const 0 (coherent z)))
  simp only [Pi.mul_apply,Complex.ofReal_zero,zero_mul,sub_zero,inner_zero_right,zero_add,displace_zero] at d
  simp only [displaced_coordinates,single_inner]
  convert d using 1
  unfold Triad.delta a₁
  ring

#print axioms displaced_coordinates
#print axioms local_strong
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
