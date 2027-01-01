import SplitMomentVariance
import SplitMomentFour

/-! # Convergence of the second moments, uniform control of the fourth -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

theorem second (u v : CellPoly) (f : R) :
    Tendsto (fun j => gram u ((A f j * A f j) v)) atTop
      (𝓝 ((variance f:ℂ) * gram u v)) := by
  obtain ⟨B,M,hB,hM,h⟩ := error u v f
  have hs : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  have hz : Tendsto (fun j => M^2 * (729 * (B / (side j:ℝ)) + B / count (W.index j)))
      atTop (𝓝 0) := by
    have he := ((tendsto_const_nhds (x:=B)).div_atTop hs).const_mul 729
    simpa only [mul_zero,add_zero] using
      (he.add ((tendsto_const_nhds (x:=B)).div_atTop count_top)).const_mul (M^2)
  have hd := squeeze_zero_norm h hz
  have hc := ((Complex.continuous_ofReal.tendsto _).comp (avg2_limit f)).mul_const
    ((V:ℂ)*gram u v)
  rw [variance,Complex.ofReal_mul,mul_comm (V:ℂ),mul_assoc]
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hd.add hc

theorem moments {f : R} (hf : f ≠ 0) : Recovery.Moments (A f) (variance f) := by
  refine ⟨variance_pos hf,symmetric f,fun u v => second u v f,fun u => ?_⟩
  obtain ⟨D,h⟩ := fourth u u f
  refine ⟨D,?_⟩
  filter_upwards [h] with j hj
  simp only [Module.End.mul_apply] at hj ⊢
  rw [symmetric f j,symmetric f j]
  exact (Complex.re_le_norm _).trans hj

theorem normalized_moments {f : R} (hf : f ≠ 0) :
    Recovery.Moments (Recovery.rescale speed (W.action (normal f))) (variance f) :=
  A_eq f ▸ moments hf

#print axioms second
#print axioms moments
#print axioms normalized_moments

end ADM.Split.Moment
