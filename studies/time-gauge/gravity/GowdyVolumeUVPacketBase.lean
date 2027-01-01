import GowdyVolumeUVCusp
import GowdyVolumeUVInfer

/-! # Probability of leaving the radiation vacuum for a scale packet -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
open VolumeUVZeno (P P_ae)

def reject : State →L[ℂ] State := ContinuousLinearMap.id ℂ State - P Ω

def lost (U : ℝ → ℝ → Op State) (f : Weyl.H) (A h : ℝ) : ℝ :=
  ‖reject (U A (A+h) (tensor f Ω))‖^2

def lossField (f : Weyl.H) (A h k : ℝ) : ℝ :=
  ‖f k‖^2 * (1 - survival k A (A+h))

def weight (f : Weyl.H) (A k : ℝ) : ℝ := ‖f k‖^2 * lossCoeff k A

theorem reject_ae (x : State) :
    ∀ᵐ k : ℝ, reject x k = outside Ω (x k) := by
  filter_upwards [Lp.coeFn_sub x (P Ω x),P_ae Ω x] with k hk he
  change (x - P Ω x) k = _
  rw [hk,Pi.sub_apply,he]
  rfl

theorem reject_tensor (f : Weyl.H) : reject (tensor f Ω) = 0 := by
  apply Lp.ext
  filter_upwards [reject_ae (tensor f Ω),tensor_ae f Ω,Lp.coeFn_zero Radiation 2
    (volume : Measure ℝ)] with k he ht hz
  rw [he,ht,outside,project_inner vacuum_unit,sub_self,hz]
  rfl

theorem reject_le (x : State) : ‖reject x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [reject_ae x] with k he
  rw [he]
  exact outside_le vacuum_unit _

theorem Realizes.rejected (hU : Realizes U L) (f : Weyl.H) (A h : ℝ) :
    ∀ᵐ k : ℝ, ‖reject (U A (A+h) (tensor f Ω)) k‖^2 = lossField f A h k := by
  filter_upwards [reject_ae (U A (A+h) (tensor f Ω)),hU.action A (A+h) (tensor f Ω),
    hU.unit_pair A (A+h),tensor_ae f Ω] with k he hu hn ht
  rw [he,outside_sq vacuum_unit,hu,ht,map_smul,inner_smul_right,inner_smul_right,
    norm_smul,norm_smul,moved_unit,hn,norm_mul,hn,norm_mul,lossField,survival]
  ring

#print axioms reject
#print axioms lost
#print axioms lossField
#print axioms weight
#print axioms reject_ae
#print axioms reject_tensor
#print axioms reject_le
#print axioms Realizes.rejected

end ADM.Gowdy.VolumeUV
