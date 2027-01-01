import GowdyVolumeUVCohRead
import GowdyVolumeUVSecant

/-! # Recovery at every instantaneous graph vector -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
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

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


theorem weighted_limit (hk : k ≠ 0) (hx : (x,y) ∈ rowGraph s k b) :
    Tendsto (fun n => -weight k * (modeValue n ((chart k b).symm x)
      ((chart k b).symm x)).im) atTop
      (𝓝 (shearScale b * (weight k * k * ‖(chart k b).symm x‖^2))) := by
  have h := ((Complex.continuous_im.tendsto _).comp (fibre_limit hk hx hx)).const_mul (-weight k)
  convert h using 2
  rw [LinearIsometryEquiv.norm_map,inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_im,Complex.mul_re,sq]
  ring

theorem output_limit (hx : (X,Y) ∈ instantaneous s b) :
    Tendsto (fun n => output n ((frame b).symm X)) atTop
      (𝓝 (shearScale b * mass ((frame b).symm X))) := by
  rw [mass,← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence
    (fun k => major b * (‖X k‖^2+‖Y k‖^2)) (fun n => output_meas n ((frame b).symm X))
    (((integrable_norm_sq X).add (integrable_norm_sq Y)).const_mul _) ?_ ?_
  · intro n
    filter_upwards [k_nonzero,frame_symm_ae b X,instantaneous_mem.mp hx] with k hk he hg
    rw [he]
    exact weighted_bound hk n hg
  · filter_upwards [k_nonzero,frame_symm_ae b X,instantaneous_mem.mp hx] with k hk he hg
    rw [he]
    exact weighted_limit hk hg

theorem read_limit (hx : (X,Y) ∈ instantaneous s b) (hn : X ≠ 0) :
    Tendsto (fun n => read n ((frame b).symm X)) atTop (𝓝 (shearScale b)) := by
  have hm := (mass_pos ((map_ne_zero_iff _ (frame b).symm.injective).mpr hn)).ne'
  simpa only [read,mul_div_cancel_right₀ _ hm] using
    (output_limit hx).div_const (mass ((frame b).symm X))

#print axioms weighted_limit
#print axioms output_limit
#print axioms read_limit

end ADM.Gowdy.VolumeUV.Coherence
