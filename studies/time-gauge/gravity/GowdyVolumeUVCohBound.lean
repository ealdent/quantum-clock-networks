import GowdyVolumeUVCohFibre

/-! # An explicit graph norm bound before integrating over momentum -/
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

theorem probe_norm (n : ℕ) (x z : Radiation) :
    ‖⟪x,probe n 0 1 z⟫_ℂ‖ ≤ ‖x‖ * ‖z‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (probe_le _ _ _ _) (norm_nonneg _))

theorem regular_bound (hk : k ≠ 0) (n : ℕ) (hx : (x,y) ∈ rowGraph s k b) :
    ‖modeValue n x x‖ ≤ |2*shearScale b*k| *
      (2 * ‖x‖ * ‖y‖ + 2 * |2*shearScale b*k| * ‖x‖^2) := by
  rw [modeValue,scaled_entry hk n hx hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
  have hm := (norm_inner_le_norm (𝕜 := ℂ) x (mixing n x)).trans
    (mul_le_mul_of_nonneg_left (mixing_le n x) (norm_nonneg _))
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (probe_norm n x y) (probe_norm n y x))) (mul_le_mul
      (div_le_div_of_nonneg_right (rate_le k b n) (by positivity : (0:ℝ) ≤ 4)) hm
      (norm_nonneg _) (by positivity))).trans ?_
  nlinarith only [show 0 ≤ |2*shearScale b*k| *‖x‖^2 by positivity]

theorem fibre_bound (hk : k ≠ 0) (n : ℕ) (hx : (x,y) ∈ rowGraph s k b) :
    ‖modeValue n ((chart k b).symm x) ((chart k b).symm x)‖ ≤
      |2*shearScale b*k| *(1 + lip + 2*|2*shearScale b*k|)*(‖x‖^2+‖y‖^2) := by
  rw [shift_plus]
  refine (norm_add_le _ _).trans ((add_le_add (regular_bound hk n hx)
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (shift_le k b n x) (norm_nonneg _)))).trans ?_)
  have ht := lip_nonneg
  nlinarith only [mul_nonneg (abs_nonneg (2*shearScale b*k))
      (sq_nonneg (‖x‖ - ‖y‖)),
    show 0 ≤ |2*shearScale b*k| *(lip + 2*|2*shearScale b*k|)*‖y‖^2 by positivity]

#print axioms probe_norm
#print axioms regular_bound
#print axioms fibre_bound

end ADM.Gowdy.VolumeUV.Coherence
