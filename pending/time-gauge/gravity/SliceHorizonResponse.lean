import SliceHorizonTrig

/-! # Uniform conformal-time sensitivity for the entire countable menu -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
theorem band_freq (b : Bool) : |freq (band b).val.1| ≤ 2 := by
  cases b
  · change |freq axial.val.1| ≤ 2
    rw [axial_freq,abs_one]; norm_num
  change |freq oblique.val.1| ≤ 2
  rw [oblique_freq,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem phaseMean_close (s : Setting) (z y : ℝ) :
    |phaseMean s z - phaseMean s y| ≤ 2 * |z-y| := by
  unfold phaseMean
  rw [← map_sub,← sub_mul]
  apply avg_bound
  intro x
  rw [map_mul,map_sub,C_eval,C_eval,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (by
    rw [abs_of_nonneg (mask_mem _ _ _).1];exact (mask_mem _ _ _).2)).trans ?_
  refine (cos_bound _ _).trans ?_
  rw [arg,arg,flat_eval,flat_eval,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (band_freq _) (abs_nonneg _)

theorem response_close (s : Setting) (z y : ℝ) :
    |response s z - response s y| ≤ |z-y|/2 := by
  unfold response
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine (sin_bound _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [phaseMean_close s z y]

theorem Fits.prob_close {s : Setting} (h : Fits c s) (hc : 0 < hubble c) (z y : ℝ) :
    |s.prob c (flat z) - s.prob c (flat y)| ≤ |z-y|/2 := by
  rw [flat_probability hc,flat_probability hc]
  have hr := h.reduction_range hc
  apply (response_close _ _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos hr.1]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hr.2) (by norm_num)
#print axioms band_freq
#print axioms phaseMean_close
#print axioms response_close
#print axioms Fits.prob_close

end ADM.Slice.GraphFlux.ProperNormal.Horizon
