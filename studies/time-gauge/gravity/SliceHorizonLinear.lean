import SliceHorizonLamp

/-! # One fixed localized setting detects late conformal increments -/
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
theorem lamp_linear (n : ℕ) (hz : |z| ≤ 1/4) (hy : |y| ≤ 1/4) (hle : z ≤ y) :
    ((y-z)/2) * avg lamp ≤ phaseMean (unitProbe n) y - phaseMean (unitProbe n) z := by
  let f := fun a => C (flat a) (freq axial.val.1) axial.val.1 (offset true)
  change ((y-z)/2) * avg lamp ≤ avg (f y * lamp) - avg (f z * lamp)
  rw [← map_sub,← sub_mul,← smul_eq_mul,← map_smul]
  apply avg_mono
  intro x
  rw [map_smul,smul_eq_mul,map_mul,map_sub,lamp_phase,lamp_phase]
  by_cases he : eval x lamp = 0
  · rw [he,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (mask_mem _ _ x).1
  have ht (a : ℝ) (ha : a ∈ Icc (z-x 0) (y-x 0)) : 1/2 ≤ Real.cos a := by
    have hv : |a+x 0| ≤ 1/4 := abs_le.mpr ⟨by linarith [ha.1,(abs_le.mp hz).1],
      by linarith [ha.2,(abs_le.mp hy).2]⟩
    simpa only [add_sub_cancel_right] using lamp_margin he hv
  simpa only [sub_sub_sub_cancel_right] using sin_margin (sub_le_sub_right hle (x 0)) ht

theorem lamp_response (n : ℕ) (hz : |z| ≤ 1/4) (hy : |y| ≤ 1/4) (hle : z ≤ y) :
    (avg lamp/16) * (y-z) ≤ response (unitProbe n) y - response (unitProbe n) z := by
  have hi := lamp_linear n hz hy hle
  have hb (t : ℝ) : |phaseMean (unitProbe n) t / 2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [phaseMean_small (unitProbe n) t]
  have hv : phaseMean (unitProbe n) z / 2 ≤ phaseMean (unitProbe n) y / 2 := by
    linarith only [hi,mul_nonneg (half_pos (show (0:ℝ)<1 by norm_num)).le
      (mul_nonneg (sub_nonneg.mpr hle) lamp_mean.le)]
  unfold response
  linarith only [hi,sin_small_margin hv (hb _) (hb _)]
#print axioms lamp_linear
#print axioms lamp_response

end ADM.Slice.GraphFlux.ProperNormal.Horizon
