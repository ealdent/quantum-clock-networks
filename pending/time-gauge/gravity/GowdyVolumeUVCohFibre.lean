import GowdyVolumeUVCohShift

/-! # Unframed high-frequency limit on every regular graph fibre -/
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

def modeValue (n : ℕ) (x z : Radiation) : ℂ := ((n:ℂ)+1)*⟪x,probe n 0 1 z⟫_ℂ

theorem shift_plus (k b : ℝ) (n : ℕ) (x z : Radiation) :
    modeValue n ((chart k b).symm x) ((chart k b).symm z) =
      modeValue n x z + ⟪x,shift k b n z⟫_ℂ := by
  rw [modeValue,modeValue,chart_symm,probe,
    Product.entry_cov ground _ _ (chart_tendsto (-k) b),
    LinearIsometryEquiv.inner_map_map,atSite_symm,neg_neg,shift,probe,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_sub_right]
  ring

theorem fibre_limit (hk : k ≠ 0)
    (hx : (x,y) ∈ rowGraph s k b) (hz : (z,w) ∈ rowGraph s k b) :
    Tendsto (fun n => modeValue n ((chart k b).symm x) ((chart k b).symm z))
      atTop (𝓝 (-Complex.I * (shearScale b:ℂ) * k * ⟪x,z⟫_ℂ)) := by
  simp_rw [shift_plus]
  simpa only [zero_add,modeValue] using
    (regular_decay hk hx hz).add (shift_tail hk b x z)

theorem mixing_le (n : ℕ) (x : Radiation) : ‖mixing n x‖ ≤ 6*‖x‖ := by
  simp only [mixing,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (probe_le n 1 1 x) (probe_le n 0 0 x)))
      (norm_smul_le _ _))) (norm_smul_le _ _)).trans ?_)
  rw [Complex.norm_ofNat]
  linarith [probe_le n 0 2 x,probe_le n 0 1 x]

theorem rate_le (k b : ℝ) (n : ℕ) :
    |shearRate (omega k n) b| ≤ |2*shearScale b*k| := by
  rw [← scaled_rate k b n,abs_mul,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by simp)

#print axioms shift_plus
#print axioms fibre_limit
#print axioms mixing_le
#print axioms rate_le

end ADM.Gowdy.VolumeUV.Coherence
