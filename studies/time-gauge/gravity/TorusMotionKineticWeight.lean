import TorusMotionKineticEstimate

/-! # The weighted term and the change in its inverse-volume factor -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler Filter
open scoped Topology
open TorusAtlas (Atlas Ball)
open TorusStaticKin (reduce hess)
open TorusLapse (Cap)
open Real (sqrt)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c C K δ η m y : ℝ} {u : Atlas s c} {d e : Input}

namespace Kinetic

def price (C : ℝ) := 1 + 2 * gaugePrice C + (2+C) * sizePrice C

theorem price_pos (hc : 0 ≤ C) : 0 < price C := by
  have hg := gaugePrice_nonneg hc
  have hs := sizePrice_nonneg C
  unfold price
  positivity

theorem Base.kinetic (h : Base u d K) (hk : 1 ≤ K) (hc : 36*K ≤ C) :
    |kineticTerm u d| ≤ price C * sqrt (excess u d) * waveSize d := by
  rw [term,abs_mul]
  have hc₀ : 0 ≤ C := by linarith only [hk,hc]
  refine (mul_le_mul h.weight_bound (h.bare_bound hk hc) (abs_nonneg _)
    (by norm_num)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (size_pos d)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold price
  linarith only [gaugePrice_nonneg hc₀,mul_nonneg hc₀ (sizePrice_nonneg C)]

private theorem weighted_step {w w' k k' : ℝ}
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hw : |w'| ≤ 2) (hdw : |w'-w| ≤ C*δ)
    (hk : |k| ≤ sizePrice C * y * m)
    (hdk : |k'-k| ≤ gaugePrice C * δ * m * (y + δ*m)) :
    |w'*k'-w*k| ≤ price C * δ * m * (y + δ*m) := by
  have hs := sizePrice_nonneg C
  have h₁ := mul_le_mul hw hdk (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := mul_le_mul hdw (hk.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hδ hm)) hs) hm))
    (abs_nonneg _) (mul_nonneg hc hδ)
  rw [show w'*k'-w*k = w'*(k'-k)+(w'-w)*k by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h₁ h₂).trans ?_
  have h₃ : 2*gaugePrice C + C*sizePrice C ≤ price C := by
    unfold price
    linarith only [hs]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₃ hδ) hm) (add_nonneg hy (mul_nonneg hδ hm)))
  ring

theorem Step.kinetic (h : Step u e d K C) (hk : 1 ≤ K) (hc : 36*K ≤ C) :
    |kineticTerm u e - kineticTerm u d| ≤ price C * ‖e-d‖ * waveSize d *
      (sqrt (excess u d) + ‖e-d‖ * waveSize d) := by
  exact weighted_step (by linarith only [hk,hc] : 0 ≤ C) (norm_nonneg _) (size_pos d)
    (Real.sqrt_nonneg _) h.finish.weight_bound h.w (h.start.bare_bound hk hc)
    (h.bare_diff hk hc)

#print axioms Base.kinetic
#print axioms Step.kinetic
end Kinetic
end ADM.Quantum.Motion
