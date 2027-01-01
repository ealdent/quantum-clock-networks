import GowdyVolumeProp

/-! # A polarized pair in the instantaneous oscillator basis -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Complex

/-- Frequency parameter w = 8π n / k. The two columns encode a pair of
opposite spatial frequencies, initialized in their instantaneous vacuum. -/
structure Pair (w a : ℝ) where
  u : ℝ → ℂ
  v : ℝ → ℂ
  u_init : u a = 1
  v_init : v a = 0
  du : ∀ b : ℝ, HasDerivAt u (v b / 2) b
  dv : ∀ b : ℝ, HasDerivAt v (u b / 2 - I * (w:ℂ) * (Real.exp b:ℂ) * v b) b
  det : ∀ b : ℝ, ‖u b‖^2 - ‖v b‖^2 = 1

/-- Signed candidate vacuum phase. -/
def theta (w a b : ℝ) : ℝ := (Real.exp (-a) - Real.exp (-b)) / (4*w)

variable {w a : ℝ}

namespace Pair
variable (p : Pair w a)

def ratio (b : ℝ) : ℂ := p.v b / p.u b
def vac (b : ℝ) : ℂ := (p.u b)⁻¹
def amp (b : ℝ) (j : ℕ) : ℂ := p.vac b * p.ratio b ^ j

theorem one_le (b : ℝ) : 1 ≤ ‖p.u b‖ := by
  nlinarith only [p.det b,sq_nonneg ‖p.v b‖,norm_nonneg (p.u b)]

theorem un (b : ℝ) : p.u b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (p.one_le b))

theorem ratio_lt (b : ℝ) : ‖p.ratio b‖ < 1 := by
  rw [ratio,norm_div,div_lt_one (norm_pos_iff.mpr (p.un b))]
  nlinarith only [p.det b,norm_nonneg (p.u b),norm_nonneg (p.v b)]

theorem vac_le (b : ℝ) : ‖p.vac b‖ ≤ 1 := by
  rw [vac,norm_inv]
  exact inv_le_one_of_one_le₀ (p.one_le b)

end Pair

#print axioms Pair.one_le
#print axioms Pair.un
#print axioms Pair.ratio_lt
#print axioms Pair.vac_le

end ADM.Gowdy.VolumeUV
