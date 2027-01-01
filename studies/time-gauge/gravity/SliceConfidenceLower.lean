import SliceConfidenceBase

/-! # An exponential lower bound on worst-case error for any finite clock on the positive sector -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy GroupLaw
variable {ι : Type} [Fintype ι] {a T δ ε : ℝ}

open Resolve
variable {D : Detector ι Space} {x : ↥(GroupLaw.domain Hardy.flow)}

theorem Accurate.return_bound (h : Accurate D x.val T δ ε) (hx : ‖x.val‖ = 1)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144 * δ ≤ T) :
    Real.exp (-28*δ*(⟪x.val,energy Hardy.flow x⟫_ℂ).re) ≤ 2 * Real.sqrt ε := by
  have hb := survival x hx (show 0 < 2*δ by positivity)
    (show 0 ≤ 2*Real.sqrt ε by positivity)
    (fun t h₁ h₂ => h.pair hx hd.le he h₁ (by linarith))
  rwa [show (-14:ℝ)*(2*δ) = -28*δ by ring] at hb

theorem Accurate.failure_floor (h : Accurate D x.val T δ ε) (hx : ‖x.val‖ = 1)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144 * δ ≤ T) :
    Real.exp (-56*δ*(⟪x.val,energy Hardy.flow x⟫_ℂ).re) / 4 ≤ ε := by
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le (h.return_bound hx hd he hT) 2
  rw [mul_pow,Real.sq_sqrt he,sq,← Real.exp_add] at h'
  rw [show -56*δ*(⟪x.val,energy Hardy.flow x⟫_ℂ).re =
    -28*δ*(⟪x.val,energy Hardy.flow x⟫_ℂ).re + -28*δ*(⟪x.val,energy Hardy.flow x⟫_ℂ).re by ring]
  linarith

theorem Accurate.energy (h : Accurate D x.val T δ ε) (hx : ‖x.val‖ = 1)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144 * δ ≤ T) :
    Real.log (1/(4*ε)) / (56*δ) ≤ (⟪x.val,GroupLaw.energy Hardy.flow x⟫_ℂ).re := by
  have hb := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp (h.failure_floor hx hd he hT)
  rw [mul_comm ε] at hb
  have hz := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hz
  rw [one_div,Real.log_inv,div_le_iff₀ (by positivity)]
  linarith

#print axioms Accurate.return_bound
#print axioms Accurate.failure_floor
#print axioms Accurate.energy

end Confidence

end ADM.Slice
