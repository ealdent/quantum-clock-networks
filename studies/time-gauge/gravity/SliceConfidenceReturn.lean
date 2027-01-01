import SliceConfidenceHalf
import SliceLaplace

/-! # Return amplitudes must survive somewhere in every multiplicative time interval -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Confidence
open Hardy GroupLaw
variable {a T δ ε : ℝ}

theorem survival (x : ↥(GroupLaw.domain flow)) (hx : ‖x.val‖ = 1)
    (ha : 0 < a) (he : 0 ≤ ε)
    (ht : ∀ t : ℝ, a < |t| → |t| < 36*a →
      ‖⟪x.val,flow t x.val⟫_ℂ‖ ≤ ε) :
    Real.exp (-14*a*(⟪x.val,energy flow x⟫_ℂ).re) ≤ ε := by
  apply window ha he (laplace_diff x) (fun _ h => laplace_norm x hx h)
    (laplace_lower x hx (by positivity))
  intro t h₁ h₂
  rw [laplace_boundary]
  exact ht t h₁ h₂

#print axioms survival

end Confidence

end ADM.Slice
