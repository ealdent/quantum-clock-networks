import SplitCovarianceADM
import SplitVolume

/-! # Metric volume restores covariance between Gaussian sectors -/
noncomputable section
namespace ADM.Split.Finite.GNS
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Moment (V variance avg_strict)
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

/-- The (metric-dependent) covariance is V times the average of ρ^11 f². -/
def clockStep (ρ : Volume) (f : R) := T (ρ.weight * f)

theorem clock_variance (ρ : Volume) (f : R) :
    variance (ρ.weight * f) = V * avg (ρ.val ^ 11 * f^2) := by
  rw [variance,←ρ.weight_sq]
  apply congrArg (fun z : R => V * avg z)
  ring

namespace Coordinates
variable (φ : Coordinates) (ρ ρ' : Volume)

theorem squared :
    (ρ'.weight * φ.b^5)^2 = φ.J * φ.σ (ρ.weight^2) ↔ ρ'.val = φ.J * φ.σ ρ.val := by
  rw [φ.scale_eq,ρ'.weight_sq,ρ.weight_sq,map_pow φ.σ,←mul_pow]
  exact eleventh_injective.eq_iff

theorem weak_transport :
    φ.Active ρ.weight (ρ'.weight * φ.b^5) ↔ ρ'.val = φ.J * φ.σ ρ.val := by
  obtain ⟨u,hu⟩ := ρ.weight_inv
  exact (φ.active_iff hu).trans (φ.squared ρ ρ')

/-- No restriction on what the implementing unitary does to the original copy. -/
theorem transport :
    (∃ U : K ≃ₗᵢ[ℂ] K, ∀ f x, U (clockStep ρ f x) =
      clockStep ρ' (φ.lapse f) (U x)) ↔ ρ'.val = φ.J * φ.σ ρ.val := by
  obtain ⟨u,hu⟩ := ρ.weight_inv
  simpa only [Lift,clockStep,lapse,mul_assoc] using
    (φ.lift_iff hu).trans (φ.squared ρ ρ')

def identity : Coordinates where
  σ := RingEquiv.refl R
  J := 1
  b := 1
  jb := one_mul _
  change f := by rw [one_mul]; rfl

theorem same_labels : identity.Active ρ.weight ρ'.weight ↔ ρ' = ρ := by
  have t := identity.weak_transport ρ ρ'
  simp only [identity,one_pow,mul_one,one_mul,RingEquiv.refl_apply] at t
  exact t.trans ⟨fun e => Volume.ext e,fun e => congrArg Volume.val e⟩

end Coordinates

#print axioms clock_variance
#print axioms Coordinates.squared
#print axioms Coordinates.weak_transport
#print axioms Coordinates.transport
#print axioms Coordinates.same_labels

end ADM.Split.Finite.GNS
