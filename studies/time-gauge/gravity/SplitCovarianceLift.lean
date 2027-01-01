import SplitCovarianceTest
import SplitRelabel

/-! # Sufficiency and classification by a half-density factor -/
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

namespace Coordinates
variable (φ : Coordinates) {p q r : R}

theorem inverse_factor (h : r^2 = φ.J) : φ.b * r * r = 1 := by
  rw [mul_assoc,←sq,h,mul_comm,φ.jb]

/-- The square root of the Jacobian compensates for the change of variables. -/
def half (h : r^2 = φ.J) : R ≃+ R where
  toFun f := r * φ.σ f
  invFun g := φ.σ.symm (φ.b * r * g)
  left_inv f := by dsimp only; rw [←mul_assoc,φ.inverse_factor h,one_mul,RingEquiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    rw [RingEquiv.apply_symm_apply,←mul_assoc,mul_comm r,φ.inverse_factor h,one_mul]
  map_add' f g := by rw [map_add φ.σ,mul_add]

theorem half_variance (h : r^2 = φ.J) (f : R) :
    variance (φ.half h f) = variance f := by
  change V * avg (r * φ.σ f * (r * φ.σ f)) = V * avg (f * f)
  rw [show r * φ.σ f * (r * φ.σ f) = r^2 * φ.σ (f*f) by rw [map_mul φ.σ]; ring,
    h,φ.change]

theorem lift_of_weight {u : R} (hu : u*p = 1) (h : q^2 = φ.J * φ.σ (p^2)) :
    φ.Lift p q := by
  have hr : (q * φ.σ u)^2 = φ.J := by
    rw [mul_pow,h,←map_pow φ.σ,mul_assoc,←map_mul φ.σ,←mul_pow,mul_comm p,hu,
      one_pow,map_one,mul_one]
  refine ⟨relabel (φ.half hr) (φ.half_variance hr),fun f x => ?_⟩
  have e : φ.half hr (p*f) = q * φ.σ f := by
    change q * φ.σ u * φ.σ (p*f) = q * φ.σ f
    rw [mul_assoc,←map_mul φ.σ,←mul_assoc,hu,one_mul]
  rw [relabel_T,e]

theorem lift_iff {u : R} (hu : u*p = 1) :
    φ.Lift p q ↔ q^2 = φ.J * φ.σ (p^2) :=
  ⟨fun h => φ.weights (φ.active_of_lift h),φ.lift_of_weight hu⟩

theorem active_iff {u : R} (hu : u*p = 1) :
    φ.Active p q ↔ q^2 = φ.J * φ.σ (p^2) :=
  ⟨φ.weights,fun h => φ.active_of_lift (φ.lift_of_weight hu h)⟩

end Coordinates

#print axioms Coordinates.inverse_factor
#print axioms Coordinates.half_variance
#print axioms Coordinates.lift_of_weight
#print axioms Coordinates.lift_iff
#print axioms Coordinates.active_iff

end ADM.Split.Finite.GNS
