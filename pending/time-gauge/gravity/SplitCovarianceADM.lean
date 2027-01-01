import SplitCovarianceLift
import SplitStretch

/-! # The weight minus five lapse admits exactly the volume preserving changes on one Gaussian space -/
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

theorem eleventh_injective : Function.Injective (fun p : R => p ^ 11) := by
  intro p q h
  apply eval_ext
  intro x
  have e := congrArg (eval x) h
  simp only [map_pow] at e
  exact (show Odd 11 from ⟨5,rfl⟩).pow_injective e

namespace Coordinates
variable (φ : Coordinates)

theorem scale_eq (r s : R) : (s * φ.b^5)^2 = φ.J * φ.σ (r^2) ↔
    s^2 = φ.J^11 * φ.σ (r^2) := by
  have h : φ.b^10 * φ.J^10 = 1 := by rw [←mul_pow,mul_comm,φ.jb,one_pow]
  rw [mul_pow,←pow_mul,show (5:ℕ)*2 = 10 by decide]
  constructor
  · intro he
    calc
      s^2 = s^2 * φ.b^10 * φ.J^10 := by rw [mul_assoc,h,mul_one]
      _ = _ := by rw [he]; ring
  · intro he
    rw [he]
    calc
      _ = φ.J * φ.σ (r^2) * (φ.b^10 * φ.J^10) := by ring
      _ = _ := by rw [h,mul_one]

theorem fixed_weight : (φ.b^5)^2 = φ.J * φ.σ ((1:R)^2) ↔ φ.J = 1 := by
  have h := φ.scale_eq 1 1
  simp only [one_mul,one_pow,map_one,mul_one] at h
  rw [one_pow,map_one,mul_one,h]
  exact ⟨fun e => eleventh_injective (by simpa only [one_pow] using e.symm),
    fun e => by rw [e,one_pow]⟩

/-- Weight −5 of the density-six normal. -/
def lapse (f : R) : R := φ.b^5 * φ.σ f

theorem fixed_active : φ.Active 1 (φ.b^5) ↔ φ.J = 1 :=
  (φ.active_iff (one_mul (1:R))).trans φ.fixed_weight

theorem fixed_lift : φ.Lift 1 (φ.b^5) ↔ φ.J = 1 :=
  (φ.lift_iff (one_mul (1:R))).trans φ.fixed_weight

theorem adm_iff :
    (∃ U : K ≃ₗᵢ[ℂ] K, ∀ f x, U (T f x) = T (φ.lapse f) (U x)) ↔ φ.J = 1 := by
  simpa only [Lift,lapse,one_mul] using φ.fixed_lift

end Coordinates

namespace Stretch
variable {a : ℝ}

def coords (ha : |a| < 1) : Coordinates := ⟨σ ha,J a,b ha,J_mul_b ha,avg_change ha⟩

theorem no_lift (ha : |a| < 1) (hne : a ≠ 0) :
    ¬ ∃ U : K ≃ₗᵢ[ℂ] K, ∀ f x, U (T f x) = T ((coords ha).lapse f) (U x) :=
  fun h => J_ne hne ((coords ha).adm_iff.mp h)

theorem no_active (ha : |a| < 1) (hne : a ≠ 0) :
    ¬ (coords ha).Active 1 ((b ha)^5) :=
  fun h => J_ne hne ((coords ha).fixed_active.mp h)

end Stretch

#print axioms eleventh_injective
#print axioms Coordinates.scale_eq
#print axioms Coordinates.fixed_weight
#print axioms Coordinates.fixed_active
#print axioms Coordinates.fixed_lift
#print axioms Coordinates.adm_iff
#print axioms Stretch.no_lift
#print axioms Stretch.no_active

end ADM.Split.Finite.GNS
