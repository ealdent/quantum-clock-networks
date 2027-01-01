import SplitCovarianceVolume
import SplitVolumeMetric

/-! # One unitary per spatial map transports the lapse actions of all positive metrics -/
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
variable (φ : Coordinates) (hJ : ∀ x, 0 < eval x φ.J)

def halfRoot := (Volume.mk φ.J hJ).weight * φ.b^5

theorem halfRoot_sq : (φ.halfRoot hJ)^2 = φ.J := by
  rw [halfRoot,mul_pow,Volume.weight_sq,←pow_mul,show 5*2=10 by decide]
  change φ.J ^ 11 * φ.b ^ 10 = φ.J
  rw [show φ.J ^ 11 = φ.J * φ.J^10 by ring,mul_assoc,←mul_pow,φ.jb,one_pow,mul_one]

def carry : K ≃ₗᵢ[ℂ] K :=
  relabel (φ.half (φ.halfRoot_sq hJ)) (φ.half_variance (φ.halfRoot_sq hJ))

theorem carry_zero (x : Space) : φ.carry hJ (η 0 x) = η 0 x :=
  relabel_zero _ _ x

theorem carry_action (f : R) (x : K) :
    φ.carry hJ (T f x) = T (φ.halfRoot hJ * φ.σ f) (φ.carry hJ x) :=
  relabel_T _ _ _ _

variable (hσ : ∀ f : R, (∀ x, 0 < eval x f) → ∀ x, 0 < eval x (φ.σ f))

theorem factor (ρ : Volume) (f : R) :
    φ.halfRoot hJ * φ.σ (ρ.weight * f) =
      (Volume.pull φ hJ hσ ρ).weight * φ.lapse f := by
  rw [Volume.pull_weight,halfRoot,lapse,map_mul φ.σ]
  ring

theorem carry_all (ρ : Volume) (f : R) (x : K) :
    φ.carry hJ (clockStep ρ f x) =
      clockStep (Volume.pull φ hJ hσ ρ) (φ.lapse f) (φ.carry hJ x) := by
  rw [clockStep,φ.carry_action,φ.factor hJ hσ,clockStep]

theorem carry_unique (ρ : Volume) (U : K ≃ₗᵢ[ℂ] K)
    (h₀ : ∀ x, U (η 0 x) = η 0 x)
    (hU : ∀ f x, U (clockStep ρ f x) =
      clockStep (Volume.pull φ hJ hσ ρ) (φ.lapse f) (U x)) : U = φ.carry hJ := by
  apply relabel_unique _ _ U h₀
  intro f x
  obtain ⟨u,hu⟩ := ρ.weight_inv
  have e : ρ.weight * (u*f) = f := by rw [←mul_assoc,mul_comm ρ.weight,hu,one_mul]
  have k := hU (u*f) x
  rw [clockStep,clockStep,e,←φ.factor hJ hσ,e] at k
  exact k

end Coordinates

namespace Stretch
variable {a : ℝ} (ha : |a| < 1)

theorem metric_transport (z : Quantum.Q) (f : R) (x : K) :
    (coords ha).carry (J_pos ha) (clockStep (Volume.ofConfig z) f x) =
      clockStep (Volume.ofConfig (pullConfig ha z)) ((coords ha).lapse f)
        ((coords ha).carry (J_pos ha) x) := by
  rw [pullConfig_volume]
  exact (coords ha).carry_all (J_pos ha) (σ_pos ha) _ _ _

end Stretch

#print axioms Coordinates.halfRoot_sq
#print axioms Coordinates.carry_zero
#print axioms Coordinates.carry_action
#print axioms Coordinates.factor
#print axioms Coordinates.carry_all
#print axioms Coordinates.carry_unique
#print axioms Stretch.metric_transport

end ADM.Split.Finite.GNS
