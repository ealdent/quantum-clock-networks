import SplitOrbitBase
import SplitCovarianceDiscontinuity

/-! # Fibre geometry and the absence of sharp invariant-volume summands -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
open Boost (coords)
open ADM.Gowdy
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

open Moment (variance)

/-- The weight at rapidity s comes from the transported flat metric. -/
def ρ (s : ℝ) : Volume := Boost.density s Volume.flat

theorem ρ_zero : ρ 0 = Volume.flat := Boost.density_zero _

theorem ρ_config (s : ℝ) (f : TorusSpace.R) :
    ρ s = Volume.ofConfig (Boost.config s (Quantum.flat f)) := by
  rw [Boost.config_volume,Volume.ofConfig_flat]
  rfl

theorem ρ_injective : Function.Injective ρ := Boost.density_injective Volume.flat

theorem ρ_add (a s : ℝ) : ρ (a+s) = Boost.density a (ρ s) :=
  Boost.density_add _ _ _

def carry (s : ℝ) : K ≃ₗᵢ[ℂ] K := (coords s).carry (Boost.J_pos s)

/-- Pointwise unitary equivalence, including every rapidity. -/
theorem carry_step (s : ℝ) (f : TorusSpace.R) (x : K) :
    carry s (atFiber s f x) = clockStep (ρ s) f (carry s x) := by
  have h := (coords s).carry_all (Boost.J_pos s) (Boost.σ_pos s)
    Volume.flat ((coords (-s)).lapse f) x
  rw [←Boost.lapse_add,add_neg_cancel,Boost.lapse_zero,
    clockStep,Volume.flat_weight,one_mul] at h
  exact h

theorem fiber_variance (s : ℝ) (f : TorusSpace.R) :
    variance ((coords (-s)).lapse f) = variance ((ρ s).weight * f) := by
  have e := (coords s).factor (Boost.J_pos s) (Boost.σ_pos s)
    Volume.flat ((coords (-s)).lapse f)
  rw [←Boost.lapse_add,add_neg_cancel,Boost.lapse_zero,Volume.flat_weight,one_mul] at e
  rw [← (coords s).half_variance ((coords s).halfRoot_sq (Boost.J_pos s))]
  exact congrArg variance e

private theorem K_has_vector : ∃ x : K, x ≠ 0 := by
  by_contra! h
  apply zero_ne_one (α := TorusSpace.R)
  apply T_injective
  apply LinearIsometryEquiv.ext
  intro x
  rw [h x,map_zero,map_zero]

/-- No positive-volume sector embeds isometrically with the same lapse labels. -/
theorem no_contains (ν : Volume) (E : K →ₗᵢ[ℂ] H) : ¬ Contains R ν E := by
  intro h
  obtain ⟨x,hx⟩ := K_has_vector
  refine h.discontinuous U ?_ hx ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨coords t, fun _ => 1, Boost.moved ν (ne_of_gt ht), fun _ => norm_one,
      fun f v => by rw [one_smul]; exact covariance t f v⟩
  · have c := (U_strong (E x)).tendsto 0
    rw [U_zero] at c
    exact c.mono_left nhdsWithin_le_nhds

#print axioms ρ
#print axioms ρ_zero
#print axioms ρ_config
#print axioms ρ_injective
#print axioms ρ_add
#print axioms carry
#print axioms carry_step
#print axioms fiber_variance
#print axioms no_contains

end ADM.Split.Finite.GNS.Orbit
