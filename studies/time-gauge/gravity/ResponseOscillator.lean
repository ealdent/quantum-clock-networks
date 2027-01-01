import OscillatorStates
import OscillatorRisk

/-! # Selection, local implementation, and finite clock readings

This module connects one admissible response to the old normalized,
order-positive constrained state. The representation and the coherent
reference experiment are additional inputs to that state.
-/
noncomputable section
namespace ADM.Quantum.Stationary.Response

open TorusSpace HalfFock HalfFock.Oscillator
open scoped InnerProductSpace
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2200

theorem vacuum_response (u : Interaction) (r : Critical u) {m : ℝ} (hm : 0 < m) :
    let J := gaussian u r (amp m)
    Joint u r J ∧ Weight.OrderPositive J ∧ J (Weight.start _) = 1 ∧
    Extends u r (amp m) (m^2) (floorVariance m) ∧
    (∀ p, J p = ⟪embed 1,embed (project u r m p)⟫_ℂ) ∧
    IsSelfAdjoint (Oscillator.energy hm) ∧ (energyCore m).graph.topologicalClosure = (Oscillator.energy hm).graph ∧
    (∀ x : (Oscillator.energy hm).domain, 0 ≤ (⟪x.val,Oscillator.energy hm x⟫_ℂ).re) ∧
    (embed 1,0) ∈ (Oscillator.energy hm).graph ∧
    ∀ (L : R) (X : R × R) (ψ : Space), evolve m L (pulse m X ψ) =
      pulse m (rotate m L X) (evolve m L ψ) := by
  obtain ⟨hj,ho,hu⟩ := gaussian_state u r (amp m)
  exact ⟨hj,ho,hu,floor_extension u r hm,fun p => (project_vacuum u r m p).symm,
    energy_selfAdjoint hm,energy_closure hm,energy_nonnegative hm,vacuum_eigen hm,
    evolve_pulse hm⟩

#print axioms vacuum_response
end ADM.Quantum.Stationary.Response
