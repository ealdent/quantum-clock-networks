import SplitMomentCellBase
import LatticeShearBase

/-! # The normalized smeared density and a uniform bound for the lapse -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def A (f : R) (j : ℕ) : Grid.Op Frequency Slot :=
  (Real.sqrt (count (W.index j)) : ℂ)⁻¹ •
    (∑ s, (sample (W.index j) f s : ℂ) • cell j s)

theorem sample_bound (f : R) : ∃ M : ℝ, 0 < M ∧ ∀ n (s : Site n), |sample n f s| ≤ M := by
  obtain ⟨b,h⟩ := Quantum.LatticeShear.fixed_bound f
  exact ⟨max b 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    fun n s => (h (node n s)).trans (le_max_left _ _)⟩

#print axioms A
#print axioms sample_bound

end ADM.Split.Moment
