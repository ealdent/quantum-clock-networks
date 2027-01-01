import SplitMomentFourGrid
import SplitMomentCellFour

/-! # Uniform fourth moments of the normalized split ADM normal -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM TorusSpace Filter
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential cell A

theorem fourth_uniform (u v : Grid.Poly Frequency Slot) (f : R) :
    ∃ C : ℝ, 0 < C ∧ ∀ j,
      ‖Grid.gram u ((A f j * A f j * A f j * A f j) v)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := fourth_cells u v
  exact Four.smeared u v f hC h

theorem fourth (u v : Grid.Poly Frequency Slot) (f : R) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖Grid.gram u ((A f j * A f j * A f j * A f j) v)‖ ≤ C := by
  obtain ⟨C,_,h⟩ := fourth_uniform u v f
  exact ⟨C,Eventually.of_forall h⟩

#print axioms fourth_uniform
#print axioms fourth
end ADM.Split.Moment
