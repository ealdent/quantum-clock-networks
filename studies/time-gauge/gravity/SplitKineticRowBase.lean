import SplitIIDBase
import SplitMomentVariance

/-! # The unit-amplitude kinetic variable in each site algebra -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM
open Grid (gram)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

attribute [local irreducible] kinetic potential


def K (n : ℕ) (x : Site n) := (expand n kinetic x).wick (Peak.F n)

theorem K_centered (n : ℕ) (x : Site n) : Cloud.test 1 1 (K n x) = 0 :=
  Peak.kinetic_centered n x

theorem K_variance (n : ℕ) (x : Site n) : Cloud.test 1 1 (K n x ^ 2) = (V:ℂ) := by
  rw [pow_two]
  exact V_spec n x

#print axioms K
#print axioms K_centered
#print axioms K_variance
end ADM.Split.Moment
