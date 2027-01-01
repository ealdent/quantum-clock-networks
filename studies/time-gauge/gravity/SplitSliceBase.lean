import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Uniform clock slice bounds for arbitrary finite families -/
noncomputable section
namespace ADM.Split.Clock
open scoped InnerProductSpace
open Finset
set_option maxHeartbeats 700000

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The slice of a unit joint state contracts vectors. Its total squared
norm on a finite family is bounded by any absolute Gram row bound. -/
structure Slices (T : H → K) : Prop where
  contraction : ∀ x, ‖T x‖ ≤ ‖x‖
  trace : ∀ (m : ℕ) (v : Fin m → H) (C : ℝ), 0 ≤ C →
    (∀ i, ∑ l, ‖⟪v i,v l⟫_ℂ‖ ≤ C) → ∑ i, ‖T (v i)‖^2 ≤ C

#print axioms Slices
#print axioms Slices.contraction
#print axioms Slices.trace
end ADM.Split.Clock
