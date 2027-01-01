import SlicePairBase
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Operator expectations on a compact parameter space -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

/-- A positive normalized real-linear map on continuous real functions.
No commutation or joint multiplicativity of its operator values is assumed. -/
structure Readout (Ω E : Type) [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  avg : C(Ω,ℝ) →L[ℝ] Op E
  one : avg 1 = 1
  self : ∀ f, IsSelfAdjoint (avg f)
  pos : ∀ f, (∀ x, 0 ≤ f x) → ∀ v, 0 ≤ (⟪v,avg f v⟫_ℂ).re

#print axioms Readout.avg
#print axioms Readout.pos
end ADM.Slice.ContinuousMeter
