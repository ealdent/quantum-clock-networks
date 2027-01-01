import Mathlib.Analysis.Complex.PhragmenLindelof

/-! # The analytic input for a two-sided interval of time differences -/
namespace ADM.Slice.Confidence.Harmonic

def Estimate (a b k : ℝ) : Prop :=
  ∀ {F : ℂ → ℂ} {E C : ℝ}, 0 ≤ C →
    DiffContOnCl ℂ F {z | 0 < z.re} →
    (∀ ⦃z : ℂ⦄, 0 ≤ z.re → ‖F z‖ ≤ 1) →
    (∀ x : ℝ, 0 < x → Real.exp (-(x*E)) ≤ ‖F x‖) →
    (∀ t : ℝ, a < |t| → |t| < b → ‖F (t*Complex.I)‖ ≤ C) →
    Real.exp (-(k*E)) ≤ C

#print axioms Estimate
end ADM.Slice.Confidence.Harmonic
