import GowdyCrossBase

/-! # Spatial and temporal derivatives of the dual scalar -/

noncomputable section
namespace ADM.Gowdy.Cross
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 760000

variable {f ψ χ : Field} {s t : ℝ}

/-- Dual equations on the universal cover of the positive-time cylinder. -/
structure Dual (f ψ : Field) : Prop where
  t : ∀ p : ℝ × ℝ, 0 < p.1 → dt ψ p = p.1 * dx f p
  x : ∀ p : ℝ × ℝ, 0 < p.1 → dx ψ p = p.1 * dt f p

/-- The dual potential equals c at (s,0). -/
def dual (f : Field) (s c : ℝ) (p : ℝ × ℝ) : ℝ :=
  c + (∫ u in s..p.1, u * dx f (u,p.2)) + (∫ y in 0..p.2, s * dt f (s,y))

theorem dual_base (f : Field) (s c : ℝ) : dual f s c (s,0) = c := by
  simp [dual]

#print axioms Dual
#print axioms Dual.t
#print axioms Dual.x
#print axioms dual
#print axioms dual_base

end ADM.Gowdy.Cross
