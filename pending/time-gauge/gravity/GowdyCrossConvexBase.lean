import GowdyCrossADM

/-! # Rescaled energy and its production in the two-polarization equations -/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real

def E (φ ψ : Field) (t : ℝ) : ℝ := t * ∫ x in 0..2*π, density φ ψ (t,x)

def production (φ ψ : Field) (p : ℝ × ℝ) : ℝ := dx φ p ^ 2 + weight φ p * dt ψ p ^ 2

def growth (φ ψ : Field) (t : ℝ) : ℝ := t * ∫ x in 0..2*π, production φ ψ (t,x)

#print axioms E
#print axioms production
#print axioms growth
end ADM.Gowdy.Cross.Convex
