import GowdyOrbitReadFull

/-! # The determinant test under rescaling -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical OrbitLimit
open scoped InnerProductSpace ComplexConjugate
variable {X Y X' Y' : ℕ → ℝ} {r t : ℝ}

def Degenerate (x y a b : fixed) := ⟪x,a⟫_ℂ * ⟪y,b⟫_ℂ = ⟪x,b⟫_ℂ * ⟪y,a⟫_ℂ

theorem degenerate_iff {x y a b : fixed} {c d e f : ℂ}
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    c * e * ⟪x,a⟫_ℂ * (d * f * ⟪y,b⟫_ℂ) = c * f * ⟪x,b⟫_ℂ * (d * e * ⟪y,a⟫_ℂ) ↔
    Degenerate x y a b := by
  unfold Degenerate
  constructor
  · intro h
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hd) he) hf)
    linear_combination h
  · intro h
    linear_combination c*d*e*f*h

theorem scale_degenerate (x y : fixed) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (a b : fixed) :
    Degenerate (c • x) (d • y) a b ↔ Degenerate x y a b := by
  unfold Degenerate
  rw [inner_smul_left,inner_smul_left,inner_smul_left,inner_smul_left,mul_mul_mul_comm,
    mul_mul_mul_comm _ ⟪x,b⟫_ℂ]
  exact mul_right_inj' (mul_ne_zero (by simpa using hc) (by simpa using hd))

#print axioms degenerate_iff
#print axioms scale_degenerate

end ADM.Gowdy.OrbitRead
