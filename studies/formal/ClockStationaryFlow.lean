import Formal.ClockStationaryPhysical

/-!
Phase differences along the marker energy orbits define a one-parameter
unitary group. A constant b shifts only the overall phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

open Selection
variable (a b : ℝ) (s : SymmetricOp K)
def flow (τ : ℝ) : Operator X :=
  ∑ i, rotation (-(b+a*E i)) τ • B.part i

theorem start (u : X → ℂ) : flow B a b 0 u = u := by
  simp [flow,LinearMap.sum_apply,rotation,B.total]

include s
theorem on_band (τ : ℝ) (u : X → ℂ) (i : I) :
    B.part i (flow B a b τ u) = rotation (-(b+a*E i)) τ • B.part i u := by
  simp only [flow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,B.split s]
  simp [smul_ite]

theorem constant_weight (τ : ℝ) (u : X → ℂ) :
    weight (flow B a b τ u) = weight u := by
  have e (r : ℝ) : Complex.normSq (rotation r τ) = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,rotation_unit,Complex.ofReal_one]
  rw [← Grouped.mass B (flow B a b τ u)]
  simp only [on_band B a b s,smul_mass,e,one_mul,Grouped.mass]

theorem combine (t r : ℝ) (u : X → ℂ) :
    flow B a b t (flow B a b r u) = flow B a b (t+r) u := by
  have e (x : ℝ) : rotation x t * rotation x r = rotation x (t+r) := by
    rw [rotation,rotation,rotation,← Complex.exp_add,mul_add,Complex.ofReal_add,add_mul]
  conv_lhs => arg 1; unfold flow
  conv_rhs => arg 1; unfold flow
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,on_band B a b s,smul_smul,e]

end ClockNetwork.Stationary
