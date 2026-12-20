import Formal.ClockRankCostBlocks
import Mathlib.Analysis.Matrix.Order

/-!
Use actual complex density matrices. The measurement convention
is the trace of the effect times the input, and the input matrix
of a pure vector is its outer product with its adjoint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}

abbrev Mat (X : Type) := Matrix X X ℂ

structure State (ρ : Mat X) : Prop where
  positive : ρ.PosSemidef
  normalized : ρ.trace = 1

def ray (u : X → ℂ) : Mat X := Matrix.vecMulVec u (star u)

theorem ray_psd (u : X → ℂ) : (ray u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

theorem trace_ray (u : X → ℂ) : (ray u).trace = (weight u:ℂ) := by
  rw [ray,Matrix.trace_vecMulVec,dotProduct_comm,← dot_self]
  rfl

theorem ray_prob (E : Operator X) (u : X → ℂ) :
    (LinearMap.toMatrix' E * ray u).trace = dot u (E u) := by
  rw [ray,Matrix.mul_vecMulVec,LinearMap.toMatrix'_mulVec,Matrix.trace_vecMulVec,
    dotProduct_comm]
  rfl

theorem orthogonal {u v : X → ℂ} (g : dot u v = 0) : ray u * ray v = 0 := by
  have h : dotProduct (star u) v = 0 := g
  rw [ray,ray,Matrix.vecMulVec_mul_vecMulVec,h,zero_smul]
  ext i j
  simp [Matrix.vecMulVec_apply]

theorem sum_psd (w : I → ℝ) (v : I → X → ℂ) (p : ∀ i, 0 ≤ w i) :
    (∑ i, w i • ray (v i)).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact sum_nonneg fun i _ => ((ray_psd _).smul (p i)).nonneg

end ClockNetwork.BinaryStates
