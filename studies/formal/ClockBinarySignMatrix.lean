import Formal.ClockBinaryStatesBorn
import Formal.ClockReservoirSpectrum

/-!
Use the same function-space operators for spectral
decomposition and for Born probabilities. Expand a Hermitian
matrix as a sum of signed rays in a complete orthonormal
basis with multiplicities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinarySign
open Readout Resonance Register Offset Apparatus Grouped

open Reservoir BinaryStates Selection
open scoped ComplexConjugate
variable {Z J : Type} [Fintype Z] [Fintype J] [DecidableEq J]
variable {A T U : Operator Z} {D : Mat Z} {a : ℝ} {v : Z → ℂ}

def mat (T : Operator Z) := LinearMap.toMatrix' T
def op (D : Mat Z) := Matrix.toLin' D

theorem matrix (D : Mat Z) : mat (op D) = D := LinearMap.toMatrix'_toLin' D
theorem recover (T : Operator Z) : op (mat T) = T := Matrix.toLin'_toMatrix' T
theorem apply (D : Mat Z) (v : Z → ℂ) (i : Z) : op D v i = ∑ j, D i j * v j := rfl

theorem symmetric (h : D.IsHermitian) : SymmetricOp (op D) := by
  intro u v
  change star u ⬝ᵥ D.mulVec v = star (D.mulVec u) ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec,Matrix.star_mulVec,h.eq]

theorem norm_one (B : Reservoir.Basis A J) (j : J) : weight (B.vec j) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,B.orth,if_pos rfl,Complex.ofReal_one]

theorem spectral (B : Reservoir.Basis A J) :
    mat A = ∑ j, B.energy j • ray (B.vec j) := by
  ext x y
  have e := Reservoir.decode B (A (Meter.ket y))
  have k : (fun z => if z = y then (1:ℂ) else 0) = Meter.ket y := by
    funext z
    simp [Meter.ket,eq_comm]
  rw [mat,LinearMap.toMatrix'_apply,k,← congrFun e x]
  change expand _ _ x = _
  simp only [expand,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,ray,
    Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,diagonalize]
  refine sum_congr rfl fun i _ => ?_
  have q : Reservoir.component B (Meter.ket y) i = conj (B.vec i y) := by
    simp [Reservoir.component,Family.coefficients,dot,Meter.ket]
  rw [q];ring

theorem signed_mean (B : Reservoir.Basis A J) (T : Operator Z) :
    probability T (mat A) = ∑ j, B.energy j * mean T (B.vec j) := by
  rw [spectral B]
  simp only [probability,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
    ray_prob,Complex.real_smul,Complex.re_sum,Complex.re_ofReal_mul,mean]

end ClockNetwork.BinarySign
