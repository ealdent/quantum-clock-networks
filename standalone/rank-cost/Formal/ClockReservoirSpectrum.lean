import Formal.ClockReservoirBasis
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Transport the finite spectral theorem to the function
space representation used throughout the clock model.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open scoped InnerProductSpace ComplexConjugate
def pack (X : Type) := WithLp.linearEquiv 2 ℂ (X → ℂ)

theorem inner_dot (u v : EuclideanSpace ℂ X) :
    ⟪u,v⟫_ℂ = dot (pack X u) (pack X v) := by
  rw [PiLp.inner_apply,dot]
  refine sum_congr rfl fun i _ => ?_
  change v i * conj (u i) = conj (u i) * v i
  rw [mul_comm]

def represent (H : Operator X) :=
  (pack X).symm.toLinearMap.comp (H.comp (pack X).toLinearMap)

theorem represent_eq (H : Operator X) (u : EuclideanSpace ℂ X) :
    pack X (represent H u) = H (pack X u) := (pack X).apply_symm_apply _

theorem symmetric {H : Operator X} (s : SymmetricOp H) :
    LinearMap.IsSymmetric (represent H) := by
  intro u v
  rw [inner_dot,inner_dot,represent_eq,represent_eq,s]

def energyBasis {H : Operator X} (s : SymmetricOp H) : Basis H (Fin (Fintype.card X)) where
  vec i := pack X ((symmetric s).eigenvectorBasis finrank_euclideanSpace i)
  orth i j := (inner_dot _ _).symm.trans
    (orthonormal_iff_ite.mp ((symmetric s).eigenvectorBasis finrank_euclideanSpace).orthonormal i j)
  energy := (symmetric s).eigenvalues finrank_euclideanSpace
  eigen i := by
    rw [Eigen,← represent_eq,(symmetric s).apply_eigenvectorBasis,map_smul]
    rfl
  full u := by
    let F := (symmetric s).eigenvectorBasis finrank_euclideanSpace
    have z := congrArg (pack X) (F.sum_repr ((pack X).symm u))
    simp only [map_sum,map_smul,F.repr_apply_apply,inner_dot,LinearEquiv.apply_symm_apply] at z
    rw [expand_eq]
    exact z

end ClockNetwork.Reservoir
