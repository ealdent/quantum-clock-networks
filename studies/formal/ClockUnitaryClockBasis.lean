import Formal.ClockUnitaryClockCayley

/-!
Conjugating the Cayley equation by a Hermitian eigenbasis reduces all off-diagonal constraints to scalar equations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}

def basis (V A : Mat X) := Vᴴ * A * V

theorem diagonalize (h : H.IsHermitian) :
    ∃ (V : Mat X) (f : X → ℝ), BasisChange V ∧
      basis V H = Matrix.diagonal (fun i => (f i:ℂ)) := by
  refine ⟨h.eigenvectorUnitary,h.eigenvalues,?_,?_⟩
  · exact Matrix.mul_eq_one_comm.mp (Matrix.mem_unitaryGroup_iff.mp h.eigenvectorUnitary.2)
  exact h.star_mul_self_mul_eq_diagonal

theorem product (v : BasisChange V) (A B : Mat X) :
    basis V (A*B) = basis V A * basis V B := by
  have e := Matrix.mul_eq_one_comm.mp v
  rw [basis,basis,basis,mul_assoc (Vᴴ*A),← mul_assoc V,← mul_assoc V,e,one_mul,
    ← mul_assoc,← mul_assoc]

theorem scalar (v : BasisChange V) (z : ℂ) :
    basis V (z • (1:Mat X)) = z • (1:Mat X) := by
  rw [basis,Matrix.mul_smul,mul_one,Matrix.smul_mul,show Vᴴ * V = 1 from v]

theorem transported (v : BasisChange V)
    (h : H * (z • (1:Mat X) - U) = Complex.I • (z • (1:Mat X) + U)) :
    basis V H * (z • (1:Mat X) - basis V U) =
      Complex.I • (z • (1:Mat X) + basis V U) := by
  have e := congrArg (basis V) h
  rw [product v] at e
  have k := scalar v z
  unfold basis at e k ⊢
  rwa [mul_sub,sub_mul,k,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,k] at e

end ClockNetwork.UnitaryClock
