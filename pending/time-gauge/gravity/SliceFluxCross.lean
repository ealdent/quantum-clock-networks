import SliceFluxSynthesis

/-! # The real curl symbol and the tilt of a surface -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- Columns are independent in the principal symbol. -/
def cross (v : Vec R) (A : Tensor R) : Tensor R :=
  fun i j =>
    ![v 1 * A 2 j - v 2 * A 1 j, v 2 * A 0 j - v 0 * A 2 j,
      v 0 * A 1 j - v 1 * A 0 j] i

def mag (v : Vec R) := ∑ i, (v i)^2
def normal (T : R) : Vec R := fun i => chart.d i T

def Spacelike (T : R) : Prop := ∀ x, eval x (mag (normal T)) < 1

theorem cross_basis (v : Vec R) (A : Tensor R) :
    cross v A = ∑ i, v i • rotate i A := by
  funext i j
  fin_cases i <;>
    simp [cross,rotate,basisVector,Fin.sum_univ_three] <;> ring

theorem cross_add (v : Vec R) (A B : Tensor R) :
    cross v (A+B) = cross v A + cross v B := by
  simp only [cross_basis,rotate_add,smul_add,Finset.sum_add_distrib]

theorem cross_mul (v : Vec R) (z : R) (A : Tensor R) :
    cross v (z • A) = z • cross v A := by
  funext i j
  fin_cases i <;> simp [cross] <;> ring

theorem cross_skew (v : Vec R) (A B : Tensor R) :
    pair (cross v A) B = -pair A (cross v B) := by
  simp [cross,pair,Fin.sum_univ_three]
  ring

theorem cross_cube (v : Vec R) (A : Tensor R) :
    cross v (cross v (cross v A)) = -(mag v • cross v A) := by
  funext i j
  fin_cases i <;> simp [cross,mag,Fin.sum_univ_three] <;> ring

theorem cross_square (v : Vec R) (A : Tensor R) :
    pair (cross v A) (cross v A) + (∑ j, (∑ i, v i * A i j)^2) = mag v * pair A A := by
  simp [cross,mag,pair,Fin.sum_univ_three]
  ring

#print axioms cross_basis
#print axioms cross_add
#print axioms cross_mul
#print axioms cross_skew
#print axioms cross_cube
#print axioms cross_square

end ADM.Slice.GraphFlux
