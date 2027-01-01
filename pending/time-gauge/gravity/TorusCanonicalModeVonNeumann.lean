import TorusCanonicalModeEquation

/-! # The von Neumann equation entry by entry -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

theorem vonNeumann (ν s t : ℝ) (hc : c ≠ 0) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    (i j : Fin 2) :
    HasDerivAt (fun r : ℝ => matrixOf (densityAt ν s c r u) i j)
      (-Complex.I * ((Hamiltonian ν s c t * matrixOf (densityAt ν s c t u) -
        matrixOf (densityAt ν s c t u) * Hamiltonian ν s c t) i j)) t := by
  have h := schrodinger ν s t hc u j
  have hd : HasDerivAt (fun r => conj (ketAt ν s c r u j))
      (conj (-Complex.I * diagonalEnergy ν s c t j * ketAt ν s c t u j)) t :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h
  have he : conj (diagonalEnergy ν s c t j) = diagonalEnergy ν s c t j := by
    unfold diagonalEnergy
    split
    · rw [map_zero]
    rw [Complex.conj_ofReal]
  simp only [density_pure ν s c _ hu,outer,Matrix.sub_apply,Hamiltonian,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.of_apply]
  apply ((schrodinger ν s t hc u i).mul hd).congr_deriv
  rw [map_mul,map_mul,map_neg,Complex.conj_I,he]
  ring

#print axioms vonNeumann

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
