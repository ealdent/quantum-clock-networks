import TorusCanonicalModeDensity

/-! # Unitary transport between any two display readings -/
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

def phaseEntry (ν s c r t : ℝ) (i : Fin 2) :=
  if i = 0 then (1:ℂ) else phase (ν * (epoch s c r - epoch s c t))

def transport (ν s c r t : ℝ) : QMatrix :=
  Matrix.diagonal (phaseEntry ν s c r t)

theorem transport_chain (ν s c r t b : ℝ) :
    transport ν s c t b * transport ν s c r t = transport ν s c r b := by
  unfold transport
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  unfold phaseEntry
  split
  · rw [one_mul]
  rw [← phase_add]
  congr 1
  ring

theorem transport_zero (ν s c t : ℝ) : transport ν s c t t = 1 := by
  unfold transport
  have hh : phaseEntry ν s c t t = fun _ => 1 := by
    funext i
    simp [phaseEntry,ADM.Slice.WaveSharp.phase]
  rw [hh,Matrix.diagonal_one]

theorem transport_reverse (ν s c r t : ℝ) :
    star (transport ν s c r t) = transport ν s c t r := by
  unfold transport
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply,Complex.star_def]
  unfold phaseEntry
  split
  · rw [map_one]
  rw [← phase_neg,← mul_neg,neg_sub]

theorem transport_unitary (ν s c r t : ℝ) : transport ν s c r t ∈ unitary QMatrix := by
  constructor <;> rw [transport_reverse,transport_chain,transport_zero]

theorem ket_evolves (ν s c r t : ℝ) (u : ℂ × ℂ) (i : Fin 2) :
    ketAt ν s c t u i = phaseEntry ν s c r t i * ketAt ν s c r u i := by
  unfold ketAt phaseEntry
  split
  · rw [one_mul]
  rw [mul_left_comm,← phase_add]
  congr 2
  ring

theorem evolves (ν s c r t : ℝ) {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    matrixOf (densityAt ν s c t u) = transport ν s c r t *
      matrixOf (densityAt ν s c r u) * star (transport ν s c r t) := by
  rw [density_pure ν s c t hu,density_pure ν s c r hu]
  ext i j : 1
  rw [transport,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,Complex.star_def]
  rw [outer,outer,Matrix.of_apply,Matrix.of_apply,ket_evolves ν s c r t u i,
    ket_evolves ν s c r t u j,map_mul]
  ring

#print axioms transport_chain
#print axioms transport_zero
#print axioms transport_reverse
#print axioms transport_unitary
#print axioms ket_evolves
#print axioms evolves

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
