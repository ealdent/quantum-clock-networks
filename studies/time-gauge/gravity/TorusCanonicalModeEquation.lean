import TorusCanonicalModeTransport

/-! # An exact conditional Schrödinger law and proper-time redshift -/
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

/-- Generator with respect to displayed log scale. -/
def rate (ν s c t : ℝ) := ν * (speed s c * Real.exp (-t))

def diagonalEnergy (ν s c t : ℝ) (i : Fin 2) : ℂ :=
  if i = 0 then 0 else (rate ν s c t : ℂ)

def Hamiltonian (ν s c t : ℝ) : QMatrix :=
  Matrix.diagonal (diagonalEnergy ν s c t)

theorem selfadjoint (ν s c t : ℝ) : IsSelfAdjoint (Hamiltonian ν s c t) := by
  unfold IsSelfAdjoint Hamiltonian
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply,Complex.star_def]
  unfold diagonalEnergy
  split
  · rw [map_zero]
  rw [Complex.conj_ofReal]

theorem epoch_slope (s t : ℝ) (hc : c ≠ 0) :
    HasDerivAt (epoch s c) (speed s c * Real.exp (-t)) t := by
  have he : (fun x => epoch s c x) = (fun x =>
      speed s c * (Real.exp (-0) - Real.exp (-x)) + epoch s c 0) := by
    funext x
    exact sub_eq_iff_eq_add.mp (gap_eq s 0 x hc)
  rw [show epoch s c = _ from he]
  apply ((((hasDerivAt_id' t).neg.exp.const_sub (Real.exp (-0))).const_mul
    (speed s c)).add_const (epoch s c 0)).congr_deriv
  simp only [Pi.neg_apply]
  ring

theorem schrodinger (ν s t : ℝ) (hc : c ≠ 0) (u : ℂ × ℂ) (i : Fin 2) :
    HasDerivAt (fun r : ℝ => ketAt ν s c r u i)
      (-Complex.I * diagonalEnergy ν s c t i * ketAt ν s c t u i) t := by
  by_cases hi : i = 0
  · simp only [ketAt,hi,if_true,diagonalEnergy,mul_zero,zero_mul]
    exact hasDerivAt_const _ _
  simp only [ketAt,hi,if_false,diagonalEnergy]
  apply (((((epoch_slope s t hc).const_mul ν).neg.ofReal_comp.mul_const Complex.I).cexp).const_mul
    u.2).congr_deriv
  simp only [Pi.neg_apply]
  unfold rate ADM.Slice.WaveSharp.phase
  push_cast
  ring

/-- Multiply the rate per log scale by H to obtain the rate per
    proper time on this branch. -/
theorem redshift (ν s t : ℝ) (hc : c ≠ 0) :
    HJ.Flow.hubble c * rate ν s c t = ν / Real.exp (s+t) := by
  rw [rate,speed,HJ.Flow.hubble,Real.exp_add,Real.exp_neg,Real.exp_neg]
  field_simp

#print axioms selfadjoint
#print axioms epoch_slope
#print axioms schrodinger
#print axioms redshift

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
