import TorusCanonicalModeDecode

/-! # The inferred entries form a normalized rank-one density matrix -/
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

abbrev QMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- Resolve the independent entries without taking a square root of a
    measured probability. -/
def matrixOf (v : ℝ × ℂ) : QMatrix :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then (1:ℂ) - v.1 else v.2)
    else (if j = 0 then conj v.2 else (v.1:ℂ))

theorem matrix_cont (i j : Fin 2) : Continuous (fun v => matrixOf v i j) := by
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> fun_prop

def ketAt (ν s c t : ℝ) (u : ℂ × ℂ) (i : Fin 2) :=
  if i = 0 then u.1 else u.2 * phase (-(ν * epoch s c t))

def outer (x : Fin 2 → ℂ) : QMatrix := Matrix.of fun i j => x i * conj (x j)

theorem ket_unit (ν s c t : ℝ) {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    ∑ i, ‖ketAt ν s c t u i‖^2 = 1 := by
  simpa [Fin.sum_univ_two,ketAt,norm_mul,phase_norm] using
    (show ‖u.1‖^2 + ‖u.2‖^2 = 1 from hu)

theorem density_pure (ν s c t : ℝ) {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    matrixOf (densityAt ν s c t u) = outer (ketAt ν s c t u) := by
  have hm : 1 - ‖u.2‖^2 = ‖u.1‖^2 :=
    sub_eq_iff_eq_add.mpr (Eq.symm hu)
  have hq : (1:ℂ) - (‖u.2‖^2:ℝ) = u.1 * conj u.1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,← hm,Complex.ofReal_sub,Complex.ofReal_one]
  have hd : (u.2 * phase (-(ν * epoch s c t))) * conj (u.2 * phase (-(ν * epoch s c t))) =
      ((‖u.2‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,phase_norm,mul_one]
  ext i j : 1
  fin_cases i <;> fin_cases j
  · exact hq
  · change conj u.2 * u.1 * phase (ν * epoch s c t) =
      u.1 * conj (u.2 * phase (-(ν * epoch s c t)))
    rw [map_mul,← phase_neg,neg_neg]
    ring
  · change conj (conj u.2 * u.1 * phase (ν * epoch s c t)) =
      u.2 * phase (-(ν * epoch s c t)) * conj u.1
    rw [map_mul,map_mul,starRingEnd_self_apply,phase_neg]
    ring
  · exact hd.symm

#print axioms matrix_cont
#print axioms ket_unit
#print axioms density_pure

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
