import SliceFluxRecover

/-! # Extract a signed quadrature by exchanging two unitary pulses -/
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
open Tidal.Fock (Space Core ground code)

def probeFactor (i : Index) := (if i.2 then (-1:ℝ) else 1) * ν i ^ 3

theorem probeFactor_ne (i : Index) : probeFactor i ≠ 0 := by
  unfold probeFactor
  have h := ν_pos i
  split <;> exact mul_ne_zero (by norm_num) (pow_ne_zero _ h.ne')

/-- A single signed quadrature of a calibrated reference suffices. -/
theorem response_probe (h : Spacelike T) (U : R) (F : Data) (i : Index) :
    flux U (response h U (inverseAt T F)) (wave U (flipIndex i)) =
      probeFactor i * avg (dot F (wave T i)) := by
  rw [flux_sym,← test_apply,test_wave,response_read,ordinary_coefficient h]
  obtain ⟨m,b⟩ := i
  cases b <;> simp [twist,probeFactor,ν,flipIndex] <;> ring

theorem quadrature_pulse (h : Spacelike T) {U : R} (k : Spacelike U) (F : Data)
    (i : Index) (r : ℝ) :
    pulse h (inverseAt T F) r * pulse k (wave U (flipIndex i)) (probeFactor i)⁻¹ =
      Complex.exp ((-2*r*avg (dot F (wave T i)) : ℝ) * Complex.I) •
      (pulse k (wave U (flipIndex i)) (probeFactor i)⁻¹ * pulse h (inverseAt T F) r) := by
  rw [pulse_exchange,response_probe]
  congr 2
  push_cast
  have hp : (probeFactor i:ℂ) ≠ 0 := by exact_mod_cast probeFactor_ne i
  field_simp
#print axioms probeFactor_ne
#print axioms response_probe
#print axioms quadrature_pulse

end ADM.Slice.GraphFlux
