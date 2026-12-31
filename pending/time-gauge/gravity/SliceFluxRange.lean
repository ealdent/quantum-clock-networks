import SliceFluxPairing

/-! # Exact range of smooth radiative measurements -/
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
variable {a : Index → ℝ}

theorem coefficient_build (T : R) (h : Rapid a) (i : Index) :
    coefficient T i (build T h) = a i := by
  have hu := (flux_build T T h (wave T i)).mul_left (2:ℝ)⁻¹
  apply hu.unique
  simp only [wave_flux]
  refine (hasSum_ite_eq i (a i)).congr_fun fun j => ?_
  by_cases e : j=i
  · subst j
    simp
    ring
  · simp [e]

theorem range_iff (h : Spacelike T) (a : Index → ℝ) :
    (∃ F, ∀ i, coefficient T i F = a i) ↔ Rapid a := by
  constructor
  · rintro ⟨F,he⟩
    rw [← funext he]
    exact extracted h F
  · exact fun ha => ⟨build T ha,coefficient_build T ha⟩

#print axioms coefficient_build
#print axioms range_iff

end ADM.Slice.GraphFlux
