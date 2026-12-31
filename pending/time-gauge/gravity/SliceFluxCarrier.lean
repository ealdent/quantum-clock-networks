import SliceFluxInfer

/-! # Identify an uncalibrated graph phase with fixed ordinary probes -/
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
open Tidal.Fock (Space)
variable {U V : R} {x y : Space}

def carrier (m : Label) (f : R) := times (plane m.val.1 m.val.2) f

theorem carrier_read (h : Spacelike T) (k : Spacelike V) (hx : ‖x‖ = 1)
    (m : Label) (u : Bool) (f : R) :
    reading k x (m,u) T (carrier m f) =
      4 * avg (C T (freq m.val.1) m.val.1 (offset u) * f) := by
  have he := energy_plane m.property m.val.2 m.val.2
  rw [energy,if_pos rfl] at he
  rw [reading_eq h k hx]
  simp only [carrier,wave,datum,dot,times,pair_field,← add_smul,he,map_smul,smul_eq_mul]
  rw [mul_comm f]

theorem identify_phase (h : Spacelike T) (g : Spacelike U) (k : Spacelike V)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (m : Label) (u : Bool)
    (he : ∀ f, reading k x (m,u) T (carrier m f) = reading k y (m,u) U (carrier m f)) :
    C T (freq m.val.1) m.val.1 (offset u) = C U (freq m.val.1) m.val.1 (offset u) := by
  apply sub_eq_zero.mp
  apply scalar_separate
  intro f
  specialize he f
  rw [carrier_read h k hx,carrier_read g k hy] at he
  rw [sub_mul,map_sub,sub_eq_zero]
  exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) he
#print axioms carrier_read
#print axioms identify_phase

end ADM.Slice.GraphFlux
