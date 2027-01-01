import SliceFluxHypersurface
import SliceFluxFaithful

/-! # What the vacuum response of an ordinary detector determines -/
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
open Tidal.Fock (ground code)
open WaveSharp.Particles (H)

theorem ordinary_coefficient (h : Spacelike T) (i : Index) (F : Data) :
    avg (dot F (wave T i)) = 2 * coefficient T i (inverseAt T F) := by
  rw [← test_wave,test_apply,flux_sym,flux,density_gate,inverseAt_eq h,gate_solve]

theorem sample_entry (h : Spacelike T) (F : Data) (m : Label) :
    sample T F ground (code m.val ::ₘ 0) =
      phasor (fun i => coefficient T i (inverseAt T F)) m := by
  rw [sample,action_eq h,vacuum_entry,creator_val]

theorem sample_pair {U : R} {F G : Data} (h : Spacelike T) (k : Spacelike U)
    (he : sample T F ground = sample U G ground) (i : Index) :
    avg (dot F (wave T i)) = avg (dot G (wave U i)) := by
  rw [ordinary_coefficient h,ordinary_coefficient k]
  suffices a : phasor (fun j => coefficient T j (inverseAt T F)) =
      phasor (fun j => coefficient U j (inverseAt U G)) from
    congrArg ((2:ℝ) * ·) (congrFun (phasor_injective a) i)
  funext m
  rw [← sample_entry h,← sample_entry k,he]
#print axioms ordinary_coefficient
#print axioms sample_entry
#print axioms sample_pair

end ADM.Slice.GraphFlux
