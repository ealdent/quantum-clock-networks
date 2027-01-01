import SliceFluxTransport

/-! # A local operator on graph data generates the frequency ladder -/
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
def curlOp (F : Data) : Data := ∑ i, grad i (K i F)

/-- Future translation in graph coordinates. -/
def evolve (h : Spacelike T) (F : Data) := solve h (-curlOp F)

theorem curl_pair (F G : Data) :
    avg (dot (-curlOp F) G) = ∑ i, avg (dot (K i F) (grad i G)) := by
  change avg (left G (-∑ i, grad i (K i F))) = _
  rw [map_neg,map_sum,map_neg,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -avg (dot (grad i (K i F)) G) = _
  rw [integrate,neg_neg]

theorem evolve_flux (h : Spacelike T) (m : Label) (r : ℝ) (F : Data) :
    flux T (evolve h F) (datum T m r) =
      freq m.val.1 * flux T F (datum T m (r-π/2)) := by
  rw [flux,density_gate,evolve,gate_solve h,curl_pair,← map_sum,gradient_wave,
    map_smul,smul_eq_mul,flux]

#print axioms curl_pair
#print axioms evolve_flux

end ADM.Slice.GraphFlux
