import SliceFluxVacuumRead

/-! # Vertical and marked derivatives measure the signed wave phase -/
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
open ProperNormal (adv)

def slip (T M : R) (X : Vec R) (p : Lattice) :=
  (∑ i, (p i:ℝ) • X i) - freq p • (M + adv X T)

theorem temporal_pair (h : Spacelike T) (M : R) (F : Data) (m : Label) (r : ℝ) :
    avg (dot (curlOp (M • inverseAt T F)) (datum T m r)) =
    -avg (freq m.val.1 • (M * dot F (datum T m (r-π/2)))) := by
  have he := evolve_flux h m r (M • inverseAt T F)
  simp only [flux,density_gate,gate_evolve,map_smul,inverseAt_eq h,gate_solve,dot_scale] at he
  change avg (left (datum T m r) (-curlOp (M • solve h F))) = _ at he
  rw [map_neg,map_neg] at he
  rw [map_smul,smul_eq_mul,← he,neg_neg,inverseAt_eq h]
  rfl

theorem axis_pair (T : R) (F : Data) (m : Label) (r : ℝ) (i : I) :
    dot F (grad i (datum T m r)) =
      (m.val.1 i:ℝ) • dot F (datum T m (r-π/2)) -
      freq m.val.1 • (chart.d i T * dot F (datum T m (r-π/2))) := by
  rw [datum,grad_times,d_C,S_shift,dot_times,datum,dot_times _ _ (C _ _ _ _),sub_mul,
    smul_mul_assoc,smul_mul_assoc,mul_assoc]
#print axioms temporal_pair
#print axioms axis_pair

end ADM.Slice.GraphFlux
