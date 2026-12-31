import SliceFluxDrag

/-! # Derive the spatial bracket by cancelling the symmetric double divergence -/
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
def flowBracket (X Y : Vec R) : Vec R := fun j =>
  (∑ i, X i * chart.d i (Y j)) - (∑ i, Y i * chart.d i (X j))

def secondDivergence (X Y : Vec R) (F : Data) : Data :=
  ∑ j, ∑ i, spatial j (spatial i ((Y j * X i) • F))

theorem secondDivergence_sym (X Y : Vec R) (F : Data) :
    secondDivergence X Y F = secondDivergence Y X F := by
  unfold secondDivergence
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,spatial_comm]

theorem drag_twice (X Y : Vec R) (F : Data) :
    drag Y (drag X F) = secondDivergence X Y F +
      drag (fun j => ∑ i, X i * chart.d i (Y j)) F := by
  unfold drag secondDivergence
  simp only [smul_neg,map_neg,Finset.sum_neg_distrib,neg_neg,Finset.smul_sum,
    Finset.sum_smul,map_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sub,← smul_smul (Y j),spatial_mul i (Y j),smul_smul (chart.d i (Y j)),
    mul_comm (chart.d i (Y j)),add_sub_cancel_left]
#print axioms secondDivergence_sym
#print axioms drag_twice

end ADM.Slice.GraphFlux
