import SliceFluxSwap

/-! # Push a labelled detector forward as a density -/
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
def spatial (i : I) : Data →+ Data where
  toFun := grad i
  map_add' := grad_add i
  map_zero' := by
    apply Prod.ext <;> funext j k <;> simp [grad,dT]

theorem spatial_mul (i : I) (f : R) (F : Data) :
    spatial i (f • F) = chart.d i f • F + f • spatial i F := grad_mul _ _ _

theorem spatial_comm (i j : I) (F : Data) :
    spatial i (spatial j F) = spatial j (spatial i F) := by
  apply Prod.ext <;> funext k l <;> exact chart.commute _ _ _

def drag (X : Vec R) (F : Data) : Data := -∑ i, spatial i (X i • F)

def advectPair (X : Vec R) (F : Data) : Data := ∑ i, X i • spatial i F

theorem drag_dual (X : Vec R) (F G : Data) :
    avg (dot (drag X F) G) = avg (dot F (advectPair X G)) := by
  unfold drag advectPair
  rw [dot_sym F (∑ i, X i • spatial i G)]
  change avg (left G (-∑ i, spatial i (X i • F))) = avg (left F (∑ i, X i • spatial i G))
  simp only [map_neg,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -avg (dot (grad i (X i • F)) G) = avg (dot (X i • grad i G) F)
  rw [integrate,neg_neg,dot_scale,dot_scale,dot_sym F]
#print axioms spatial_mul
#print axioms spatial_comm
#print axioms drag_dual

end ADM.Slice.GraphFlux
