import SliceFluxBessel
import ADMConnection

/-! # Spatial integration by parts for two tensor fields -/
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
def grad (i : I) (F : Data) : Data :=
  (dT chart i F.1,dT chart i F.2)

def axisR (i : I) : Vec R := fun j => if i = j then 1 else 0

def K (i : I) := pencil (axisR i)

theorem dot_K (i : I) (F G : Data) : dot (K i F) G = crossing i F G := by
  simp [K,pencil_current,axisR,ite_mul]

theorem grad_times (i : I) (A : Polarization) (f : R) :
    grad i (times A f) = times A (chart.d i f) := by
  apply Prod.ext <;> funext j k <;> simp [grad,dT,times,field]

theorem integrate (i : I) (F G : Data) :
    avg (dot (grad i F) G) = -avg (dot F (grad i G)) := by
  have h : chart.d i (dot F G) = dot (grad i F) G + dot F (grad i G) := by
    simp only [dot,grad,map_add,dT_pair]
    abel
  have hs := stokes i (dot F G)
  rw [h,map_add] at hs
  exact eq_neg_of_add_eq_zero_left hs

#print axioms dot_K
#print axioms grad_times
#print axioms integrate

end ADM.Slice.GraphFlux
