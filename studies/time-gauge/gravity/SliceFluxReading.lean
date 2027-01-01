import SliceFluxPort

/-! # A state-independent signed reference measurement -/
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
open Tidal.Fock (Space ground)
variable {U : R}

theorem ports_complete (h : Spacelike T) (k : Spacelike U) (F : Data) (i : Index)
    (r : ℝ) (x : Space) :
    ‖port h k F i r false x‖ ^ 2 + ‖port h k F i r true x‖ ^ 2 = ‖x‖^2 := by
  rw [port_sq,port_sq]
  simp
  ring

open Classical in
/-- Only the reference slice is fixed. The first pulse measures an
    ordinary density on the graph to be varied. -/
def chance (k : Spacelike U) (x : Space) (i : Index) (T : R) (F : Data) (r : ℝ) : ℝ :=
  if h : Spacelike T then ‖port h k F i r true x‖ ^ 2 else 0

theorem chance_eq (h : Spacelike T) (k : Spacelike U) {x : Space} (hx : ‖x‖=1)
    (i : Index) (F : Data) (r : ℝ) :
    chance k x i T F r = (1 + Real.sin (2*r*avg (dot F (wave T i))))/2 := by
  rw [chance,dif_pos h,port_sq,hx]
  simp

def reading (k : Spacelike U) (x : Space) (i : Index) (T : R) (F : Data) : ℝ :=
  deriv (chance k x i T F) 0

theorem port_slope (h : Spacelike T) (k : Spacelike U) {x : Space} (hx : ‖x‖=1)
    (i : Index) (F : Data) :
    HasDerivAt (chance k x i T F) (avg (dot F (wave T i))) 0 := by
  rw [show chance k x i T F = _ from funext (chance_eq h k hx i F)]
  have hd := (((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const
    (avg (dot F (wave T i)))).sin).const_add 1).div_const 2
  convert hd using 1
  simp

theorem reading_eq (h : Spacelike T) (k : Spacelike U) {x : Space} (hx : ‖x‖=1)
    (i : Index) (F : Data) :
    reading k x i T F = avg (dot F (wave T i)) :=
  (port_slope h k hx i F).deriv
#print axioms ports_complete
#print axioms chance_eq
#print axioms port_slope
#print axioms reading_eq

end ADM.Slice.GraphFlux
