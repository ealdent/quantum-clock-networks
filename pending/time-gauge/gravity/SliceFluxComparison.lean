import SliceFluxRepeat

/-! # The order difference as a signed measurement on any unit state -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
variable {U : R} {x : Space}

def orderPort (k : Spacelike U) (x : Space) (i : Index)
    (T W W' M N : R) (F : Data) : ℝ :=
  let X := velocity T W M 0
  let Y := velocity T W N 0
  repeatRead k x i T (b T W M) (b T W N) (nextB T W W' M N 0)
    F (drag X F) (drag Y F) (dragMixed X Y (nextV T W W' M N 0 0) F)

def comparePort (k : Spacelike U) (x : Space) (i : Index) (T W W' : R)
    (j : I) (F : Data) : ℝ :=
  orderPort k x i T W W' (sn j) (cs j) F - orderPort k x i T W W' (cs j) (sn j) F

theorem orderPort_eq (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (i : Index) (W W' M N : R) (F : Data) :
    orderPort k x i T W W' M N F =
      coefficientPort i (successive T W W' M N 0 0 F ground) :=
  repeated h k hx i _ _ _ _ _ _ _

theorem comparePort_eq (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖ = 1)
    (i : Index) (W W' : R) (j : I) (F : Data) :
    comparePort k x i T W W' j F =
      avg (dot (drag (fun l => up T W l j) F) (wave T i)) := by
  rw [comparePort,orderPort_eq h k hx,orderPort_eq h k hx,← map_sub]
  change coefficientPort i (contrast T W W' j F) = _
  rw [inverse_fits h W W' j F,coefficientPort_sample h]
#print axioms orderPort_eq
#print axioms comparePort_eq

end ADM.Slice.GraphFlux.ProperNormal
