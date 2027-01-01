import SliceFluxPositiveSteps

/-! # Successive readings for the same unit control -/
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
variable {V U : R} {x y : Space} {c d : ℝ} {a b : Rig} {i : Index} {k : Spacelike V}

def sweep (k : Spacelike V) (x : Space) (i : Index) (c : ℝ) (a : Rig) (s t : ℝ) :=
  run (reading k x i) (step c (step c a s) t)

theorem sweep_zero (k : Spacelike V) (x : Space) (i : Index) (c : ℝ) (a : Rig) :
    (fun s => sweep k x i c a s 0) =
      carry (reading k x i) a.1 (reciprocalScale c a.1) 1 0 a.2 := by
  funext s
  rw [sweep,step_zero]
  rfl

theorem normal_value (k : Spacelike V) (x : Space) (i : Index) (c : ℝ) (a : Rig) :
    sweep k x i c a 0 0 = reading k x i a.1 a.2 := by
  rw [sweep,step_zero,step_zero]
  rfl

theorem normal_deriv (h : Spacelike a.1) (k : Spacelike V) (hx : ‖x‖=1) (i : Index) (c : ℝ) :
    HasDerivAt (fun s => sweep k x i c a s 0)
      (coefficientPort i (changeReading a.1 (reciprocalScale c a.1) 1 0 a.2 ground)) 0 := by
  rw [sweep_zero]
  exact (reads_port k hx i).carry_deriv h _ _ _ _

theorem normal_repeat (h : Spacelike a.1) (k : Spacelike V) (hx : ‖x‖=1) (i : Index) (c : ℝ) :
    HasDerivAt (fun s => deriv (sweep k x i c a s) 0)
      (orderPort k x i a.1 (reciprocalScale c a.1) (reciprocalSlope c) 1 1 a.2) 0 := by
  rw [orderPort_eq h k hx]
  have he : sweep k x i c a = carryTwice (reading k x i) c a.1 1 1 0 0 a.2 :=
    run_twice _ _ _ _
  rw [he]
  exact (reads_port k hx i).carryTwice_deriv h _ _ _ _ _ _

theorem normal_inner {s : ℝ} (h : Spacelike (stepHeight c a.1 s))
    (k : Spacelike V) (hx : ‖x‖=1) (i : Index) :
    DifferentiableAt ℝ (sweep k x i c a s) 0 :=
  ((reads_port k hx i).carry_deriv h (reciprocalScale c _) 1 0 (step c a s).2).differentiableAt
#print axioms sweep_zero
#print axioms normal_value
#print axioms normal_deriv
#print axioms normal_repeat
#print axioms normal_inner

end ADM.Slice.GraphFlux.ProperNormal
