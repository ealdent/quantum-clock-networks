import SliceFluxProjection

/-! # Read both embedding derivatives from the physical binary probabilities -/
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
variable {U : R} {x : Space}

def repeatRead (k : Spacelike U) (x : Space) (i : Index)
    (T M N B : R) (F D E J : Data) : ℝ :=
  deriv (fun s : ℝ => deriv (fun t : ℝ =>
    reading k x i (T+s • M+t • (N+s • B)) (F+s • D+t • (E+s • J))) 0) 0

theorem affine_read (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖=1) (i : Index)
    (N : R) (F D : Data) :
    HasDerivAt (fun t : ℝ => reading k x i (T+t • N) (F+t • D))
      (coefficientPort i (sample T (tangentDensity T N F D) ground)) 0 := by
  have ha := (coefficientPort i).hasFDerivAt.comp_hasDerivAt 0
    (sample_affine h N F D ground)
  refine ha.congr_of_eventuallyEq ?_
  filter_upwards [h.line N] with t ht
  rw [reading_eq ht k hx,Function.comp_apply,coefficientPort_sample ht]

theorem repeated (h : Spacelike T) (k : Spacelike U) (hx : ‖x‖=1)
    (i : Index) (M N B : R) (F D E J : Data) :
    repeatRead k x i T M N B F D E J =
      coefficientPort i (readTwice T M N B F D E J ground) := by
  rw [readTwice_eq h,repeatRead]
  have ha := (coefficientPort i).hasFDerivAt.comp_hasDerivAt 0
    (second_deriv h M N B F D E J ground)
  refine HasDerivAt.deriv (ha.congr_of_eventuallyEq ?_)
  filter_upwards [h.line M] with s hs
  rw [Function.comp_apply,(affine_read hs k hx i (N+s • B) (F+s • D) (E+s • J)).deriv,
    (sample_affine hs (N+s • B) (F+s • D) (E+s • J) ground).deriv]
#print axioms affine_read
#print axioms repeated

end ADM.Slice.GraphFlux
