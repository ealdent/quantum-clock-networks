import SliceFluxExperiment

/-! # Conformal contraction of two calibrated normal moves on horizontal slices -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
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
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
theorem flat_conformal (c t : ℝ) : conformal c (flat t) = flat (DeSitter.eta c t) := by
  apply eval_ext
  intro x
  rw [conformal_eval,flat_eval,flat_eval]

theorem flat_normal (t : ℝ) : normal (flat t) = 0 := by
  funext i
  simp [flat,normal]

theorem flat_root (t : ℝ) : root (flat t) = 1 := by
  apply eval_ext
  intro x
  simp [root_eval (flat_space t),gap,mag,flat_normal]

theorem flat_stepV (c t : ℝ) : stepV c (flat t) = 0 := by
  funext i
  simp [stepV,velocity,v,flat_normal]

def shrink (c s : ℝ) := 1 - hubble c * s

theorem flat_stepHeight (hc : 0 < hubble c) (z s : ℝ) :
    stepHeight c (flat z) s = flat (shrink c s * z) := by
  apply eval_ext
  intro x
  simp only [stepHeight,deformHeight,b,verticalFactor,flat_root,mul_one,
    reciprocalScale,if_neg hc.ne',map_add,map_smul,flat_eval,smul_eq_mul,shrink]
  ring
#print axioms flat_conformal
#print axioms flat_normal
#print axioms flat_root
#print axioms flat_stepV
#print axioms flat_stepHeight

end ADM.Slice.GraphFlux.ProperNormal.Horizon
