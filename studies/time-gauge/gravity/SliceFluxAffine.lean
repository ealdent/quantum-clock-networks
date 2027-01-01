import SliceFluxStrong

/-! # Vary the detector and slice simultaneously on the radiation core -/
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
open Tidal.Fock (Core)

theorem action_zero (T : R) (x : Core) : action T 0 x = 0 := by
  unfold action
  have hz (m : Label) : quantumTerm (creator T 0) m x = 0 := by
    have he : creator T 0 m.val = 0 := by
      rw [creator_val]
      apply Complex.ext <;> simp [phasor]
    rw [quantumTerm_eq,he]
    simp
  simp only [hz,tsum_zero]

theorem Smooth.affine (F G : Data) : Smooth (fun s : ℝ => F+s • G) := by
  constructor <;> intro i j <;> exact Regular.line _ _

theorem action_affine (h : Spacelike T) (N : R) (F G : Data) (x : Core) :
    HasDerivAt (fun s : ℝ => action (T+s • N) (F+s • G) x)
      (action T (G - rate T N F) x) 0 := by
  have hv (s : ℝ) : Velocity (fun t => F+(s+t) • G) G := by
    simp only [add_smul,← add_assoc]
    exact line_velocity _ _
  simpa only [_root_.zero_smul,add_zero] using
    action_deriv h N (Smooth.affine F G) (Smooth.fixed G) (Eventually.of_forall hv) x

theorem action_parallel (h : Spacelike T) (N : R) (F : Data) (x : Core) :
    HasDerivAt (fun s : ℝ => action (T+s • N) (F+s • rate T N F) x) 0 0 := by
  simpa only [sub_self,action_zero] using action_affine h N F (rate T N F) x
#print axioms action_zero
#print axioms Smooth.affine
#print axioms action_affine
#print axioms action_parallel

end ADM.Slice.GraphFlux
