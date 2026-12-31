import SliceFluxIdentify

/-! # Uniqueness of the marked shift seen on the vacuum -/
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
open Tidal.Fock (ground Core)

theorem shift_only (T : R) (X : Vec R) (F : Data) (x : Core) :
    motion T 0 X F x = sample T (drag X F) x := by
  have hz : curlOp 0 = 0 := by simpa only [sub_self] using curl_sub 0 0
  rw [motion,tangentDensity,_root_.zero_smul,hz,add_zero]

theorem shift_injective (h : Spacelike T) {X Y : Vec R}
    (he : ∀ F, sample T (drag X F) ground = sample T (drag Y F) ground) : X = Y := by
  have hv : ∀ F, motion T 0 X F ground = motion T 0 Y F ground := fun F => by
    rw [shift_only T,shift_only T,he]
  exact (motion_injective h hv).2

theorem shift_zero (h : Spacelike T) (F : Data) :
    sample T (drag 0 F) ground = 0 := by
  rw [show drag 0 F = 0 by simp [drag],sample_zero h]
#print axioms shift_only
#print axioms shift_injective
#print axioms shift_zero

end ADM.Slice.GraphFlux
